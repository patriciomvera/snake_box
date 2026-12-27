import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s43281 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244321) (lf 936853188446388286) (lf 90117)) (node (lf 125355869642914) (lf 1144026463994478603) (lf 125355869642914) (lf 125355869642914)) (node (lf 1026937276964839618) (lf 1026920777310076982) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 57731139264581) (lf 882806691430170636) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1663115) (lf 3178833) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 1026937269984591896) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 8412670166292385923136) (lf 130306155323533) (lf 130306155323533)) (node (lf 136355080093924) (lf 999900282278887444) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10403094675) (lf 9060024331) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 981901273039798312) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726246480931749908) (lf 139652204838996) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1728691) (lf 8191246163922941165590) (lf 1728691) (lf 1728691))) (node (node (lf 2214846491) (lf 1144008871808172043) (lf 2214846491) (lf 2214846491)) (node (lf 1144019871287591070) (lf 1026920777309929524) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 14832804045) (lf 1103512766159634536) (lf 14832804045) (lf 14832804045)) (node (lf 141304358756543) (lf 6494019616045590200356) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1138823) (lf 3309867) (lf 1044949475108126800) (lf 1138823)) (node (lf 10847144912193109426215) (lf 1026943867054456843) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 15503843527) (lf 123157516910646) (lf 15503843527) (lf 15503843527)) (node (lf 9003074085041039229092) (lf 8560289126291302236172) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 253963) (lf 3162463) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 819749693805658152) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 981896874993221704) (lf 7449731147) (lf 7449731147)) (node (lf 129757540335786) (lf 8560226080294565445652) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 14295408773) (lf 112159246352408) (lf 14295408773) (lf 14295408773)) (node (lf 135802505322663) (lf 864785690750517292) (lf 135802505322663) (lf 135802505322663)) (node (lf 1630359) (lf 126459138850916) (lf 1630359) (lf 1630359)) (node (lf 17114800375) (lf 7453250302382673575962) (lf 17114800375) (lf 17114800375))) (node (node (lf 14966579355) (lf 981884783653765174) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744817) (lf 589876) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025195679) (lf 8781316788803793485836) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162371) (lf 7305793448880598712356) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1409392645) (lf 1409392645)) (node (lf 3288670245) (lf 94560953106456) (lf 3288670245) (lf 3288670245)) (node (lf 12175256455500821782538) (lf 589882) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 135805726957799) (lf 6051252713483388846100) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433735) (lf 3211631) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 123151745187880) (lf 16040583343) (lf 16040583343)) (node (lf 53331750412361) (lf 15435874376) (lf 53331750412361) (lf 53331750412361)) (node (lf 1648378493358686254) (lf 6493992586751244533782) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 2214797333) (lf 9060122664) (lf 2214797333) (lf 2214797333)) (node (lf 11585104751532957909034) (lf 864785690750566444) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52233044189211) (lf 1103489670912180246) (lf 52233044189211) (lf 52233044189211)) (node (lf 16712130793) (lf 7674755346455666966554) (lf 16712130793) (lf 16712130793))) (node (node (lf 123708011454623) (lf 1138746) (lf 123708011454623) (lf 123708011454623)) (node (lf 4765294659) (lf 1008926169741606964) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457348688) (lf 828747003226963980) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260681) (lf 1044936279760633894) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4899151889) (lf 3227973) (lf 4899151889) (lf 4899151889)) (node (lf 24741897609229) (lf 12214255640) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 15033172026) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076843046387410583718) (lf 8191093040436098662420) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5436219409) (lf 3539321) (lf 5436219409) (lf 5436219409)) (node (lf 105564995960976) (lf 125351036928040) (lf 105564995960976) (lf 105564995960976)) (node (lf 6107603027) (lf 125358016593996) (lf 6107603027) (lf 6107603027)) (node (lf 1007715) (lf 8560081966206000955414) (lf 1007715) (lf 1007715))) (node (node (lf 12684845205) (lf 1105960) (lf 12684845205) (lf 12684845205)) (node (lf 69823216705567) (lf 8265096202707324796972) (lf 69823216705567) (lf 69823216705567)) (node (lf 990912328639266970) (lf 1103489672657010736) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2007277) (lf 999900283084193824) (lf 2007277) (lf 2007277))) (node (node (lf 12013854883) (lf 126452897726536) (lf 12013854883) (lf 12013854883)) (node (lf 42336097181763) (lf 918834384642457654) (lf 42336097181763) (lf 42336097181763)) (node (lf 9445746397716005126304) (lf 8560027917512914272268) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227925) (lf 7305793452179133595690) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 936856486981271620) (lf 155659)) (node (lf 125355869642884) (lf 1026937269984591883) (lf 125355869642884) (lf 125355869642884)) (node (lf 8412670172895966150788) (lf 8265060179407863906358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076773038304280612) (lf 999900281742016524) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81000834017446539126980612) (lf 3293521) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 1035951066443415576) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 119859653066816) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16644907236) (lf 7305793440084505690132) (lf 16644907236) (lf 16644907236))) (node (node (lf 12013723795) (lf 9060024344) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 1144030862041055272) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 117112149942421) (lf 9150593986731289870426) (lf 117112149942421) (lf 117112149942421)) (node (lf 958549) (lf 8560226081394077073430) (lf 958549) (lf 958549))) (node (node (lf 2080595991) (lf 4832264203) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 112155286782004) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034767) (lf 6051198665889813790732) (lf 53332690034767) (lf 53332690034767)) (node (lf 1153061708850118878) (lf 7010555471708161441828) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1204363) (lf 3178801) (lf 7305793463174249873470) (lf 1204363)) (node (lf 127005875298467) (lf 1144037459110920203) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899528773) (lf 9150611981338590085174) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 6493929535256949604372) (lf 1892455) (lf 1892455))) (node (node (lf 647199) (lf 3318163) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 918828887084204072) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 1144026463994478664) (lf 14027448523) (lf 14027448523)) (node (lf 7315693613) (lf 7305604289999667413014) (lf 7315693613) (lf 7315693613))) (node (node (lf 30238650343447) (lf 119855827861528) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 11543150636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14161600663) (lf 139653412798566) (lf 14161600663) (lf 14161600663)) (node (lf 17114783975) (lf 828759098794573850) (lf 17114783975) (lf 17114783975))) (node (node (lf 8191210140627843104918) (lf 1035927978913873974) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557105825) (lf 1008918473160097844) (lf 106115557105825) (lf 106115557105825)) (node (lf 140202833862815) (lf 6272568601973985820684) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227907) (lf 8560226089090658467876) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 112155286634520) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 1026932871938015290) (lf 13758980291) (lf 13758980291)) (node (lf 135805324288167) (lf 7010483405318030360596) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1695919) (lf 3342703) (lf 1695919) (lf 1695919)) (node (lf 35737416622121) (lf 139646432870440) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396576851988690042896) (lf 8265096220299510841420) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114718439) (lf 6494001593950499291158) (lf 17114718439) (lf 17114718439))) (node (node (lf 10404224882845061103626) (lf 105562176487464) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953559213) (lf 1144008871808286764) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825608357357961242) (lf 1103509462792863776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812360888) (lf 6494001599448057430048) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 123708011454609) (lf 1008911876090232843) (lf 123708011454609) (lf 123708011454609)) (node (lf 6644359235) (lf 1026943867054456884) (lf 6644359235) (lf 6644359235)) (node (lf 15101321425) (lf 7453178237092054122508) (lf 15101321425) (lf 15101321425)) (node (lf 3195149) (lf 7674728331454972461094) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1188989885655154692) (lf 3227975) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 11068262641749675245580) (lf 475160) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724082885) (lf 1144039658134208570) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500755045) (lf 7305658332095684329492) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879587985) (lf 3391869) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 12885426216) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 139651667968076) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 999900282413105174) (lf 811059) (lf 811059))) (node (node (lf 12684894357) (lf 139646432772107) (lf 12684894357) (lf 12684894357)) (node (lf 96114251527134608588390430) (lf 119858310889516) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6241869909) (lf 134703329247300) (lf 6241869909) (lf 6241869909)) (node (lf 1941693) (lf 7305793446681575456800) (lf 1941693) (lf 1941693))) (node (node (lf 1351717) (lf 136348502523976) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 1026920777309962294) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913024035) (lf 7305658327697637818380) (lf 6913024035) (lf 6913024035)) (node (lf 3227927) (lf 891813893100847152) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548883) (lf 3227943) (lf 909835988728627270) (lf 548883)) (node (lf 30239724216359) (lf 1144030862041055243) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630151028807) (lf 8265096208204882935862) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108474425541) (lf 7305793435686459179020) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 13758472325) (lf 3424597) (lf 13758472325) (lf 13758472325)) (node (lf 8707655931444491223180) (lf 1144039658134208536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 9371954901322555981888) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906463915) (lf 7453376399873705295892) (lf 15906463915) (lf 15906463915))) (node (node (lf 7748434236364146507923) (lf 9060122648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 15033172008) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 139652607492186) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007253) (lf 6493992588950267789338) (lf 2007253) (lf 2007253))) (node (node (lf 6375596055) (lf 119856096297012) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 125351036928052) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825498701855) (lf 828743704692031500) (lf 69825498701855) (lf 69825498701855)) (node (lf 1148553160883421374) (lf 855785095276511268) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1597587) (lf 3375413) (lf 8560181070686570725444) (lf 1597587)) (node (lf 1035927981061849222) (lf 15436144742) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 136351656640566) (lf 57729796874309) (lf 57729796874309)) (node (lf 56631493189671) (lf 7674521155976508391444) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187975) (lf 3490145) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 1026915279751708712) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 14227767368) (lf 13893198023) (lf 13893198023)) (node (lf 1941677) (lf 6493974572352735019030) (lf 1941677) (lf 1941677))) (node (node (lf 1252030385236402194) (lf 125351036649483) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 136902151184567) (lf 7084369473998944649260) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577519767) (lf 1103463281961631756) (lf 16577519767) (lf 16577519767)) (node (lf 16577781943) (lf 891813891624452122) (lf 16577781943) (lf 16577781943))) (node (node (lf 53330676293657) (lf 9060286522) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197630113) (lf 1144026463994478644) (lf 141300197630113) (lf 141300197630113)) (node (lf 140202699612367) (lf 7305586270103599759372) (lf 140202699612367) (lf 140202699612367)) (node (lf 3350935) (lf 7674638259462424887334) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3309887) (lf 13221666949) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 94561490010136) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698504387) (lf 1026937269984591930) (lf 14698504387) (lf 14698504387)) (node (lf 127008828350631) (lf 8191075026037589147668) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731789) (lf 3506547) (lf 2214731789) (lf 2214731789)) (node (lf 11215841098488869093392) (lf 1035927976698888232) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085556881) (lf 8265123241897275113548) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718383) (lf 7674593214670058078230) (lf 17114718383) (lf 17114718383))) (node (node (lf 14698143899) (lf 112159246352424) (lf 14698143899) (lf 14698143899)) (node (lf 35738356244535) (lf 918828887084433452) (lf 35738356244535) (lf 35738356244535)) (node (lf 121510733373595) (lf 1103478676869480486) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007725) (lf 8560036935707285307424) (lf 1007725) (lf 1007725))) (node (node (lf 2885984291) (lf 112159246352456) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 1144037459110920244) (lf 15235326147) (lf 15235326147)) (node (lf 123710025113761) (lf 8781343810401557757964) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326221) (lf 8560181054193896308774) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1138699) (lf 3457353) (lf 1138699) (lf 1138699)) (node (lf 103915728511147) (lf 123151745351704) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793849541) (lf 17046683706) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500754985) (lf 7305703368091958116372) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 125351037042728) (lf 12282388627) (lf 12282388627)) (node (lf 1728707) (lf 9150566961834990714964) (lf 1728707) (lf 1728707)) (node (lf 2007267) (lf 8191210135125922136086) (lf 2007267) (lf 2007267))) (node (node (lf 12684796045) (lf 94567328710700) (lf 12684796045) (lf 12684796045)) (node (lf 140200686117047) (lf 125355869110316) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820749) (lf 127555697860712) (lf 6241820749) (lf 6241820749)) (node (lf 69826438225983) (lf 7674737335355692335136) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 55528894308389) (lf 954875280517398604) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681115943860034904068) (lf 1144014369366425654) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369789603) (lf 7010528436916257636364) (lf 15369789603) (lf 15369789603)) (node (lf 3162395) (lf 7305793455477668479024) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138821) (lf 3457321) (lf 1071965575314260038) (lf 1138821)) (node (lf 56628540203047) (lf 14630838362) (lf 56628540203047) (lf 56628540203047)) (node (lf 1468229558850879559) (lf 9371900852629469298742) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 130307766132901) (lf 8560181039900245147660) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 139275) (lf 3391835) (lf 139275) (lf 139275)) (node (lf 1433647) (lf 16643981336) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 9371981922920320254016) (lf 6376005711) (lf 6376005711)) (node (lf 15235375275) (lf 7674755343157132083220) (lf 15235375275) (lf 15235375275))) (node (node (lf 46732801122309) (lf 3892510731) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015642841255) (lf 1144039658134208552) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827015) (lf 126458870415456) (lf 1827015) (lf 1827015)) (node (lf 8121147447) (lf 7453232287984164061210) (lf 8121147447) (lf 8121147447))) (node (node (lf 12819112095) (lf 139646432870411) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 12885426228) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913288357382577569822) (lf 7453151215494289850380) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 17249018081) (lf 999900283352629284) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 106501) (lf 3506485) (lf 8781587036667273412678) (lf 106501)) (node (lf 2751782949) (lf 16643981323) (lf 2751782949) (lf 2751782949)) (node (lf 12101532530700077023300) (lf 954868679756480570) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 108203214782563847118569510) (lf 828747003763834900) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1302667) (lf 3457381) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 3892740136) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 15033172040) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 7674566193072293806102) (lf 1957999) (lf 1957999))) (node (node (lf 819742003734659206) (lf 136348502523928) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16644513974) (lf 8412535047308448284716) (lf 16644513974) (lf 16644513974)) (node (lf 2040033) (lf 1103490770289606676) (lf 2040033) (lf 2040033)) (node (lf 1693419988264583272) (lf 7674701303260138422298) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10625756967207516225552) (lf 116557561364538) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9445602264933595480224) (lf 1035944469373550644) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9371954918371161129118) (lf 8559964867118130970636) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3383707) (lf 891813892429758502) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 3440961) (lf 1368199) (lf 1368199)) (node (lf 783720904639398026) (lf 4832264216) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928820162635) (lf 1026940568519524410) (lf 59928820162635) (lf 59928820162635)) (node (lf 135805189808295) (lf 7010501419716539875348) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 401425) (lf 3424633) (lf 401425) (lf 401425)) (node (lf 864788446912544912) (lf 105557411708968) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322190992) (lf 8412724216084984234060) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007735) (lf 7231916392896497319958) (lf 1007735) (lf 1007735))) (node (node (lf 10805797005) (lf 123154362794024) (lf 10805797005) (lf 10805797005)) (node (lf 69823350956063) (lf 8265060173910305767468) (lf 69823350956063) (lf 69823350956063)) (node (lf 120410684874907) (lf 1103490771497566246) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105589) (lf 855785095008075808) (lf 2105589) (lf 2105589))) (node (node (lf 11476967587) (lf 119856096297032) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 15435874356) (lf 14161633475) (lf 14161633475)) (node (lf 17248821457) (lf 7453205258689818394636) (lf 17248821457) (lf 17248821457)) (node (lf 3260687) (lf 8560081977201117233194) (lf 3260687) (lf 3260687)))) (node (node (node (lf 614411) (lf 3293515) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 1026932871938015256) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 8265060184905422045248) (lf 121510062301381) (lf 121510062301381)) (node (lf 57731139051561) (lf 882806691967041556) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1812127763) (lf 3408255) (lf 1812127763) (lf 1812127763)) (node (lf 11363716796102272647188) (lf 1008918473160097832) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1744981) (lf 125358553464916) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 8191237156723686408214) (lf 2023635) (lf 2023635))) (node (node (lf 990895282853200012) (lf 1008900883591462956) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 140200551833759) (lf 136350985551916) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810651) (lf 1103509465343000646) (lf 1810651) (lf 1810651)) (node (lf 14093884496544365527102) (lf 828753601907441700) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88255274378863047984037892) (lf 1026932874287022156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 8412580088802280210486) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859779) (lf 828759097855049740) (lf 1859779) (lf 1859779)) (node (lf 3293467) (lf 8560181059691454447664) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 155653) (lf 3277089) (lf 1044939579503476798) (lf 155653)) (node (lf 1026915284114751620) (lf 981901273039798283) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 954875284410613892) (lf 12214403126) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 59930162520133) (lf 891813890684928012) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1155085) (lf 3211601) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 14227767320) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 116561118134336) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638249700) (lf 7305766418486741418004) (lf 15638249700) (lf 15638249700))) (node (node (lf 12013707411) (lf 100064618266635) (lf 12013707411) (lf 12013707411)) (node (lf 65425170161703) (lf 1008922871206674472) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544308438262509764628) (lf 9372062998708729348180) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1108019663920054450) (lf 8560181045397803286550) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2214846487) (lf 100064886702132) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588483047582) (lf 12214255668) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1810645) (lf 5534689831825006821388) (lf 1810645) (lf 1810645)) (node (lf 140204310388959) (lf 828755800930730020) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1204359) (lf 3326251) (lf 1071971072872398928) (lf 1204359)) (node (lf 10847144912193109418018) (lf 15033171979) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1035941177349128326) (lf 9371954895824997842998) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9003056068993060733092) (lf 5903633724897170210836) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 385035) (lf 3211615) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 94561892663336) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1008918473160097864) (lf 6375989319) (lf 6375989319)) (node (lf 130857051963562) (lf 8560289130689348747284) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 116558232961156) (lf 112159514787864) (lf 116558232961156) (lf 116558232961156)) (node (lf 135802505322647) (lf 918828887084269612) (lf 135802505322647) (lf 135802505322647)) (node (lf 2023575) (lf 136354743648356) (lf 2023575) (lf 2023575)) (node (lf 16712130791) (lf 7674611231267590848538) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819095703) (lf 1008906381149601846) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744801) (lf 139646433034292) (lf 141300197744801) (lf 141300197744801)) (node (lf 17114603743) (lf 5682272791614206427148) (lf 17114603743) (lf 17114603743)) (node (lf 3187075) (lf 7674728330355460833316) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 2483134469) (lf 2483134469)) (node (lf 7046766629) (lf 3489988632) (lf 7046766629) (lf 7046766629)) (node (lf 12175256455500754599946) (lf 139646433034298) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407277777095) (lf 6125039689778361270292) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695879) (lf 3244399) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 126450682724392) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 16643981384) (lf 53331750395977) (lf 53331750395977)) (node (lf 1648386740299874350) (lf 7305649325995941199894) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1269787) (lf 100064618266664) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 918828887084318764) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909905947) (lf 1103490770423824406) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249018089) (lf 8560199061995336056858) (lf 17249018089) (lf 17249018089))) (node (node (lf 12953329809) (lf 139646432919563) (lf 12953329809) (lf 12953329809)) (node (lf 5033730115) (lf 1026940568519524404) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457348640) (lf 7010456379322219577356) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3293449) (lf 1071957877524906022) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4899282961) (lf 3342661) (lf 4899282961) (lf 4899282961)) (node (lf 59926403964965) (lf 1116992771199516696) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 1117015860944044090) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 8560027921910960783380) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10805715085) (lf 3187075) (lf 10805715085) (lf 10805715085)) (node (lf 105564995944592) (lf 475176) (lf 105564995944592) (lf 105564995944592)) (node (lf 5704933395) (lf 9371972922318135263308) (lf 5704933395) (lf 5704933395)) (node (lf 1007699) (lf 882806692101259286) (lf 1007699) (lf 1007699))) (node (node (lf 12684845197) (lf 327691) (lf 12684845197) (lf 12684845197)) (node (lf 69823216672815) (lf 8412670155297269645356) (lf 69823216672815) (lf 69823216672815)) (node (lf 999919527894007962) (lf 1103490772168654896) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2007261) (lf 1044936279357980704) (lf 2007261) (lf 2007261))) (node (node (lf 15235080355) (lf 1105992) (lf 15235080355) (lf 15235080355)) (node (lf 46734143692867) (lf 954863182198292534) (lf 46734143692867) (lf 46734143692867)) (node (lf 1859683) (lf 6272640659568023879692) (lf 1859683) (lf 1859683)) (node (lf 3277077) (lf 7674737340853250474026) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286731) (lf 3309861) (lf 999906881764573252) (lf 286731)) (node (lf 1368103) (lf 14228185172) (lf 1368103) (lf 1368103)) (node (lf 1026937276964839556) (lf 8412634131997808754742) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 107598678058756990325784612) (lf 1044936278015803404) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 11611021453) (lf 3342673) (lf 11611021453) (lf 11611021453)) (node (lf 130303739076749) (lf 15033171992) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 8412724209487914467392) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960227) (lf 7674728321559367811092) (lf 16040960227) (lf 16040960227))) (node (node (lf 14161207443) (lf 9328459800) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091763) (lf 1008926169741606952) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832804037) (lf 125358956118106) (lf 14832804037) (lf 14832804037)) (node (lf 958517) (lf 8560289131788860375062) (lf 958517) (lf 958517))) (node (node (lf 4228112411) (lf 112155286732811) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 116553870164020) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825498701915) (lf 6124985642184786214924) (lf 69825498701915) (lf 69825498701915)) (node (lf 1153061708850118846) (lf 7305703376888051138596) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1335435) (lf 3211569) (lf 7674737351848366751806) (lf 1335435)) (node (lf 127005875364007) (lf 15301640203) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 9371972910223507357750) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029942616135) (lf 828744804740546580) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647215) (lf 3342687) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 954857684640038952) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 981901273039798344) (lf 14027448519) (lf 14027448519)) (node (lf 7315497005) (lf 7674539171474529533974) (lf 7315497005) (lf 7315497005))) (node (node (lf 10256632915856673923090) (lf 119852807421963) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 9076626847213796245654) (lf 1116987273641361452) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577716423) (lf 139654620758136) (lf 16577716423) (lf 16577716423)) (node (lf 2089207) (lf 7453277323980437848090) (lf 2089207) (lf 2089207))) (node (node (lf 1318945) (lf 12214919222) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 1026932871938015284) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967070927) (lf 6493929530858903093260) (lf 14967070927) (lf 14967070927)) (node (lf 3252619) (lf 828755801064947750) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 3162431) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 125351036780568) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698520779) (lf 13690830906) (lf 14698520779) (lf 14698520779)) (node (lf 128108608413863) (lf 7231844334202947633172) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600842271574581133446) (lf 3482023) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 100059450884136) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396644407632502292496) (lf 8412670172889455689804) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040911055) (lf 828753600967917590) (lf 16040911055) (lf 16040911055))) (node (node (lf 10404368998033136959498) (lf 105557411561483) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1581245) (lf 8412580083304722071596) (lf 1581245) (lf 1581245)) (node (lf 104576584825608357357895706) (lf 1103478676735262756) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1040507) (lf 828753601639006240) (lf 1040507) (lf 1040507))) (node (node (lf 1008911880453079184) (lf 1026926274868150283) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13356277955) (lf 1035951066443415604) (lf 13356277955) (lf 13356277955)) (node (lf 17248821471) (lf 7674539165976971395084) (lf 17248821471) (lf 17248821471)) (node (lf 3244301) (lf 7453376409769309945894) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188989886728896516) (lf 3260743) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 11068532857727317475340) (lf 136347495383064) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510062301387) (lf 15435874362) (lf 121510062301387) (lf 121510062301387)) (node (lf 57731273498697) (lf 7674593213570546450452) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14027071633) (lf 3416479) (lf 14027071633) (lf 14027071633)) (node (lf 3557187603) (lf 1144019866924613672) (lf 3557187603) (lf 3557187603)) (node (lf 14295916739) (lf 8265123246295321624660) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 1044936278686892054) (lf 679987) (lf 679987))) (node (node (lf 14832378005) (lf 94561490010123) (lf 14832378005) (lf 14832378005)) (node (lf 96114251522628260181950494) (lf 8412724198492798189612) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6241869901) (lf 134703463465030) (lf 6241869901) (lf 6241869901)) (node (lf 1810621) (lf 7674728328156437577760) (lf 1810621) (lf 1810621))) (node (node (lf 29139809902627) (lf 139647037456456) (lf 29139809902627) (lf 29139809902627)) (node (lf 55531042086981) (lf 1035927976698921014) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 7453232280287582666764) (lf 15504023779) (lf 15504023779)) (node (lf 3277079) (lf 936849889374634032) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548899) (lf 3260711) (lf 936857586492899398) (lf 548899)) (node (lf 56628003282983) (lf 1008926169741606923) (lf 56628003282983) (lf 56628003282983)) (node (lf 1468216364308684866) (lf 8412670160794827784246) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 128108474425509) (lf 7674728317161321299980) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 112711552835717) (lf 3490133) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488486540) (lf 15435874328) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 125357211287616) (lf 1695823) (lf 1695823)) (node (lf 16040878283) (lf 7674737328758622568468) (lf 16040878283) (lf 16040878283))) (node (node (lf 1220629) (lf 100064618266648) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 1144037459110920232) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827027) (lf 8486529217773582450784) (lf 1827027) (lf 1827027)) (node (lf 2023543) (lf 7453223280784909303834) (lf 2023543) (lf 2023543))) (node (node (lf 6375858207) (lf 125351036878859) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421881) (lf 475188) (lf 106115691421881) (lf 106115691421881)) (node (lf 12913153249393756454942) (lf 7010429357724455305228) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 17249067257) (lf 882806693040783396) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1597603) (lf 3391797) (lf 8560226106682844512324) (lf 1597603)) (node (lf 1035927981531652230) (lf 15435874315) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436416069) (lf 139650191573046) (lf 5436416069) (lf 5436416069)) (node (lf 61029808136231) (lf 8191029990041315360788) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302673) (lf 3514795) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 11543085096) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 1026940568519524424) (lf 14966972619) (lf 14966972619)) (node (lf 15906676941) (lf 828750302432985110) (lf 15906676941) (lf 15906676941))) (node (node (lf 100615985488019) (lf 126452897726488) (lf 100615985488019) (lf 100615985488019)) (node (lf 12886417590) (lf 7527091331768779194412) (lf 12886417590) (lf 12886417590)) (node (lf 1108007568218308758) (lf 666609718919331852) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2023607) (lf 909828290133966874) (lf 2023607) (lf 2023607))) (node (node (lf 53330676293649) (lf 112155286781963) (lf 53330676293649) (lf 53330676293649)) (node (lf 7121298999747529801888) (lf 981901273039798324) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140202699612319) (lf 7453160222693544607756) (lf 140202699612319) (lf 140202699612319)) (node (lf 3449251) (lf 8560081975002093977638) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 864785690750451736) (lf 11745468587) (lf 11745468587)) (node (lf 8043708269824413548682) (lf 14227767354) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805726941383) (lf 8560009907512451268628) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473613) (lf 3252619) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681310224) (lf 12214255656) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123159329751244) (lf 8412697194487219961932) (lf 123159329751244) (lf 123159329751244)) (node (lf 140203773452495) (lf 8191102048734865047574) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14698111123) (lf 116557292929064) (lf 14698111123) (lf 14698111123)) (node (lf 35738356244527) (lf 11543314476) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245066955) (lf 101166210785318) (lf 122610245066955) (lf 122610245066955)) (node (lf 1007709) (lf 7305676353091263610912) (lf 1007709) (lf 1007709))) (node (node (lf 2886000675) (lf 112159514787912) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 15301640244) (lf 13624729795) (lf 13624729795)) (node (lf 15101305041) (lf 6272613637970259607564) (lf 15101305041) (lf 15101305041)) (node (lf 3162383) (lf 8560226090190170095654) (lf 3162383) (lf 3162383)))) (node (node (node (lf 106507) (lf 3162443) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 589848) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871749) (lf 1008911876090298432) (lf 130305886871749) (lf 130305886871749)) (node (lf 57731273269289) (lf 7453277320681902964756) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (node (lf 100067571941522) (lf 589864) (lf 100067571941522) (lf 100067571941522)) (node (lf 1728659) (lf 8412724220483030745172) (lf 1728659) (lf 1728659)) (node (lf 2007251) (lf 7305793441184017317910) (lf 2007251) (lf 2007251))) (node (node (lf 846764701211852940) (lf 918828891312324652) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 140200686117039) (lf 9150611975841031946284) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101305051) (lf 1103509464806129726) (lf 15101305051) (lf 15101305051)) (node (lf 14093884496544902529118) (lf 8560181050895361425440) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 29140078338053) (lf 981896874993221643) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111747289283) (lf 864791188845625398) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892579) (lf 7453250294686092181516) (lf 1892579) (lf 1892579)) (node (lf 3195163) (lf 7674728336952530599984) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 936859785516154954) (lf 1204357)) (node (lf 10846928735012546469922) (lf 14630469643) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1468229558850871362) (lf 8412697182392592056374) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 128108474179749) (lf 7674755338759085572108) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 253969) (lf 3440987) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 17046683672) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 136352327729216) (lf 7449747535) (lf 7449747535)) (node (lf 130857723248842) (lf 8191264177221939052564) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 10182836929063844724740) (lf 9328607256) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015642841239) (lf 15435874344) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023647) (lf 136354475212896) (lf 2023647) (lf 2023647)) (node (lf 8523800679) (lf 8560036932408750424090) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966595743) (lf 100064886734902) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389089) (lf 112155286896692) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321435) (lf 7674512144379207122956) (lf 15101321435) (lf 15101321435)) (node (lf 17249018049) (lf 1044936279626416164) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 172037) (lf 3522869) (lf 8560289158177139441734) (lf 172037)) (node (lf 3288670247) (lf 16644137080) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 1026926274868150330) (lf 1663051) (lf 1663051)) (node (lf 131407277777123) (lf 7305604288900155785236) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433739) (lf 3506533) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 105557411659816) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 1144037459110920264) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291535) (lf 8191075027137100775446) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 18143619768341) (lf 139647037456408) (lf 18143619768341) (lf 18143619768341)) (node (lf 136352328261814) (lf 100067101294636) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711950549) (lf 936830094205911060) (lf 16711950549) (lf 16711950549)) (node (lf 206716307161204) (lf 7305793443383040573466) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 87046201075363972919787536) (lf 119852807700491) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9445602264933327044768) (lf 14227767348) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1843297) (lf 5903651734897633214476) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 909828290939273254) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1630343) (lf 3522881) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 125351036878872) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 14630469690) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266394310) (lf 7305649324896429572116) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 663569) (lf 3449251) (lf 663569) (lf 663569)) (node (lf 105564995961004) (lf 112155286781992) (lf 105564995961004) (lf 105564995961004)) (node (lf 123159329751184) (lf 123158993305676) (lf 123159329751184) (lf 123159329751184)) (node (lf 974947) (lf 7305703369191469744150) (lf 974947) (lf 974947))) (node (node (lf 12684894363) (lf 123151745089547) (lf 12684894363) (lf 12684894363)) (node (lf 34638576148527) (lf 8412634126500250615852) (lf 34638576148527) (lf 34638576148527)) (node (lf 999920078253867210) (lf 1103509463195516966) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2105581) (lf 882806692772347936) (lf 2105581) (lf 2105581))) (node (node (lf 12013838499) (lf 123154362794056) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 16643981364) (lf 15235375299) (lf 15235375299)) (node (lf 15101206689) (lf 6493992581253686394892) (lf 15101206689) (lf 15101206689)) (node (lf 3293455) (lf 882806693443436586) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1155211) (lf 3342667) (lf 1155211) (lf 1155211)) (node (lf 130303739125925) (lf 1035940071326973976) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 112163071557696) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500509225) (lf 891813891221798932) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3422740499) (lf 3506559) (lf 3422740499) (lf 3422740499)) (node (lf 1387172460461588500) (lf 1026932871938015272) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12544308438262509879364) (lf 9371972926716181774420) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023603) (lf 8560172038198548529174) (lf 2023603) (lf 2023603))) (node (node (lf 990895282450497676) (lf 1008900880973791243) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 864796144030826654) (lf 139649520484396) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305045) (lf 1103509465611436106) (lf 15101305045) (lf 15101305045)) (node (lf 141304358953199) (lf 7305658340891777351716) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125905692565667) (lf 1026932874555457612) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 8486367065097252634678) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859747) (lf 7305703363693911605260) (lf 1859747) (lf 1859747)) (node (lf 3326235) (lf 8560226095687728234544) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 286725) (lf 3326241) (lf 891820490707484740) (lf 286725)) (node (lf 125355399856260) (lf 981901276328181844) (lf 125355399856260) (lf 125355399856260)) (node (lf 1026932878448541828) (lf 1144014369366540342) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 59930430971973) (lf 909828289194442764) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 9887652990688889487364) (lf 3244369) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915728511117) (lf 1035947767908483096) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 9150539929242110165056) (lf 130305886822541) (lf 130305886822541)) (node (lf 136355080093924) (lf 8191210134026410508308) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14161191059) (lf 9060286475) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 1026937269984591912) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916741) (lf 8412724223781565628506) (lf 14295916741) (lf 14295916741)) (node (lf 991349) (lf 7674755344256643710998) (lf 991349) (lf 991349))) (node (node (lf 4228128799) (lf 105557411659787) (lf 4228128799) (lf 4228128799)) (node (lf 1144019320927797406) (lf 1116992771199516724) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1810637) (lf 5682263784414951669772) (lf 1810637) (lf 1810637)) (node (lf 140204310388927) (lf 8560054952304818077732) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1335431) (lf 3375405) (lf 1044957171689521246) (lf 1335431)) (node (lf 100617059360931) (lf 15033524320) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535120453701) (lf 8486529194683838267446) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074083391570215076) (lf 6051207677487115059220) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 647179) (lf 3244383) (lf 647179) (lf 647179)) (node (lf 4228243499) (lf 864785690750451752) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1026932871938015304) (lf 7449731143) (lf 7449731143)) (node (lf 1941613) (lf 6272586621870053474326) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 116557292929048) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 954857684640104492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967005383) (lf 139653278580836) (lf 14967005383) (lf 14967005383)) (node (lf 2040055) (lf 8191120065332397817882) (lf 2040055) (lf 2040055))) (node (node (lf 14966579351) (lf 1008906381418037302) (lf 14966579351) (lf 14966579351)) (node (lf 106115557171377) (lf 954875276826345524) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321375) (lf 5903633720499123699724) (lf 15101321375) (lf 15101321375)) (node (lf 3195139) (lf 7674737337554715590692) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 4630618117) (lf 4630618117)) (node (lf 7046832169) (lf 3892641816) (lf 7046832169) (lf 7046832169)) (node (lf 120410416455883) (lf 954875276826345530) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407277777063) (lf 6493974571253223391252) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433759) (lf 3285391) (lf 1433759) (lf 1433759)) (node (lf 26941189365801) (lf 426024) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750363153) (lf 17046683720) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503584176538181550126) (lf 7674584207470803320854) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 50031738740763) (lf 100059182333963) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751532957843482) (lf 1026915279751823404) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232909840411) (lf 1103509462121775126) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018041) (lf 828752502127362080) (lf 17249018041) (lf 17249018041))) (node (node (lf 15100813457) (lf 105562176553024) (lf 15100813457) (lf 15100813457)) (node (lf 5033746499) (lf 14630469684) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401323032608) (lf 7231817308207136849932) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326217) (lf 7305766428382346068006) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899282969) (lf 3162439) (lf 4899282969) (lf 4899282969)) (node (lf 26941055082509) (lf 112155286781976) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 1144037459110920250) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870067985174806694) (lf 6494001592850987663380) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 3219847) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 139646432919592) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 126457528238156) (lf 6107586627) (lf 6107586627)) (node (lf 1007667) (lf 891813891356016662) (lf 1007667) (lf 1007667))) (node (node (lf 14832328845) (lf 1138728) (lf 14832328845) (lf 14832328845)) (node (lf 69823216672799) (lf 116559775957036) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810525) (lf 1103496269726875696) (lf 1810525) (lf 1810525)) (node (lf 2007229) (lf 1071957877122252832) (lf 2007229) (lf 2007229))) (node (node (lf 12013887651) (lf 589835) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 981884780365168694) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 6494001588452941152268) (lf 6913040483) (lf 6913040483)) (node (lf 3162391) (lf 855785096081817648) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548875) (lf 3162407) (lf 1044942878038360132) (lf 548875)) (node (lf 25841275035683) (lf 14227767307) (lf 25841275035683) (lf 25841275035683)) (node (lf 1630279) (lf 112162400469046) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 1071957875780075532) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13758505101) (lf 3375445) (lf 13758505101) (lf 13758505101)) (node (lf 6936768500368374268044) (lf 1144037459110920216) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132620) (lf 123158187999296) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960203) (lf 8191237155624174780436) (lf 16040960203) (lf 16040960203))) (node (node (lf 12013756563) (lf 94560952975371) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 14630469672) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832803989) (lf 126458467762266) (lf 14832803989) (lf 14832803989)) (node (lf 2040053) (lf 6272613645666841002010) (lf 2040053) (lf 2040053))) (node (node (lf 6375596059) (lf 116553870114827) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028256) (lf 119852807700532) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690034719) (lf 6272559594774731063308) (lf 53332690034719) (lf 53332690034719)) (node (lf 1153061708849987774) (lf 7453277329477995986980) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1597579) (lf 3244337) (lf 8560181067388035842110) (lf 1597579)) (node (lf 819750800901554310) (lf 15301959780) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436416071) (lf 126456051843126) (lf 5436416071) (lf 5436416071)) (node (lf 61029942616103) (lf 7231799298206673846292) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 9961593105864873607178) (lf 3408225) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 7449600047) (lf 981879282806915112) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 1008922871206674504) (lf 14966989007) (lf 14966989007)) (node (lf 1941733) (lf 6051252714582900473878) (lf 1941733) (lf 1941733))) (node (node (lf 1252017190694215698) (lf 119856096296984) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 9076653869361651826838) (lf 1144008871808237612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14966907031) (lf 134705744666728) (lf 14966907031) (lf 14966907031)) (node (lf 17114783927) (lf 8560081968405024210970) (lf 17114783927) (lf 17114783927))) (node (node (lf 35736342749209) (lf 12214951990) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197695665) (lf 1035940071326974004) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114587355) (lf 828744804203675660) (lf 17114587355) (lf 17114587355)) (node (lf 3260675) (lf 828759099599880230) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3244351) (lf 13221601413) (lf 13221601413)) (node (lf 10994466657705893576714) (lf 327704) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198019) (lf 1144026463994478650) (lf 13893198019) (lf 13893198019)) (node (lf 131407143526599) (lf 7305631310497920057364) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187857) (lf 3359091) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 100060390408232) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396644407632502259728) (lf 116561923440716) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040911023) (lf 7231871356900223533078) (lf 16040911023) (lf 16040911023))) (node (node (lf 85232590957989897410068490) (lf 9060286504) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1548461) (lf 105564659515436) (lf 1548461) (lf 1548461)) (node (lf 104576584816600607743361050) (lf 1103490771363348516) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007707) (lf 7305658338692754096160) (lf 1007707) (lf 1007707))) (node (node (lf 1335331) (lf 12885426187) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 15033172020) (lf 13624713411) (lf 13624713411)) (node (lf 15101321377) (lf 8191048000041778364428) (lf 15101321377) (lf 15101321377)) (node (lf 3260685) (lf 7674737338654227218470) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1188989886728962052) (lf 3293511) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 11068532859376786243596) (lf 1026926274868150296) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130306155323595) (lf 1144040757645852730) (lf 130306155323595) (lf 130306155323595)) (node (lf 57731273498665) (lf 8191102047635353419796) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14027202705) (lf 3441021) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 112155286896680) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 8412697198885266473044) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 7305766419586253045782) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684894349) (lf 94561892663307) (lf 12684894349) (lf 12684894349)) (node (lf 106115691372719) (lf 123156845821996) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510321749) (lf 114361558278224) (lf 6510321749) (lf 6510321749)) (node (lf 1153055660864929980) (lf 8560172043696106668064) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 29140078370853) (lf 139646433034251) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926090784102505085681668) (lf 12214288438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876195) (lf 8560036924712169029644) (lf 1876195) (lf 1876195)) (node (lf 3293463) (lf 1044936280431722544) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 9518817198302440800260) (lf 3309863) (lf 999907981276201030) (lf 9518817198302440800260)) (node (lf 56628540153895) (lf 1008926172627337306) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736546106405347394) (lf 8486457137089800208438) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 125909316706469) (lf 7453376395475658784780) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 13758734477) (lf 3539285) (lf 13758734477) (lf 13758734477)) (node (lf 8707709974640019669132) (lf 1117019159478976536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465227) (lf 9371972915721065496640) (lf 5436465227) (lf 5436465227)) (node (lf 16040878251) (lf 8191246162823429537812) (lf 16040878251) (lf 16040878251))) (node (node (lf 46732801122323) (lf 100064886702104) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107859607) (lf 15301640232) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728711) (lf 125359358771296) (lf 1728711) (lf 1728711)) (node (lf 8523817079) (lf 6272640667264605274138) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805829787) (lf 425995) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421873) (lf 139646432919604) (lf 106115691421873) (lf 106115691421873)) (node (lf 105785658228184424664121374) (lf 7231790286609372577804) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17249067233) (lf 891813892295540772) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 8191291226307494019142) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 15436177510) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028805) (lf 105557948629050) (lf 7047028805) (lf 7047028805)) (node (lf 65427854647335) (lf 8559964871516177481748) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1433745) (lf 3391845) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 1116987273641295912) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 14630469704) (lf 16040714443) (lf 16040714443)) (node (lf 15906676909) (lf 7231844335302459260950) (lf 15906676909) (lf 15906676909))) (node (node (lf 12282159251) (lf 1105944) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261814) (lf 7822239236948668891180) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843413) (lf 1103478675124649996) (lf 1843413) (lf 1843413)) (node (lf 2039929) (lf 936849887898239002) (lf 2039929) (lf 2039929))) (node (node (lf 10625612834976808763408) (lf 112159514787898) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 9445602264933595545776) (lf 1008922871206674484) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17114587343) (lf 7674521151578461880332) (lf 17114587343) (lf 17114587343)) (node (lf 3514795) (lf 855785095410728998) (lf 3514795) (lf 3514795)))) (node (node (node (lf 882795696851353733) (lf 3375425) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11611234467) (lf 1026915279751708696) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 1117009263874179130) (lf 1679437) (lf 1679437)) (node (lf 135805726941351) (lf 6125057704176870785044) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957261) (lf 3375481) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 1116992771199516712) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322190992) (lf 119860458373196) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140203773452463) (lf 8560036930209727168534) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 981871590588432522) (lf 116557561364520) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823350956091) (lf 1144008871808401452) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066907) (lf 134702523793446) (lf 122610245066907) (lf 122610245066907)) (node (lf 893021) (lf 7305703374689027883040) (lf 893021) (lf 893021))) (node (node (lf 3422871587) (lf 116557292929096) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 1117018059967332404) (lf 14161600707) (lf 14161600707)) (node (lf 15101304993) (lf 828750301761896460) (lf 15101304993) (lf 15101304993)) (node (lf 3211535) (lf 8781587019075087368230) (lf 3211535) (lf 3211535)))) (node (node (node (lf 221195) (lf 3195211) (lf 221195) (lf 221195)) (node (lf 130304007577771) (lf 136347495497752) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713566560397) (lf 12885491776) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500738633) (lf 7674638249566820237332) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812111379) (lf 3359103) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461703204) (lf 954875276826345512) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698569923) (lf 123159530176596) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 7453367393773962166294) (lf 2007219) (lf 2007219))) (node (node (lf 990879889287708812) (lf 954857688331354156) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 140200686117023) (lf 9371972904725949218860) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832853205) (lf 1103490773510832196) (lf 14832853205) (lf 14832853205)) (node (lf 14093884496544902529086) (lf 8560226086891635212320) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 55528894341157) (lf 981896878281670732) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 7527136373262611120182) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 8560054939110678544396) (lf 15504007363) (lf 15504007363)) (node (lf 3244315) (lf 7674737344151785357360) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 1044946176573243466) (lf 1335429)) (node (lf 10847144907794660253730) (lf 14630871130) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 13893165251) (lf 119858981978166) (lf 13893165251) (lf 13893165251)) (node (lf 130307497435301) (lf 8191264172823892541452) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 385041) (lf 3490139) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 1144050653250650136) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 139650862661696) (lf 5302214727) (lf 5302214727)) (node (lf 130857723248810) (lf 8560199058696801173524) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10182981044251920580612) (lf 105562176487448) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 100617327796375) (lf 16643981352) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826967) (lf 139653010145376) (lf 1826967) (lf 1826967)) (node (lf 8523800631) (lf 6494019610548032061466) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579287) (lf 100064618414134) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744825) (lf 123151745351732) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025195727) (lf 8191020978444014092300) (lf 123710025195727) (lf 123710025195727)) (node (lf 17248821441) (lf 1071957877390688292) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 303109) (lf 3359031) (lf 8191291228506517274698) (lf 303109)) (node (lf 57727649128487) (lf 17046757502) (lf 57727649128487) (lf 57727649128487)) (node (lf 99739700883462732043010058) (lf 1035933474257109050) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608643271) (lf 7674539170375017906196) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695883) (lf 3457383) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 112155286732840) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 15301640264) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 8560009908611962896406) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1677910037) (lf 139646432641035) (lf 1677910037) (lf 1677910037)) (node (lf 16644571321) (lf 9150404810258172526636) (lf 16644571321) (lf 16644571321)) (node (lf 16644833492) (lf 936830094608564244) (lf 16644833492) (lf 16644833492)) (node (lf 206716307144808) (lf 7453376403172240179226) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 12953329823) (lf 125351036928011) (lf 12953329823) (lf 12953329823)) (node (lf 9445602263833815416992) (lf 1117009263874179124) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 53332690051105) (lf 6125012663782550487052) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211529) (lf 936849888703545382) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4899151877) (lf 3547567) (lf 4899151877) (lf 4899151877)) (node (lf 26941055131685) (lf 426008) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 1144034160575987770) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266394278) (lf 7453223277486374420500) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288604689) (lf 3473785) (lf 3288604689) (lf 3288604689)) (node (lf 97318457409680) (lf 116553870164008) (lf 97318457409680) (lf 97318457409680)) (node (lf 123159329734800) (lf 9150593979034708475980) (lf 123159329734800) (lf 123159329734800)) (node (lf 974931) (lf 7674638250666331865110) (lf 974931) (lf 974931))) (node (node (lf 14832378011) (lf 126452897726504) (lf 14832378011) (lf 14832378011)) (node (lf 34638576148511) (lf 112161729380396) (lf 34638576148511) (lf 34638576148511)) (node (lf 999920078253867162) (lf 1103509463463952426) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2105565) (lf 891813892027105312) (lf 2105565) (lf 2105565))) (node (node (lf 15235063971) (lf 123154631229512) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 17046683700) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17248821409) (lf 828752500785184780) (lf 17248821409) (lf 17248821409)) (node (lf 3326223) (lf 891813892698193962) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1269899) (lf 3391821) (lf 1269899) (lf 1269899)) (node (lf 130303739125901) (lf 13690830872) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724033677) (lf 9371864829330008408128) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835916005) (lf 909828289731313684) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5570224147) (lf 3539327) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 13690830888) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879316) (lf 126458065109076) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1859795) (lf 7453376400973216923670) (lf 1859795) (lf 1859795))) (node (node (lf 990895282853150860) (lf 11543085067) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1144019871287656622) (lf 100060390408244) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101305037) (lf 1103509466014089296) (lf 15101305037) (lf 15101305037)) (node (lf 141304358887647) (lf 7674593222366639472676) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125905692565637) (lf 13691314252) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 105565330604086) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 8560081960708442816524) (lf 1876069) (lf 1876069)) (node (lf 3178785) (lf 882809992917844030) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 909834889216999492) (lf 548869)) (node (lf 1026915284114751620) (lf 1008922874092453972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026937276495052932) (lf 7822338321638029361206) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 107598678076773038304280644) (lf 936849886958714892) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9887797105876965343236) (lf 3260753) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304007577741) (lf 14630469656) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 9371900858127027437632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16644907238) (lf 8560145015501272629268) (lf 16644907238) (lf 16644907238))) (node (node (lf 10403111059) (lf 112159246352395) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 14227767336) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916693) (lf 123159932829786) (lf 14295916693) (lf 14295916693)) (node (lf 958565) (lf 8191291199919214952470) (lf 958565) (lf 958565))) (node (node (lf 6375612447) (lf 9060286516) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 1144014369366392884) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 5903624713299868942348) (lf 1826911) (lf 1826911)) (node (lf 140203773386943) (lf 828759099465662500) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597575) (lf 3391789) (lf 1071984267011932264) (lf 1597575)) (node (lf 127005338427555) (lf 1117015861950873696) (lf 127005338427555) (lf 127005338427555)) (node (lf 57729259987013) (lf 125356540198966) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 6124994653782087483412) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 385055) (lf 3277151) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 94562832187432) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 13690830920) (lf 7449862223) (lf 7449862223)) (node (lf 7315693645) (lf 7231817313704694988822) (lf 7315693645) (lf 7315693645))) (node (node (lf 30238247673875) (lf 116557561364504) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653869361651925158) (lf 1008900880973856812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967005335) (lf 136354877866086) (lf 14967005335) (lf 14967005335)) (node (lf 16712130743) (lf 8560054946807259938842) (lf 16712130743) (lf 16712130743))) (node (node (lf 14966841503) (lf 1026920779927552054) (lf 14966841503) (lf 14966841503)) (node (lf 106115557171361) (lf 981896874993221684) (lf 106115557171361) (lf 106115557171361)) (node (lf 140202833862863) (lf 6124994649384040972300) (lf 140202833862863) (lf 140202833862863)) (node (lf 3219847) (lf 8560181053094384680996) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331929636) (lf 4832165912) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13893214411) (lf 1008918473160097850) (lf 13893214411) (lf 13893214411)) (node (lf 135805324288199) (lf 828750302298767380) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695903) (lf 3309935) (lf 1695903) (lf 1695903)) (node (lf 35737416622125) (lf 136347495333928) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553310987325458780586000) (lf 8043735291414593568844) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13503584176538181550126) (lf 8191093041535610290198) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 50031738707987) (lf 9328607272) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104749883086422042) (lf 11543199788) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357961290) (lf 1103490771094913056) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712016057) (lf 7305649331493499338784) (lf 16712016057) (lf 16712016057))) (node (node (lf 15101075617) (lf 1008911878707740736) (lf 15101075617) (lf 15101075617)) (node (lf 5570617411) (lf 1144034160575987764) (lf 5570617411) (lf 5570617411)) (node (lf 123710025212113) (lf 7305604284502109274124) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178765) (lf 7305793449980110340134) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188972293469110276) (lf 3211591) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 59926672416805) (lf 126450682773528) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344237589254090412032012) (lf 15301640250) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 828753600833699860) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 3375485) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 1026926274868150312) (lf 3691421747) (lf 3691421747)) (node (lf 1745107) (lf 136353133035596) (lf 1745107) (lf 1745107)) (node (lf 811091) (lf 936849887629803542) (lf 811091) (lf 811091))) (node (node (lf 10805747853) (lf 136348502523944) (lf 10805747853) (lf 10805747853)) (node (lf 96111964126363120197550110) (lf 9371900847131911159852) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321755) (lf 1103509463866605616) (lf 6510321755) (lf 6510321755)) (node (lf 1941725) (lf 7305766425083811184672) (lf 1941725) (lf 1941725))) (node (node (lf 15235113123) (lf 1138760) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 1008906378532044854) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913024067) (lf 828753600296828940) (lf 6913024067) (lf 6913024067)) (node (lf 3211543) (lf 882806693846089776) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286739) (lf 3211559) (lf 1071964475802632260) (lf 286739)) (node (lf 30239321546787) (lf 14228217940) (lf 30239321546787) (lf 30239321546787)) (node (lf 56629748359235) (lf 9371864823832450269238) (lf 56629748359235) (lf 56629748359235)) (node (lf 107598678076773038304034852) (lf 7453340366678639755276) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 11610988677) (lf 3391829) (lf 11610988677) (lf 11610988677)) (node (lf 8707709976289488486564) (lf 15301640216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 9150593972437638709312) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960171) (lf 8560172037099036901396) (lf 16040960171) (lf 16040960171))) (node (node (lf 14161240211) (lf 94567328481304) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 1026943867054456872) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295802005) (lf 136354072559706) (lf 14295802005) (lf 14295802005)) (node (lf 2007269) (lf 7453205266386399789082) (lf 2007269) (lf 2007269))) (node (node (lf 4228112407) (lf 119852807651339) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 123151745237044) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825498701903) (lf 6493920523659648335884) (lf 69825498701903) (lf 69825498701903)) (node (lf 1153061708313116862) (lf 8560081973902582349860) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1335443) (lf 3309873) (lf 7674737355146901635140) (lf 1335443)) (node (lf 1035923583015338118) (lf 1144039658134208523) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028807) (lf 9371981917422762115126) (lf 7047028807) (lf 7047028807)) (node (lf 57731273252903) (lf 7305586274501646270484) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187979) (lf 3440993) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 1008900880973791272) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 1026937269984591944) (lf 16040730831) (lf 16040730831)) (node (lf 1941709) (lf 6125039690877872898070) (lf 1941709) (lf 1941709))) (node (node (lf 1252030385236410391) (lf 123154362794008) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 9076653868811560468630) (lf 819749694074175532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577716375) (lf 666609718516678668) (lf 16577716375) (lf 16577716375)) (node (lf 2023655) (lf 882806692369694746) (lf 2023655) (lf 2023655))) (node (node (lf 35736342700049) (lf 105557411708939) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197695649) (lf 13690830900) (lf 141300197695649) (lf 141300197695649)) (node (lf 14967070879) (lf 7231799293808627335180) (lf 14967070879) (lf 14967070879)) (node (lf 3318163) (lf 7305703377987562766374) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3277119) (lf 11074183301) (lf 11074183301)) (node (lf 10994520702001000833034) (lf 139646432772120) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14698537163) (lf 1008922871206674490) (lf 14698537163) (lf 14698537163)) (node (lf 131407143526567) (lf 7674566191972782178324) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 139277) (lf 3391859) (lf 139277) (lf 139277)) (node (lf 91880723694654925561987088) (lf 954863182198259752) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085573325) (lf 9371900864724097204300) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718415) (lf 7305658333195195957270) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671579283) (lf 9328721960) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 9371810775139363586092) (lf 1564735) (lf 1564735)) (node (lf 122610379350219) (lf 1103509463061299236) (lf 122610379350219) (lf 122610379350219)) (node (lf 1007675) (lf 7674593220167616217120) (lf 1007675) (lf 1007675))) (node (node (lf 2617548835) (lf 1144019866924613643) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1117015860944044084) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490641) (lf 8559982881516640485388) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293453) (lf 8191246172719034187814) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188989886728962064) (lf 3342663) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 97318390292645) (lf 12885426200) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 16643981370) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500755017) (lf 8560036929110215540756) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 936845490254913676) (lf 3473789) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12282388643) (lf 116553870278696) (lf 12282388643) (lf 12282388643)) (node (lf 1794259) (lf 119860995244116) (lf 1794259) (lf 1794259)) (node (lf 2023669) (lf 7674701301061115166742) (lf 2023669) (lf 2023669))) (node (node (lf 14832377997) (lf 864785690750451723) (lf 14832377997) (lf 14832377997)) (node (lf 106115691372703) (lf 9371954890327439704108) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321741) (lf 134705745166440) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 7453376406470775062560) (lf 2089087) (lf 2089087))) (node (node (lf 55528357437477) (lf 954875276826345483) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926681079912863791333380) (lf 1116992771199549494) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 828755799320117260) (lf 15369789635) (lf 15369789635)) (node (lf 3326231) (lf 7305766433879904206896) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 1044943977549987910) (lf 1106053)) (node (lf 56628540137507) (lf 1026940568519524363) (lf 56628540137507) (lf 56628540137507)) (node (lf 1468229558448218178) (lf 116560447045686) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 130307766132933) (lf 7674737324360576057356) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7527046280383705464964) (lf 3359067) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 1144040757645852696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 126456722931776) (lf 5436465223) (lf 5436465223)) (node (lf 16040681643) (lf 8560181044298291658772) (lf 16040681643) (lf 16040681643))) (node (node (lf 46732801155093) (lf 9060171800) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669479) (lf 1117018059967332392) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728663) (lf 9371972933313251541088) (lf 1728663) (lf 1728663)) (node (lf 8121147495) (lf 828753601236353050) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805829783) (lf 1138740) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421857) (lf 1026926274868150324) (lf 106115691421857) (lf 106115691421857)) (node (lf 12913288357932668928030) (lf 7305577262904345001996) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 17249067201) (lf 936849888569327652) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1089541) (lf 3473717) (lf 8560226107782356140102) (lf 1089541)) (node (lf 26940786663461) (lf 16644104312) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047094345) (lf 918839882200645690) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798886) (lf 6272586620770541846548) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695889) (lf 3424613) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 1144008871808172072) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 1026943867054456904) (lf 14966972615) (lf 14966972615)) (node (lf 15906480301) (lf 7305631311597431685142) (lf 15906480301) (lf 15906480301))) (node (node (lf 12282224791) (lf 196619) (lf 12282224791) (lf 12282224791)) (node (lf 136352328261814) (lf 8264961094718503436332) (lf 136352328261814) (lf 136352328261814)) (node (lf 2040021) (lf 1103509461450686476) (lf 2040021) (lf 2040021)) (node (lf 1693419988264583272) (lf 7453340374375221149722) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10625756950164884619280) (lf 116553870163979) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 9445602264933595545760) (lf 1026937269984591924) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 17114587295) (lf 8191029985643268849676) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 882806693175001126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3408193) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 11543085080) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921925) (lf 1144030862041055290) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143297191) (lf 6493992585651732906004) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 270353) (lf 3408249) (lf 270353) (lf 270353)) (node (lf 106114751766673) (lf 1144014369366392872) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912791199888) (lf 9150566957436944203852) (lf 114912791199888) (lf 114912791199888)) (node (lf 1144045712428351662) (lf 7305676347593705472022) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10805797013) (lf 119856096297000) (lf 10805797013) (lf 10805797013)) (node (lf 69823350956087) (lf 7822338316140471222316) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245001371) (lf 101166210834470) (lf 122610245001371) (lf 122610245001371)) (node (lf 1711434936395595868) (lf 8560081971703559094304) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 11208532131) (lf 116557561364552) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 1144039658134208564) (lf 15235342531) (lf 15235342531)) (node (lf 123709890896033) (lf 7305631306099873546252) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244303) (lf 828759099868315690) (lf 3244303) (lf 3244303)))) (node (node (node (lf 352267) (lf 3244363) (lf 352267) (lf 352267)) (node (lf 103915460059301) (lf 139646433034264) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886871693) (lf 1144019866924679232) (lf 130305886871693) (lf 130305886871693)) (node (lf 66527500738601) (lf 8560081965106489327636) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (node (lf 1387172460461703188) (lf 981896874993221672) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14698569875) (lf 9150593983432754987092) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 7674728322658879438870) (lf 2023651) (lf 2023651))) (node (node (lf 990895282853200020) (lf 981879286095626284) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 140200551833775) (lf 126455380754476) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832853197) (lf 1103509465208782916) (lf 14832853197) (lf 14832853197)) (node (lf 14093884496544902398014) (lf 6494001601647080685604) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 55528894275589) (lf 1008918476045942860) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377182403) (lf 7822284278442500816950) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 8781415867995595816972) (lf 15504007331) (lf 15504007331)) (node (lf 3277083) (lf 8191246178216592326704) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 999913478834339920) (lf 1597573)) (node (lf 10847144912192706764834) (lf 1144034160575987723) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15503777987) (lf 8412724203990356328502) (lf 15503777987) (lf 15503777987)) (node (lf 9003074085041039229124) (lf 8781559983183671934988) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 647185) (lf 3539291) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 94561490010152) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 954875276826345544) (lf 6375989323) (lf 6375989323)) (node (lf 130857723052202) (lf 8191291198819703324692) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 14295408787) (lf 9060286488) (lf 14295408787) (lf 14295408787)) (node (lf 105015642742935) (lf 17046683688) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023623) (lf 9372063005305799114848) (lf 2023623) (lf 2023623)) (node (lf 7986798647) (lf 828755800259641370) (lf 7986798647) (lf 7986798647))) (node (node (lf 12819095707) (lf 954863185889493046) (lf 12819095707) (lf 12819095707)) (node (lf 106115691323553) (lf 125351037042740) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202833862875) (lf 8559955859918876213260) (lf 140202833862875) (lf 140202833862875)) (node (lf 1157564758855778496) (lf 7305766427282834440228) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 565253) (lf 3522871) (lf 8781695128555888640080) (lf 565253)) (node (lf 7046766631) (lf 17046683659) (lf 7046766631) (lf 7046766631)) (node (lf 12175202411205714526218) (lf 12885426234) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 128108608643239) (lf 8191048004439824875540) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1302663) (lf 3162479) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 116553870114856) (lf 16040452263) (lf 16040452263)) (node (lf 44535523156041) (lf 1144039658134208584) (lf 44535523156041) (lf 44535523156041)) (node (lf 1648386740300070958) (lf 6125057705276382412822) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 2214797335) (lf 94567328481320) (lf 2214797335) (lf 2214797335)) (node (lf 34638576050203) (lf 9371765739143089799212) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 1103509461987557396) (lf 1794139) (lf 1794139)) (node (lf 17249018103) (lf 7674737332057157451802) (lf 17249018103) (lf 17249018103))) (node (node (lf 15100813471) (lf 475147) (lf 15100813471) (lf 15100813471)) (node (lf 1597507) (lf 1144030862041055284) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 6272586616372495335436) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227913) (lf 999900283486847014) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2751668241) (lf 3195205) (lf 2751668241) (lf 2751668241)) (node (lf 26941055131661) (lf 1026920777309929496) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140421) (lf 1026943867054456890) (lf 51132727140421) (lf 51132727140421)) (node (lf 8781695141208057757862) (lf 7674584206371291693076) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5436088337) (lf 3506553) (lf 5436088337) (lf 5436088337)) (node (lf 864788446912544912) (lf 123151745237032) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 9371954907919625748556) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 8191147084731138834454) (lf 974899) (lf 974899))) (node (node (lf 10403094669) (lf 126453166161960) (lf 10403094669) (lf 10403094669)) (node (lf 69823216705591) (lf 9371864818334892130348) (lf 69823216705591) (lf 69823216705591)) (node (lf 999920078253801626) (lf 134702523875376) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2105533) (lf 936849888300892192) (lf 2105533) (lf 2105533))) (node (node (lf 11476983971) (lf 125353386082376) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 100060390441014) (lf 1613893) (lf 1613893)) (node (lf 141302345375905) (lf 7305649320498383061004) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195157) (lf 1044936280029069354) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1400971) (lf 3457357) (lf 1400971) (lf 1400971)) (node (lf 103915728511141) (lf 1144026463994478616) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301325) (lf 8265096213702441074752) (lf 121510062301325) (lf 121510062301325)) (node (lf 136355080093924) (lf 936849887495585812) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10134659219) (lf 9059893259) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 1144026463994478632) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544308434414017740820) (lf 136353669906516) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859763) (lf 7674737329858134196246) (lf 1859763) (lf 1859763))) (node (node (lf 1302559) (lf 11543863340) (lf 1302559) (lf 1302559)) (node (lf 1144019871287656606) (lf 954863182198259764) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1843421) (lf 1103509466953613406) (lf 1843421) (lf 1843421)) (node (lf 141304358887615) (lf 8560036937906308562980) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 94569074278532) (lf 13690830859) (lf 94569074278532) (lf 94569074278532)) (node (lf 125908377182341) (lf 9371810780636921724982) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930430972003) (lf 855785093665898508) (lf 59930430972003) (lf 59930430972003)) (node (lf 3211553) (lf 891817192172601406) (lf 3211553) (lf 3211553)))))))
set_option maxRecDepth 524288 in
private def p43281 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x476611c803d00cd475e8af882ca3ab447c3dd51d3827e035c11d829d2209474601f843500d1473e1c482d2a39b16fc26651cb82fe02cc062877106d20e1c1705105a27a22a440a821b001e0014882513d8f861fb489e5133a26608828e4c13f025d471e3b88368909f231442751c58166031417051c384b60b628e0d1370fe91f5600a80ad0faa1e92410c8a9104146fe06484da90c3234c43051bd840a46ee0ec8292a37303fc87d51b787720cf2437c85310dd46d61cc82e08f631ec405651b3809609e48d8c1d903fd445e19f80ad222e052283ac0ad099a41d43e951af81ca0b628d6d1610369448e0eb9122a357033c04280692353457c3e5424b867e092a876c05921d9469e0cf91a585660e028d1c0770495460e3829182a34304040be519f85960e428cec3550715210e4758842a337035c0c181b50256466689b8800a32f03a417051959116214c3e8519390421f3e45487cea323039414082d8a31f03a48c6c2b105c1462e46c8858a3130ac411647398e72461e3ab88d711d623a28c2c247106e206646588188e771c1427085690e751ed63da8892a1db0ac487651838e2a1ce244cc8eb1131434e89b881e9083434c42048d991b623628c0c7db0159223e475888ea2ff1c2c09d82f6a13f1c2c17482f69037206c84f82ce8f730e2c3dc8840a2fb0ba417a517b833e0e128bcc66920b945de176835f068523d647b88f521bd45d638282e90686210447b88d50e7145ce25780caa2e312ec2dc516f83ae07fa8adc70b22b543ee02b81a321f5456e174915aa2db1f6440980ad0d76088a8b5c24d103b02b43ea881ca2d3238c40d5167870e0b4a8b2c1d30c66088a8b1c8d310214586400915f91a61efa8a8c23b22a1457609f81b4a2b70bd48648342a2b323dc420515781d6176c0e55155818e0e128a9c70b05ea437439c482b903a20ac16851518076019a3e4c8e50f91453e87982d0a0c31bb43ab90611199453603b81d322860934407914b91ca2072899d133102144ae0e383bc901b060405680870f631f4c47187c68f5f21bc05687b10fb91e8e40688150f461ebc3dd886d225545263eb80ac8f5702b43e987d70f461eac3dd8869225744ac035514791a621a28a2c815115221b28a1c1d304394506319913f878a106a89ec067000604aa89dc085059e1f24415c8e5105544e604084a9019544d689a80aca26344c4056513791a61fa289ac7e92267234c3eb51318fb24254095512f815a1f5c896c7ab0fd204c2417c7af105d44ae00384148fcb238c3f2512983e22ca2893c03d01ae04fc892c06721e302b487887baa2470af402c831104591fde46287f6a20344044065121831204aa88fc7a30fca04b288ec8e310191fce47287f290cb238c432511b815a1f5c88cc7ab10d2104a88bc7f30fab23943ea511582961e9e3f987a722271f540565111873e0e02887c7fd036d443607c910b815a1f5c884c7ab0fd204b2883c0ff02711fae3f588c510254416095806722071f94880c8e30f7543fe3ff87df91ca1f7a87ec7af102943ee1898138a1f30acc07282dc8413205405687af0fb50806100801d0411055603e8154a1ef074c10d4155820e055287ac2cf21e702b441490f191c61f4a877c059057a43b60eb822ca1d7143c09150e98e2a1dd4873d04f0e6d439600f803303fd239e4738756a0a301f40aa437f8e2a41421bec37f018a0df241fc0c707011ede3db883ea193432442050e383c2078c38150b386961614859473b89fa224c39d87b58f6a237a870c08d0921437e38a90cca16f42dc42050dd91ae20ce47588328f6723643d988590715436e84480348f731ee442a50d983b2435e02582028eef1c743bb50d583620e32869c7b910aa0e3241ec8f7107943462e090cf911e23ac45650cd8e961dda41ac835071a1ecc42c50cb91ea432647b8830a18f0bdc845c757211620d2862c7050e75430e17382150609224646d8890a1831c843c550bf809e080a85ec89d1166211a85dc88d112f23dc44b50b9912e42de47b88d4a16b236c41a50b3838602340bc50658de24192858c34b0ed942be15c8258a15b1abc2bb844b090d42ae2e084dd91b2236c45744d389a602dc26e50a98f261d22853c01b0062100a852c1d904ee0962851c52d0a4a04422ebc3d30bad4286002829d043a0b44406909f91c620a2425c8e3109542763cb909b86921db284cc05b0e5e108a84bc86b212b23143f550938846424631e86470e05423e05e80c3006942363ab88b72117236c476508983b6077438150878e8e14f2842c4bb0195420e2be848ca103125426548a191c6228283fc57d092141f62e8907b895a136a83cc0e920ef0eac170507591c622022efc2b50dad175e04084b108a5173e2ef85d70ed9171e2e785c70ed941b604083cd20d941ce255907180b60f2c211506f8336174425685b8a0db11a42548452a0d71adc37990698b0a0d343b650678de641961a590638b0a1db2830c8f711cd417e0ef8258a0bb1c1439c860911ae22d647588b4a0b71bcc35b857d0ed9416632b9040a0af159c2a45055820a043c0bb50538e0a1c543a586610cca199c35c90518e721dd4827c8d5209b23dc47a504b8e0a19ec39e50498e0a411e38c873a89db13ac2768034a08b1c1439d86df05e9410e3a782ed06a20d02820c1df056e08d239bc7050e6d) (q (ReplayFast.packedGroup 6 0x4b48e0814aa54722a4361528da51a0dea950c78706f94a7e01281fea53b096c04b529b84364a6617e837aa52f1e1c1c25295a112081a949c4b920e14a463c38380a51f0df41bd872b251b0b043c4528b85fa0cca944c3c108294a1e1cd8332a50b120404b52838e561e22940c6b1051d49fe0d19106a4fb062407c812c852312e4065428d85221da4146527b8d5e1db2846c78705820e0a306d08d0c1949e6160837aa4ef186c20352758fca4482939c38706f549c63f288eaa4df039c23e8096a4db186c935c3cb080d49a6410824ca4cf1ac41495193810a464c126481b80ee09740e8881a90570a6c0e8882b049949961e883cf0e054956025828b090a025a923c18d116548ee0339103224148d6160877f070548be3ca872b0b461e22404c809103d48ae47688b10b81486614e82372277034c02182652275484607584d4a40f204c84a8130a40304fc89051ff8e8e1a1a8f9c733064d0cb692a8250864b0c9437d832ca3d7451420a51e781f204c23ebc0590fad1f4e07087d2a3c70634886511580f2445240dc29b103544ee039913aa3bf01cc8f351758e3245d28b6c2ab22d92036068880ca127016c84951d381c248d28e7c07923c5473614e91fea357127491751278306449a125c077049545de06d9218a2b712648e6514d853e473a89fc079245543a625391f2a0af0aa490848f7893e44fa479c07323550dfe3a5837e91e3060c92348ef80b648ea475c18323d523a60c191d291cb125c90048e380e6481a46dc2a32299234e3a7915a91971d3c8bb48c9809e07fa463c74b21d11dde3a587768a971d342a545478e9a151a305c7070c151836383860c829301d40a4408980e60222126c0770499052e03a814a829b01d40a6408580e6021221fc079087d10f603c843c888301e4220408780e6021a17cc70b05f10bde38582f685f71c2c17d44ff8e1213fa281c7090a051406384850089fb1c2427e42f58e160bd2128c07704a1110e03c84428ee71d2c3b943418e9e0d022a6c74d0a9915263a68548918b1d3482b43478e9e0d1a1a2c74f06890d0e3a783428e7b1c1439e44fb8e1213ea3bac74b0ee91de63a58778849f01dc127460f8e0e183a303c7070c0d18263838608916f236c45b48bf91d623a243ec8eb10f9209e47588268f53234c3d4480991a620223f0c8d30fc122ce47191de8f43238c3d0487391c622fa42ec8e310e5216e42e885a90932174424483b90ba20ea458c8b311612276459889c912722cc44948bd919622f243fc8cb10fd21c646588709173232c45c47ad91ee1eb2429c853119122ae42988aa9117214c445486390a6218a454c8a9118d202e454880a914f23144534803918a200a3d2c8e50f49217e472885e900f2394403475791e61d5a476c8f10ead23a6474875691a323bc3ab48cd91da1d5a376c8d10dd91eb646686ec802b1eb400a47a98f5200523d2c7a500291e863d08014a35b035c8d65263867e062c1528366a24303e4890525d830249728c4c059231145f6385917ca15f01fc85750a98e1a42a2852c07f214941f6075907c88a70204229409780f6025a310c70f0c41416602c9058845b0164116423580b208d2118c059046108be02c822e84670164119425980fe096282fc07f20bd108e02d84228273015c09c461f8e1e187a313c70f0c4d188e38786228c4b1c3c31245118e2214423a4c70d0e91410602c9040a4c31e543b6481b9036093292fc6b30ed946b68d68066a20f015c883525d80ea03d40a4525b8bf200d292cc47d09ad1efe3df88d3105a0b4a8a8c0d922a105d602b8197027105ce0ba876b02e5495e14f80dd07120b3a91fc61b08091f4e91f84990b7e1f4c471888109954956896881ea4a703ac26d52518b72493e2778560a49b03ac26b4851a27a2046454885087772044469884c87670eec3af83b290f7214c43d524b8f8e1fc647187f0a49301cc069826500860212923c0f3027604aa922c29524870394170524180fa068491c47d983ae0812056c0ad0fb223144538592903b2074128523f81c21264056523d8fb202b291dc0ed0956032a91cc0ed246f12b406551e78f6202223f4c2b505c11f8e46287e28faf02b43eb88d30fd2479c0955235885a1322919c077225d21a605687d711a621a48fd523190ca1eea917c0790f5e480a916c45509ad46668cc81baa4570f142215133a26602b287bc2a321ed48a60769224a44f219c43ac8e510e9489603f82af0195488e05687d311c61eec03580050411478631991e0a44302b43e987d711c6234c3dd8869243f01a490ec0070825486e02c82b10195486621984c6a423062c03a9210a42f02dc90ac0c905b9484e1809104a42303e4907c301225d483622a84c8a41702b43eb88d310d24502904c2fd0709481e01c80888fb702b43ed88a9118e1b12902c0b705c1478e06c849d23c5480e24a83c5240310b420a51ff81b2128c31791e2a3f347e405651fd910213228fdc42d083147e63eb91f7a2be01aa8fac0c70166476a3eec7dd015947ce3b88598a3e31dc41b551ef84b60b728f6c50f0a7947ae09f812ca3d302cc06282dca3cf0bf411650758b7e41d28f2d15f1109478e122842f0f5547863d78418a33704fc8cd51df8fa602b28eec25b05a10826104821c919f1d1c19b481591d6233c37647cf8f9e20528edc5db09b5) (ReplayFast.packedGroup 6 0x2592a39c71928e551de14182dca8eb1edc1835469907651a2a39c307218a1ede3db88e0934f020403f86a9134d51c626d848ca8df020403e924ea8db00a405c8138934f4b444d3546b817602bc16e53c1a78213eaa34c8e10e6d519e15b81df045d51968e89463a20604aaa30c2b128ad517e026809695df2c1457a83e715dd51763ac945b83ca079c381545980ee0a6c8c0545783ae08baa2ac34d278d514e24e83c50836489c2215451879e139c20147a1839e1e82a27c0e907560b628a0c4a1228151363198418a89701e424f88b2a89309147e054478552064c8a454458e361dd2a21c0e928830664065543f81d250f60cd80caa8770abc16e54398956135aa1bc2af04de50d60ec8258a8673d747f48fff28630664159942f873e0deaa16c3ab07363fbaa15c66f0cd232f247ac8f511a927e638c873693a350ac4e883e913f150ae1f583e513bd50a622d84571b29508ea11833aa84f461c82454238332508a9a3d3470825509635186af08a5508e29c81caa84312e43c4541f81d6038c6cd541d892e10b49aed35d0831506e28c83d70f121934211541987364a2aa0bc03908b6021aa0ac5450879378e14d829d1bc5504e0278122a8231f1c042540f8cae08d2a06c2b306f5502e8f284c8a813097c8a891a90109501e45888eca80b036c24a910aa80701fc15c80caa803175c9ffc6af0d394ff68368d98a7f703cc07c8d84a7f3043482853f780a64fd630d8204a7e7014c01a53f186f60df416085a327df1e543c453ed8b460df29f5c29b03a20974126440b8962102a9f4ce330a3238ba89ac183226a04ba9f3c19f05720dea213c56d0b8222b4457888f11b2140c27e84270dba1cda9f2c53508054f8e14382e381ca025a16dc2e3016a0b6a9f0d0b510b14f7e1db816b0ed94f761af9049209e43329edc585012a05f29eccbdb27af2b1433b8bd2a7ab0acc1c253d38bca18229e8c5c3116223ea9e7c79b0ed94f3638a873aa7970aec85253c981ce1362205c3d308451006200801f08154f1e0738096a78b013423a93c3879a100a9e0c89311d94efe2c585670b854ef644788b50c0e1b9c27d53bb89d214429dcc35506894ec62bb87150bda112c2ad93b10d354ede1fc8510a76b1ccc29953b38e660ca29d8c6b90b0e1dca9d7c2e706ae0c1a9d6c6fd0c42187c02983cf08054eae1fc8624a753112c99d53a78b3615729d2c845216a427a9d1c5870ab94e862f6869aa73f15dc225855aa73b17c401a454b8b16152a9cdc71521894e6615c8380a72f236427e86dd21894e560908510a72717c42f78034a72313f427d811307be05f424881ab097a17129c7c4e90ab54e36277855ca7171be42ad53798ad24de29c4d18b071906fe0e281bf01954e1e0d585e0a70b1d5c36c90c4a707239c1749159068d4e061748346a6ff461c862537d91362364862537b8f3a1db29bcc4e10a9945ee15c917aa6ef1cac3c8537590da451c87e9149001608729b9c079094222ca9b8c07b01c6032a9b7c01b03fd4db62c290b30696032c03d8178a6d71da43b58486a6d315dc2b05367867e0daa9b2c04f04094d8e3e48866a6c30f14217935f882a4d76918806aa46f066c0759236a6b723dc84b8130a6b30104068808511e24d5e3f287c6a6ab0a7c1c48366a6a71c3c1025351807e0364122843500d54d3e2f9869aa69b034c22e804523bd4d2e2bf817ca69300fc2148415268f48c40344e159c3e18cc70a5345820e05d29a1c5ab268313bc2ad533f8d6e123a954c0b70be64aa296ac08525aa06da99ec18f060204aa99dc4ef0ae6166c2ad533981aa01142318088a5a31ab4968482b84ba20aa99bc2dd0192135a99ac197073e072a999c0b305b94cc607682dca65f12b4953525b8bf6496a996c64d0ca61c0a995c5830ed94ca61eb83d50e054c9e4378412a22f01dc1529116903b01dc152833f10394406880821ca64b11f4991c5db09a5291619f8a44a6430acc1cc930ea63f4994201531b82de4c6c98ec3b107521db298dc16d0b9e0b8417180c9012a136298cc4ab08454c5e091858302f14a161439284a1a7434c128531589c2151a989c50f080d4c460e791d92202086a987c0ed05c14c363dd930b893222ca984c0570346032a983c61b0d114c161d2876ca6071cac3ca85a30f194c0601c843308c601a497fd1a9010d4bf63e2888b09994bee35786a0a21f1f9488752f98bda187a97bc1a305660e64189837aa5370a8c0e980772292458c94d52f5856a0b72979c39f25e30acc8cb52ef854e4522976c0c909a94bae3cb878aa5d3069c1bd52e78b021db2972c33f03160522971c39905660b82970c2b3034e48e2842c1a7210920260e8824d101207e296fc6d725bb17cc35052db8782104a96cc6b105294b5e0db808725ab1f243ff52c989764b22969c32306361c0a842c2c121094b462f686a0a59f1f843e552cd8be61982965c5bb09b545868b081b6a5931e1c95452c78c261c0a962c2e906814b0e2318086a5830e1c945519384be464a95fc03304094af617a883310ae0e2a95dd08904090056096909500294ae625584d4a56f1d1c344428985160a243b652b58c521a1a1cec39d0ed949c693887baa5670f2c20152b180661012957c8b30fba1eec437921d00d54ab6459910ea55722cc8fe52a985821b5a953c5c909b54a963c0876ca383))) (q (ReplayFast.packedGroup 6 0x15dc222934296ef062407c813b2381208e1268823146b214c3604a1d87fe013c3124a0b83624e2439e49238e2e48bc49186c918d5248e981922f0582168c3ca87170e321b7436c87051416248ca528379294e28d451886cf019615fc0df85350bc233f42688a1d198233949f88b76a94f1b2491753f187ca1aac9e05387839213442f04a1d819606fc0738a19869a05e49a58a0f82024142491d303069e168c36f8573271a050c1a18845108622dc42b85a3245e1c5c38c8923295a52a2491d3030ae6168c9c6819f069e1e54389838712464fc2505d22f26060d3c2d187950e2e1c6436f85650a6a282c9c681430686211442188b710ae52aca53892392464e1c1c649238e26248c27785a3245e4cec50786c92201283e91784b526060b0438b87130db60c6c98484d10d261c0c38786c9198233948318d2094170b043ca8a190ad615a46668c17141e282c67e83790da606fc96e84d1019528661608795183a343450c8cef143a0de436985710196335426894af837e4b72a56d185294952ae9179303294e0dc4a54c6c9192d529e91794a58d9230b2a51c059045e00ac06554a191ae22d4303548b8e521e22a37c4e7284f1ccc38150638d4e418a84dc79d21354f2e37482f8a7871b7436f9496a5bb15fc2f051858e5a0dc4a45510189de156c2058532a0c70f9c33a86069cbb0664a014d6d8bda4b449e5869a944b112c2474a158c42187c02993c2940f17b4129869c940b1d743ad8447091927de08f934a93eb159c2c5854693e30d3435b8095052527761ab838c9383020403f92dc92e727744e0890b0a0225cc4f849558e1625524d6cfb708523ee24b9c349135a259451a821513ea25cc34189d693eb01ec03f86b505260a544cb82c303d246148be49f1810201fc4f892d10d0127c64ee80bb005608b428089ad12ca28d410a8fc093bb140433389dd13e2275c4b28a350ce228ea4f8c9dd12ca28d43388725147527764f8872313b927c6333850113ae277651d89650cf6279a4ecc72313af1e6c3a4497582260be2487d10100d5242e4e0890b0a72243a4b9c0bd0176020403f86f70e461c8472e490f921e28ea4b8c2651bdd242e4878a3b0a0202f4057807b005a0064a508537284e51bc26a84031216281c4ee8a1513ee15a427083e509f6380444688970a8e116c804490b8a021e6ca508537005a0064a378403017a02bc26a942706961c343a7897512e228944b9890b13ae27d24b8c97113b2418c4ebc4e1294525d64ba89d7140a27c483184c30ace17044568d6d117d4e5e0f7860ea0c71a948319396a94715b4384807b00fa411c47681ab112605cc08984fca9430d2c280879b0e4a1d242c3808100fe4b44a5087890d921a0aa50c79b0a0202ec05c80af070a0b741da549f810201f42bc855ea8df1614a37549d805608b2a37c0bd015e020403d802d003251b420384db091151b605e80af010201ec3599470a84f15e4a375047a80e170a512c4c307ca40224bfc1f505f1243e487897e8ddb1bb44d3c89309f5264603d8029003201f4091817a92ff2454512490f92fe243c4d394910b761c143a7807b00fa0d2c2c1817b022626442b394270b0602f4057808100f61a943559471121526463828991134a411a4d3c90f134e15942b6856728de28124d3d46d03561c143a7808100f6269c45885c5097a412446b88bf0d4a1aac48594998b0a1232a36c34b262d4e5e355890a921f16ec1a5890e9cbb1b5c3514e598d721dd24fdc08100fe4b424d3c7050e9e237c4769049134d26e62b98922934b235c419909e9343266c17b499fa2fa266e41d88e12189260e03d807f05260a3435a947c92ef22e441b491b85ce0bda48ac34b00f601f448d490f8e9e1c144d38983134a2454a4e909f121e20ec4cf87572922159c4d04957915246021bfc70506be0dfa4aad08b22f914062808338925b235c493c83322f9248e040807d0b3e157a48dc57f038e05e2487c56d0e0a23b44668893272d242e040807f0d5227ea280d46d017600ac3cd822d06964c5c0e3899b132e0d2c98b839b038e0eac3cd870d00f601f4280858329221db40bd81130d4a0b9c38582f7107628743a687570ad6159c35789f68a0301ec014801900fe00ac03e812302f61d9c2b285850af20a4c0ff850112ae28144968977022e07b47128e5506023962280c2e70a02246c4dc811705ee524ca4d450185ce140484f82f51246045c48581ed121d248e4aa81ed12e914063a6870b10761404491811713e2249c4ba492390761d34491890f124f1aac3ab45019072224c040807b2932242c4938923121e13840f685011cba11746c454999072224ca4d895500ca275a4cdc07b0052006403e899b122a260c4d2870b05d2527417b88391076224ca4c8123133e05ec2b6857909fa13844d054998e9e1c342c194910eda26843529498a93b01ec03e8113022e05ec2c1899ea923020403e8575292139267218e23060208ec72483991c89526e27084fca933159c3ab549789fa525617b94939076225298bc07b0052006403e931702e552462748560a91f006401581fea91b00e4033548b8f2e1e32a44c2e10519521e31d8702a90b0d2403d801900fe00ac84e9483a6a60a52a40c8d11172181aa3fc0bb015e0b829b0c49d26c151f600c802b040927ee96889faa8f71d3c45f54798cee) (q (ReplayFast.packedGroup 6 0xd5486f49d5878a10f24d2c1892219261e05f802320a1258646b894d90660bd248fc1f122f9244e4d2873c920b07d4354860e906b021c967811c8fab244c3ea894d0e8e20d406080b100b601642168fb912c20b84a704835923e25343a387d5017e02c402c80570396276c0898905064a0d3c4d889c51f62261c41a909e920b02fc3ea80b1039625343a3891300b6016402b89051f6226747ae8f4b1d663d8424b830101b604a47ac908d1eca0aac8f0494d8faa244c49a8537017e02c40e590a90046005c09180bf0162072c7d889d5130e4e5c4a654ef8ada170aa6dc013000a4d7a9cbc11729dd42a602d8057086e10b4781813f1ee5398e39090a893571aa49cb491d88663bca3eac9350f36244c38680c3017e016c02c80570046005c48e87470e821f54a6d832b0e0214dc09185330b7226ac4ed94fd0af21db47319047086604f4771504780b610b42198e8893b7015c71549ab8046005c091805713b627544d887090ada1d3c715870d035653f482385790d4a1db23eac53712262474a8189ab0e8e009c00b84072a0e278a093c129024e1f52a83c05b2a0b10b42199004935726ac4b05503923a1d1c02c80570046005c765813d0246399aa74c7bb10ca104a9b1d363010d398e01380170c2e101a48ec91d13bf1c9c19889d6923b1e6c48989df1c9210b402d805900ae10dc0328fd1123a3c0a724c7250e91277e4ef899c93c31ad43b649df93c2016402b8023002e1c9429b89d5130e048c08b89df1c4d278602c80570046005c392853713ae27544a689870246045c4ef8e6f048a04fc73283ab1c91277e4c3894d002e009410a89e129ce277c10281f1047e398a9a4c1170a054af68ec87bb043222ca903c2e7257926ae33e89aa9c8f0f049a44a3180b601647bd82411f5d26ae4d58215146127464bb82f49353475c1684933827a24d2489c057122624d44d4853713a253f449994d91c57391c09f81411c55391e723813d1d6524ce4898935018626a428d853713a202c4a7e84db12652526903822292671d1c4998948a9b3008c00b81229293016c4a48f751ee25364a8149d1818602fc2dc85370a361c34a8294e90e8e1d14a6e893313a23a1e2bb927a93a3016c02c8027002e100c4a48f751ee23dac7a78e870c5e27544f094e713a1252602d8057027e25247d85505817e14dc28d80b10046005c0e594dd126654140918e7eaa0b015c4a1c13d1dcd24ce3a383311266250c4a649a98a6e26a2a7ec0bf016253ee1a581ca935326a4a6e901ea9d3030c05884db29d126a649a872500b6015c29986fd00b21d1c33089a929fa53eaa81c42f129953f60118017024653f4742c13d027e39424d4d4fb017e02c4011801703960e6c198812300b653f409e8e851d463a54180862f135153f602d80571e163c04217823f129953ee02c80570046005c769813d024639b2811d0230ed94f6e1c394f891fb0e2c42d88fca047005c01286b30d6e081a7fdc34d27b53ec64ed891f036227127bec13f028238c2743cf6b086a3dd2489d0230e8e244c4a694dd0a6e250a4a4ceff085e3c224a1c9411212016c011801712a6048c08b8e93085e3a8248ec331128624243a38023002e04fc09e83010a6e048c729839b1d0d244e8118747123a0cc439080c30162244c26d8933802e00947be820529ce016402b8065133a278410a8fd31da2091409f8fb107565362489c72100b2005c012891f122653747be820529fe539c7e98215126524763c9870d018602c44a494fb123a53f426d891f018202c402d8059004e005c7be94ff1fa640dc11d84291ff640cc16c827f05061db4a80c5830b0a100aa7fc05b00b210bc11f8fcca9fb06c403289da923b2714032891ca9f702fc05881cb0186136ca6c4949817e02c40e5805b121225644a68949036253747b8842f1ee953e606080b105c13d2611f82451e9153de488917d122d53d62bc876ca9df0164729823f1c8553b673b823f1cc9524ea49909ea9b301647a7823f1ee93df602c94d9048608fc7be54d980b23f4c11c8fa8a047030c058805900ae136c81194d929d9534e02c8fad04823de2a5ac23b04723e1a811c0c30162016402b84db203e3b9c7de94ed204640041808913128601944ce502380b23ef402d901300ae3b9c05f80230f0e408c1558633094a52d479a8075031253bc1cf8feb01b208eca6994f3841253c6009841aa9df015c773818900ea53a47af80d7221953b602c8fbd018202fc05881cb05c253a47f594eb84762422a74c0571dce04fc7af54e780b60164a72c5eb0cc1538e02d82391f29538602d823b1fd1537e00b80250409537606180b109b5536e02c805729b30dc419254838eca520a90fc7c110d610b490f54d78d2e1a6432d5355830a4d52a6ad103025d534e14e9374a9a30a7410447a38f460872a67c10d020605da925c0d5031a1514961924b297553362bc817ca997073ca64c2ab043947de26391f71109531e4308876a98b423c21154c38972108aa60c5f30d453d5e32594569ea33d5c11d8f50a97f11d4a5ec3cd08a552ee07a814aa9731cb43c554b78542034c8a445558aaa4142a5ac5ad20a152ce871822ca96315140a651f183260ab48f851e78312479aa56c19123010f6e27883db0e0552ae05880af079a014401a54a98aae175aa52c2a304454fc60c78130a383) (ReplayFast.packedGroup 6 0x16fc2618e4d0396421ca7e83af0a1627f49db47d380b610dc74b95290e8e015c71781910932036c02c8e690fa654948a491630d12186c72d8239039e449c10d8e4d05fa0c0419b839b1d051f4e02d84371d2e015c7178e3b1c9a04fc730805b00ae38bc09f95290322036c02c8e690b0e11542bb87d31b2e11d4748855b289613a43dd927723b2396a3e9c05b00ae38bc09f95290322126406d8073247a200c3e981bb27b639c271dc53f00b654a402b8e2f0322126406d80ad00b601cc03a8d9702b238eaa94c05900b639a414e82a91ce23a0c1cc94f8aa4b030c02d807300f2365ca5f8e908f6b1ed439e55239252109ca6e8e850ba6016c8238ea30bb21db42ed8027002e3934a9184032a2b14eca8a552380b6015c717813f01ae06442dd845508fa365c01c92d6925324a4a9294d89253548c01380172a4a100c2348427018602c473e84db0bb6276c99d8987125238e62a28e38aa4b5494a9155278bb65372a92c0c3016214d426d5523aa463a1473f5523885a016c7428e7aaa431c0437d8532aa3f1cdc86e82f6aa3b036411d829d2a3722cc88587bb0006019aa8cc3ab261d545e0e98208a2870a8c8a14ea3818602c4751550984724c427bdd4f701b2016c02c8f7b1bd200f413288e32352019aa7bc2c3047628c2909c18f2425526e47a9182a54f15f420151ed853a073c13291df011210443e5910da2c608721d2c3a5261d411e01380170e221c3c2034ea388f6135a74fc6ad0d113a5601180171d293a6e06080b105b93a563888122927715a4a4d4427927639b4213499b9336427a746cf69085a3daa742c50f29b139b629a94d89ca308e47cb4e3f91ae20cc48d4e33860240aa49dc93b084f109c71f493b9c66016c7288e93086e10cc02d80571c5e3a542e68e4d027e3a5c73d8747127214d449285a30b3624ec49491830ad2235c44785029cc3016c21b8e97208e01647348027002e101430d910d1cb5394602d8e331d2a38f62e494dc9c67030c058842d085e38cc75092a71d4538ce2138e3329ba38f2727c23b12b138f6214842d1c7a3a2a71fc92f00ca256271ece3d27d2397a71ec0591cd608e44ac4e33885210b402c8057004e005c29a8e3d1d3e39b47198e8d0bb64f9493b8e511d0a11a473080d723b223fc99d8e9b007a073c3de8987078a38fc07c87a49c7b14d402c80570b3617247188e6b1d1649dc2e68e5f130e393c71e80d71efa03e493891d8884f16ec213494190d6451c84a9149001204b231ad5150ed918c62f58620824f1a2434385eb0c4903f606080b10d121ad416e40fb853a444c8c094d10f4a43f431a863101f603f410d87ad024e235439b89388cc7155c828442789821f5402c80572a12109c8f6866329ee10a4a8b94dd1f92250477b55178faa47b4a8b4e1380b23dac7e4950f0756384aa8bc0c3018202c402c84db1ed63f2483c950f1c27059c11c8ff3070e545c70954f781860304058805b00b253dc26d8fcd1ee208e483c950f02ce3fd41c38e172a2f0a7489d551586960cf2a7bc0c30162016c02c805709b63f3477f8941847204fc4844663884e1f54a84853d0a1a1c4433184c1018602c402d805900ae00944a0842929ee4d944648339067a186417e83490eda0eb41d784db1f9a3bfc7b888e91fe953de06180b100b6136c7d24941884e1f548f684c1018602c4a8b84270faa542429e850d0e2247b433184c1004a4d943099515067222b4a37883305ca0be4a7b80651281545e26d8fa2aa2b1f5406180b100b200949b288c9067a18641a4876d075a170426d8ff30ade42a47e4823b12a1544e15492128cc7109c26086632a2610d43ea80c30162016c8f684db205d544e06180b100b6136c81b46638982030c0588429085e198c26d90328cc7109c3ea91ec884f130406180b1084e198c217951189b63a824b3c83305f5198e26080c30162016c4b3465f8cc61bdc32f44278982030c058805b084e259e26d8e92884f130421494dd1d16109c4b387d50d11543e05f80b10395259e02c8e6b0cce1f541fc861b1cbe08e44b389510e7a15bc85544278852537474580591cd61f5493b8e5f0472109aa84c4c1018602c4a8484db1cfd5436a6e94deaa173b8c09f8f5aaa1313043ea80c30162016c29e850f09b6537aa70d4e1086a10a480b54e1a00a10bc80654dfa026534e2149008a4ef009c00b927692a752d4a69442792ce109c4a944c18faa016c21684c12a0a537c8f68e7aa9bf10b402d84c100ae24cc7724fdd9fba097c7f453e98c36537a49ac7e502551306219842d0982130c26287d500b6015c49a93e929c247b4779813f1ed153863ea80bf0162016c02c8057004e005ca7e81cb02ae05ac1d7839b13fa14f4388876d0d5e10147798fc71e7740a482b8f3a93fb1c3c3b686b313f94fa649a8433086e10b43ea80bf0162016c02b93e92a0653f40e583af2a1204f46a18f031de614f428294e0aa1310b449a805727d2540c05f80b103960ebca7e84370faa016c8238e951d2e34e4289853d29c35384a83c5830c2e1db29f4c141027e4fa2a81c05b00ae3adc09e8e4ca9c31c4405f80b1004e005ca7e81cb0b060ebc28893b78eda1abc2025397920222ca967c4e70b024eda8f0c7150ee5443611c8908a1bf112c34d4285850a0b62854c6b7012a1242846c7af08353ec61cd81ca9ecb)))) (q (q (ReplayFast.packedGroup 6 0x377e02c805b1bd21dac3b28769018202c4742895905b208e413f8dde925f03ec02e814100b6404c717892e92f301740b18979028200ec71e8e2f00b2016c7e680c1016200941a6834b04b23f8c72682d91fe939360a080d700765022722c7c9010938f60c180d7018202c496a892904b60d2c6a6c2d91c8628c24bcc05b00ae3b9477f8db11c5e1da4060805b00ae00941a6825912f23b5c12f82611a9903ee07d818300ae016c0c38e3d1e0103ee06180b101f6136a3d4d13701e623c410787a89c7746a48a84d4d8ed61d9402d8e431c823e2a142c0c101620a12518d4f700b628c411c8f8a81f701740a080d70076044c00b8e3b1002457c03380fb1a9a515406080b100b6005c0128ffb05ba07fc7224d4da2be050402d805900ae35347678e4b81e644226a6c14101ae47646a684e38ba6138a6a6c05b002e00949a98d4c81f70174089934b00ba050406b803b1002457c3ff87c9018602c407d922d010d3916a7b8a3123b23e2a721c017253d390606080b11d0a0b6207dc76b0eca1da402d80c100b2380c6f4915101f637ea71dc5bb00ba050406b81b69c6317643b64e2f8b7e1302716c07703a61e92714c0d1010d389e020811c9c4b009c00b857b254d384e023924a9c23005c012828903fd20d602080d1106934f630f8d3b8dfa144269cc53d0c6b160427fc4e70a21138e2ec876d018602c424084d6884f0bf409740fb9d0a4c3a02ec4270b0e016c02c80fb09c610d402e8fb91cd213fc7e8405d89c600fc21a80fb084e161c02d805d1a7634f42dd85d30bb6176470881870c6a35ac3b6805700b63b9406b8017004a0d3449481ff29c518d62ec85d300b618d46bc8e970eda5454a6c463581ae17642e985bb0182016c02b86351a7238bc3b68e13261e39c411d89289c2734e474283931ce227f474146358e8e3a5431a4e1180b639347ae84ff1ee534f6a6e8d3b89c610d421980fb084e161c02d90131d2613fc81b49fd860223a2494c13f22c2019a492c72f0a65017649284e30866017406180b100b6537c35784d6924b138c21a843301f6016c02b89251e0640dca938f73027e0304058805b121208ec11c8ff928ee3e9a492c7471d3d2036132808889c703ec02e842700b6015c8028e891aea3bcc0c8880d205e036c24c843720621d1c49284e31ed205a42ea85dd0eda27f402d80591f8e03f47f8823b053a24a495a821c93fb016c02c8fc7004a074c0e78fe11f4209ec464492980b601647e3829d22c6452403981671c21138e02d902f0932015c779813f09c5249602d902f0932036c02b8ef3124a3a342df813f125d249602d80591f8e015c77980bf0162072c1cd81571e75203606180b109b6016c02e80fb00b23f1c02b8ef30bb63da409f880d047e242248bc5eb0c3d203602e80fb00b6015c77985db1ed204fc25e9005206210e43a3887112720b7e46e873c81f703ec216842900ba249407d82df0852017402b85db101a38b409f8e4a901b39b407d47d3853a203207dc2df01f610b4214805d00ae1f4c48b8929027e537477b49299d2a02fc05894dd1c263dac7d1816902d6072c1d790228fa7016ca8642df885e10b4214842700ba030c058805b05be1f4ca6f84db0946138a492ce6d1d15245ea6e8e8a8fa7109c02e8429085a10bc16f84a3018602c427184db1d160174214842d085e030c058842709460b7c27184db2066161c27fc7d323fd138e0c885bb0a7214d449c89250e7a235c44784ff09c6138409689118b2622ac3f747d380b6015c39785330a0e536216fc0571dc63bec3a389390e7a235c4198911213e245a07dc42d0852017407d80c30162135c74540fb884e161c16f842d0852017402d805701f640243a38e6d0a7a141c299872f23fd03ee06180b101f50b7e217842d0852017406180b11d1e40cc07dce6d09a9017606180b1004e005c3e9805d0806143c07d842d085e3a8410bd3e509a903ee00b802700ba24a43a384030a0a109c2c3805b00ae14cc399833880bb008c00b90eb084e1f4c2518929208e0304058805913fa03ec2be8217032201742178ea11cde3a8c23485db1d3a394c03c813f2a3a39dc7428ffb05bd23de43a843e80bb24a43a384270fa627f407d8217032215f4251904700b2388c47b8e2508fa11d47358d3d1a7639d474c8079078a0172712c0591b36362c6c784690bb636646c38079027e547247bd047094611542be821703221d1c7118e2508d2176c067803900e6064425180590d121a1c30d862911ee389c032813f1c8647b47204e2780b2547472a8241121123de02c8e651c8a39cc72b813f11ee48c48ec4e259cbe39d2711c0fd1d21085e2be84550946411c06080571c623a8c23e85db0bb2360c711876d030e085c1d28e28842f015c0678039085e38d402c8e27002e009411d829d23da477c72d8e2481f727f421387d3094624a4823805900ae10bc71d874729ba38c47358d3d1a7606447308d9b090611d42428e99078a3a4473a807900bb0a7411d80d9085e54748a4805d228e03ec20d800f042e44ba730d04729ba1d1c22a8e5f1cea03f47308e91a9f23a161d693049cc3142c8434e5f819e00e402c8e6b002e009411d829d23da477c72f8e5b84b6186c1014e3b818602c4a8849fd885a1f4e4949047084e02fc058805b004e005ca918e851d2610dc74b87d30b76) (q (ReplayFast.packedGroup 6 0x1e8470b8f969243549c07bc0f700ba015c3dd87e5004a10b47af8ee7123b060c481c0f3025903de06180b109b61f0440180570b76172407b8eb31dd213060c381b681ef01743dd87e501e603dc7b0838f832204b207bcdfb00b901863dd87e5004a10b4214805d00ae402477180f300c2176c4758f5a80c30094214842d29ba4022012c0c30162016c07b8061004a54141c7402580b6018407b80c30162009480b8437071f476c809402580ba015c02d80611dca04f402c8fb901ee005c01295272026036c1c787bb23b24fd47ca438f80c2017402b805b1dca04f407980f72a4e404c06d838f0b9a40540c8849909820d3c0d587e502560bf4a19805b00b23ee411d829d272d0e3e030805d00ae016c772813d01e60e3c80a8191025a018402d805d007603dc02b8ee5027a549c80980db01e601647dc87e7212a1f7c3e0811d23b213e493b8f948983015c02d8ee500b23ee41928fff05520c044819130871f018402d80f700ae3b94a9390130cce01647dc85870faa1304513891d071e0d3c180832513450e3e02d8fe903563ffc1cf89c7071e462c39e491d80b6018407b95272026161c26080591c9e3ee225fc92f0805018648e805d01ee0f8401d805b00ae549c4a8874727d228c425f813d00c23b6c76189211dda351c6d8895902b203d47544d4780ae016c02c813d1d9e00ec6a1c1cf053a44ec47f83870f96458c10d82fd066d256602b805b00b23b3c14e90472a4e3bfc058801702b2256475487f90fee01d40c5882f247a12541688efd04b611d404b495980ae016c02c8ecf053a030c060802502b23aa403a818b25ca052c76b853f297e096477e825b04fa125487a8387050d248602b805b00b23b3c9f48ec3039e0a743a39047004e005c1cd8d4305fa086c40787c911fe36c41438617090a101247fc265010912fe02e80f707c2016c48e952712a24fa451887470076015c4ac80db00ce1eec3f284bf29d63b6c079933d285a3fbca878d430b9a0bf47fb8191025512fe02d952712a24fa43a383e10076016402b8ecf1f5e03cc02b805b00b23b3c06d88ff1462019c3dd87e51a8e3f1414f818f116612fc24a89211ef611d47e54d4780ae016c02c8ecf0736350ca8782fd0b9a04ac0c88fce9a870e6c19b495981ee016ca9383e100b23f34a758ff492a30f8402d805912a204f407988ff12b20e6ca8785cd1a8610dc7e68ff5206a45440c891d49a8704f402d80591fa240dc7fc903b053a036c8a88191261925664a8805b00b225647e890371ff240b414e80db0476484a4acc05b00b210dca7f8fcd1fea40ac14e80d92425254602d80571dfe10dc78149398b0613fa48ec0f700ba549c499805b00ae247477f4907920e10cc21a9036920f40bc21b90308bab09fc72143e1875653e2143d50f0baa1774142c16d0ed903ee21a8d7481ef017402d805901ee3d747a680fb1eaa0f8474d8287050a0a047a382390162016c6a380c31d2225442bf84d512b2130c7b842859d360a1c02d8d471d2211fc241828487c3016c02b8eb701e601647a681132a0600ec01380171bae01cc06789070f960214043825b08aa390c7a391d9039e1ef43d287df07c204747b484f90805241e02d8dd7019e015c75b80f300b23d3408995030076457c3f0913700ce476408e933d047e3d1c27c8f671ee649dc99082859ed210cc7b840fb80ba03dc02d80571d6e03cc089950300b23d348a887bb0f7a201c3ef87c901b200ec08e84f901f63dc41428f6907ca0f8c0438e2d1bae3d4c8d98f470f4201e4483846f1edd0a1602d8027002e100c22a847d010e375a07dc05900b63d3411d80c1004e005c01284bd086610dc7468f7324ee101c7a385fd039e07e412d825d04b23d4a07bc05d0076016c02c805701ae050407d82851a86029c0548183030a3b947678eff1db610cc21b8e2f22a208ec7798f030f761ef43e28747223a1f7c4458d5909f2047400780f7043651cc49c4d59804e005c20184550995350e02e814100b6016402b8d431f9a3bfc7fa80f31bd1350e02e814101ae00ec02d805900ae10cc21b8e2f036e20048af87e100ce28c46ac91511d9e3f1c6a18fd09ab3016c02b8ff11ff23b6c6a1d27701e624be27c811c850b0a1406b805d0076016c08980c10162016402b8e111c5e350c6b58fb91dca24bca828183125215fc9a594e324aa4dec8c84d439c2238bc21b843300ba050406b8d43030635641cc81b7100244dc94588f09c5f16ec7174d5980ba384421984371ab2350c07993db1c65356602d8059004e005c6ac8fc71c7a3f426a1c05b00ae009c00b8d431de63c0c71ec7472a02388a719c14101ae00ec02d8183233606d48d68301100208e4814902d0fc23e7c70bc11d09f249da708c0fb00ba016c02c805720263f3477f80f329f20e1c1cc8e33233537ee07992709bd349c48a84ddf8a16100a6a6c577091925e68a8829d21e10a1602e8141050a03ec3b5875f0bc216ec06b803b00b6015c4bc8d4d00ce1f0440181b7030606047544d4d86960d3406080b11a9925e62cd8986850b03ec497897900ba044c0b989790ed61d943af876900ba38446ef8e2f12b228c474282849bbf050406b803b018202fc02d805900ae3f3477f8f3f1f4a060c11c91ad24760e1c17e830106f640aa4bcc05b00b2058c4bc8e171bd238bc6ef8e4f1bf5) (ReplayFast.packedGroup 6 0xadc82f426b8d5a28ac4ca80730d4a01dc358897d03ea09ac41291591c5e26fa718c6330f4538be03a8077270138b625d82bb019538960e392dc9c4719f428c865a9c2f075c1164e1186e252e26fdc2b1046537a6017801b0409377e9108001001a4d1a6ebc72b25d536e60eb82309b6f22cc6dac00d0825087ea6d821e9b631bfc3304daf8bda1ab43104daba84a1a726d3c13f2a25369606c87a29aeb1c041954d6ba20601a26b4c39b2845356612e92568f47536c3d14d478976069c3c385b89a87074ca524d418b5a4e32576c7950f1928c65478a7d07d62a0a513c42d120d276e399852d0655261e1f583e915d91556087855492f3073c154821a926709bc30d892f83b2080a490c4e90ab923fe3819265100f17dc01a47d38e2a439c3b947cf8786115c21e47a18c86530a13bc61b00a6080c344827704f61d0c3d4876d08f2134a3c0c10f0ab241422ecc4b30aae16e22e9c10721f511fe35785f908921a6a233c0ff061e04e21f0c72f0cb50a1e0d18382841b1bdc37886fd21c603f6158822e81ef1a9c30340618ade119a02ec6a720b9009631994c8802f24cc0308025041a0a1c02e8057018602c40138017085210b421783e101ee13544ed8eb91e12100c202892f2a0d03de06180b109b610a4216858501ee0f8402b89db1d721214497876c81ef030c05884db08520f84217842d00ae01644ed8ed11d723c246da93e92a1e1d1c7118ec5070e486476e405d850e083402b893300c2009402e8059007610a4216842f02820f842e9845501ee03f4a6e8ed11e1236d43a38e231c5238ec76e40fd88aa015c02c8577130e11fc23c846b1d9a3bec6d78ea71dea03f4039849d0fa63b6223fc58108aa016402b89db1da23c246da8eab08e249dc0398e2901ea3c144908ec481ef174c2ec80f708fe276a2ecc0c30162136c22a842907c2050406b842d00ae030c05f805913b63b4424284751d221db47828edd00f212741e2829d22a21eec42e88b3087a06140c3853f1dde3c1c3c085b88ba710a41f0814101ae10bc216803b00ae030c0588059004e005c26a89db1da23c2420184050e8e142c2fe861b1c463b1476e8239039e47643de87c9100e23fc0fc929d1b69138e2c2817c850f01841068933004a0a1c02e440f8f8e217421f4287a9fa1dac3b2876900ae044c02c803b085a10bca6e89db1e123b449f48ec504723ae47be80d723b21eec3de87c9050e3a4476e4287a23a015c02c8ed1039e0a7410e840f11fe36d40b18eab00ea03d43d0420d92660184012805d050e10a427187690419138e1f0803b0ba617242ec85db0b76015c06180b10eda138c7518eb51df236bc06b8141030e48b496b43e180ae411c6a0420d885e10a401d85c90bb6030405f805900ae0f84053809b041a05040c281871e163be47788ed301fa4fa41c9837b1dbe3b1c17e823b2621083604d805700b23ad47578ebd041a1d1c07e93e91b4a3ac4756823b1a850f862178429007617242ed805700b20f8475a8eaf1d7a3aec10680fd094636947588073019e0a7488987c927d223fc75643e1885e10a42e4805900ae035c0a083e10f9e25e477c8ecd1df636bc25180fd02c63b64753829d22a201d4878497980ae016410684691b72369c6db8db301fa128c03c89791b551f3e02b8027002e51549f28dae87c3050406b87650076174c2dd805700b24b5c0db92d508aa200412d915f00ce390472183e10476090475f43e18852015c013801727ca3b62143c0251266276c712805700c20174089803b085a10bc7848747050e3ae47be8933004a10bc02b842d1e12276c823806107c2388c76e43e19266015c012842d00b253ac76842878e8e015c02c8ed11c4a411c013801727d217747628239039e0f8476e80d9053a0a1c30b84050cfe115424286291b6a08743e7880c850f036402b80591da208e43b683a7050e350c6da49db80ae10a42168ef6938f1604288448389061cf24d1c4df09f524ce499805c92b315a427084fa8907235c2b484e10905254e06b910a92a31dcc82790c49287010496b492f875e543a490c7c7078a1e82484c7b30e7923c6a0385c48f53174c71842178306085a25fc2fd27cd03f606180c101621d1c98780fd09b61a2416e85d30e1e426a241c88f09f5085e06e910a841f1be4380832e80c30174089806113b6009402b842d2a4e250a106c0c301624962030c06100c6242207bc027002e120c6ef4061804a10bc216805b00b2018407b94df1f7a40848ec93e91f2d03de02e8061004a10a406180c10162016407b8d691f6e47648a88f931fce0b74987828309b6174c84d40f780ba00ec030806701ee08349f48952841b3a8c82380c3018202c498784d709b60b7423c909a81ef009421780c30162009c00b80f7203a11a410b40f7804a10bc030805d00b23f048a88fed23b23e6c02b8eeb01e600ec0338079093a0f1407b87e72a4e3d8c47881830f5208448a440f780ae3bac02c8fc1018202c43d28e2d041e08347ef913104de060c0c782d91ec60e7c8014061804a10bc21680c30162016c3dd885d00c2538481080f70bb6135422a8469203a12741e2843e80c31ef40308921125e0174012842d00ae3b9c07987df0f9200ec0138017097e115423a80871c0d24be02e8025085a015c77380f300b23ef43de87df0f7600ec80d8079078a))) (q (ReplayFast.packedGroup 6 0x1ca43c554b781d6072ca58c0c709b15296278904693c7005c4f14ebf8e0a3afaa4ac4f10e0543461f284c321a22562a41c4c3196151de6759471809a05eaa37c117292a24eaa26c3331cc5510e2b38ceea85b50b467a54338ade15b45d2542d8ae2336aa12c56f1999508e25e85870b81507608b893aa72b0afc116538585ce431a9bfc5eb0c4533462c3878c998f334466350aba1564312675c17702f6038c04b4cc9803a00cc2014cc7999215bc2b38cc6999333242b58cea995b327c2b78caca08b4e1441d82f50dca1b7c9bf4cdf8e164e5265dccdf07ca32ea44ac4fb112a224c41d88df2089305638c871718293b7e2c286b301223b7aa0dcb110cf632e2a07c959178950261738719060934262b685691a11501e165838aa80b01ec04080af017a51c2281c56d0a053d862b48f6099e3159c67853f581d643829f4c705117d4f7625984b522a13b3e7678702a7b706640bb53cf958a19ec5d053c38ce22f6275dc7051d754f062739046a76f02bc05c81cb262d4ec603e807b02f54e8603c9404a73b072c0bc50c78e16431a9cbc17702f6038c0e5538591c24e129cac73d11b23e8437288cca723123c07384daa7070f7401a537d8eb61e2a87fc11d21fe06da9bdc4c316a54d9e0e183b8a03b137c375901c91fb23f43ba535b83da0bd280ed01d0a214cd684481fea623050c2a6530d83da44ea982c71921d545463c991509dcb3b9436c86e513414c068c192eba0ba235c374894c93a31b7c4e852e58d4e23b296bc97727a5334e2b7856719a533760fa81f1155d335e66b856b0ace337266bcd090ade335a96ac7310bee1c0a961c1f503e22ad295ac58101220fec2484ee58e0a3b92955c70526fd4a9e26185c0a53f08ec7de529d99b215ac6824aad83ea2ab239cc7050e714a2e089891a9dcb43ac46686df1dc9259e86281e912cd4a160f68b0e91ff1cbc47f527785ce3e82938c357209240bc46a85bd209a1dda92ccd170ade338a925c57509d248fe029804f0a2148c638588be8f671ecc39b515b8586456a4d3c6a9117d22ee4d388ba954b07d40f88aa4a1c3161487052218ad215c46694ba78ad215c45d35061915221b227ec11709f918063009060a43f0fa427d521980a6101a909c3eb27792f062b4856d178133462b485710ada33428fbc1171d8947b60f68b04a3ab525428151d383e22ada8bcc5e50e2e45e28d5c2e70e3e1eb28c9c6270c420ff49ce51918e961c5487551878e620caa8bac5e303d218824d1c70307be268a8b2c709278145860fa896192c241228adc1ab072145463908788a1e31c5c878514d83ea44ee17382f4a22f03b416c510985860a3a762d3c31d893b669de8ed8a1e319a439b50eb8e164dfa4b0c2e712c143a603980751ba2371c7be807500e628cca3386331b79439e2f590dd8e5e1c0a864c3890ee2273a860c4a909b542ee84f82f705ce2fa285cc967218942a686e873ca10f19d45d048f18e9623c282fc0c70705411e3958702a07716041fd9394a06b0d2477e50318f263b324f4c01713d140be1ab8eeea05b067c1c0502b908640a60a19380a04700c400f81229fc73f8c39e501d82260bda802c2e705f1400e08b82f69fff1c343cc876c9ff3045c39d4ff78e3a0d5c3ba4fef8226050c0bd4fe38b0a235c46f888f11624e427f0c7970f113f7e39786649fa343249624fcf86aa460c85b92c49f9742f49bc4fc5a13e43748c14faf8e5219927d3c1e703b218827d2c71526fa3daa762d0c511ae20cc4478ec49f471bac27e4fa192c21cf27cfc8d70e793df633e85eb1ef5245e33e89169ef71c8c32d4f6f827214ca4b3c96711ad3dae27089f49e0f13844fa87151e0d3d9e27987029ec313849bc90bb09f53d5608385329ea74ef446b4f5189e604427a6c58b29353d2602982049e8f4f841c84f3f81c24aaa79dd0b511353c2e00f82049e0f42e439b4f058dde1db2780c2d7052d3bf638693ce9df703140e54ef9a70243248be48f591ea431277ac053092138fe71f90489de3225441d891a9ddf4e248244eed87fa3ba60fe86249dcb42d417b4ee3832a032a76fc3fd09213b761aa88d29db71d2c45f8ed991ae460a76bc7250e053b4e15782e09da3235c39b4ecf8e5e1a1a766c7210f193b1e0ec82049d8b13f437582f69d871d3c9c14ebf8e961c549bf4ebba30e1cf275cc7150e322e1a494c0d712513ade06d91f6943315fc50c4eb58a3e506a759c71d27b93ac6029923e9d5f1abc9d84ead81a6464a755c18b222d20760c5881c9d531d3c8ba494381a2250a753c76129053a8e06d921e9d433d247a84e9f80e652da74ec0e105a53a6e06d941c9d2f06449ad4e95854a4d9a749c49b23a53a3e06d91aa944f12f45134e8b81d24cd2713c0f51c4d2036021880c9adb1da46b64e89831a52c2512c57714493a0e388946e9cef1294a264e7581aa4b0a739c0ed287139c615994429cdb0104042454b8ace152a735c0d52601092e152824a9cd3037c8ad4e6181ba453272fc49d227d396e0c990e89caf0a9c8b248f3807223ca499c05312651f3e24a87ce8bb306842ec4e29808238a272ac5852151393e15a9078940f1ac45034e4d857e503a721c3570eed3906073928491c7033c4714e3d8c6628ca708c7971c2138ee35693a08aab06842aa420d8c7e0832719c2b9214925f63c990c0904b) (q (ReplayFast.packedGroup 6 0x7b4123558183da45f2abfc32b02161c0aabec0b501660e02abdc5130a364222abcc7331ecd55d62f686a123621882ab4c2ef2ad149be026926eaae70c3c38155718a4655b628b8702aad713bc4f453a784824e9a00bc0170d3955a6178803495b30d5c1af8ad8aacf0afc11754db8e2a536a4a8c71512a155960d895638ade558a687cd0f272d558e26185c4aac3054c2b04fed9fda08ec7e0555d8e6613cc1788702aab7161c3e954e785d23e82a22c095293150b63998701064d3b0e3858ec2a84b0d541a053a7a96a3eb2868c2f324c930e6028812297ef30e41af8bf6a19715e40a88560a0a704dc9da4f6b8e4e3daa082c103020a1c0a7e8c0b7018e072a7b5c2f1064d3cee0cc83809e0f091411f8fac9a1f066c0bb49eb8b0a4cfa4f4c5790ab5271627883dc933b45f41aa8fd08e37072c0b94061925a460a013d0cb1fed005e35885ed004e18840fd861f00a61a841e68017096a02041a6870f00c215e4ab3876d0f3e267438d49b1a85a15b4a12499d8af217b438787230d9a539c38180350206533c086817b0aba066c9b8471b802e1c3c358834d0bda1a84013861f0c42014c0fd80610af21db43cf83cd2ace12d404086d70182031401a81530e4a1c0c081939680c30f3425a8081069a114ca5f858513e20ad417080b101d200d47fd810102f1009e35890530cce005c2f686b10d4212d421d86b9069a1c3c0f4861b00c2245c36686410c861e7c3b685650af2160c2c2845307b21c0c17289c5004e161c7d082f51062558444b8d0f0dba151a013c70f0d620d343cf876d0b0a17b4350857908a600c40fd83d90e060bcc013831b2769009e38786b1069a1e7c3b685850bda1a842bc8453006207ec1ec870305e6009c04085830af21c6c1a686b10526022c0b2816f019621fe09b81a88e370a0417080b301d24144389d41302e501862f686b10d4212d436b80170bda1ac435084b50d720d3438780b5056a0b0403085792ab901861a686b1052627c426c85ed0d4210ec229803107b21c4c2f686b10d4227c41a682930106186c0f4866708761c3c38d87270e060b944f4899d0aca160c78389eb00c233546668c4b1ed63cec8be406193620bd441b883110fe413444b90d1098601841f28c5319fa0d54a2250d199623dac65a49b198ea320c4d88c8893d71d1c4f54f079a3a33146808ce907ca130c637c74720112fc60e9881c93d732e46468cdb19ea31841f283551ff927a64ce85650b0627165ee8bc5179a2e845dd8baf1363162c868499d8e861db238dc1e9133a26c46958d1b1a1e31bc693858b22fa1c6cab049b19f420b94a13499daada2f6a389c1fb0cce1c3c17987030e261c940f4879f0512160cab1899d1862559489d499d8e6e235c419917d22762f9c5f28bf11e0e2f8a00bc5ed0d621a8425a808120a607ec0fe9569133a005c30f83cd08a626c439886cd29ce55c24d8c61f079a12d422995670afe4e9a00bc6b10bda1a8425a90532ad226740fe81fb0d72199caad86d70c861ac41a6857f1ffe020400b89e913621144ab849b193d21cc4040957308a5005e040957508a255c400b89eb138a55ac4d855718afe0d340df80352ae2054cabbc08b02f155d6398808108a6009cab9c3d90b4a28660df80cb01162862ab8c57f019605442d080352adf13dc2ae45a58b4a04dc299555b8d620d342bf8fff2ab555b65c98bdd173255ae1aa88c6aad302544f8844b056a0b8405981c51431414e1a68295051e022c3f4499d8d620d342bf8fff0bda1a8425a808103f607f44ce861f079a114cab39052a40f0d449035567896a020437c84f7006a0304a7386d6a0a755a4366872f0afe1c3c38194e705e606fca67499d896a02042f6956708a255ac37c84f7006a016402d80c1002e1b5c4f489eb133a26c41af9052aad711442bf84b5010217b438795690d9a190438182f3299e008c0df55698afe12d49d3c0810dae030401a8153274d559e25a85ed0e1e114c01883d905e61c0c3208686aacb20c441d904d11c21cdc6188d2b1fee326aab1cbdb17262f741bf8b82aac320c441d904d11c21dcc39b8d2aaabf2ebc2618ba0aabb1db43a1879eaab71b3434355598d6215fc84d5557856a1e2a77bc72f0cb93bce77b842d1de5555638a87191865554e3348bd8a60307d49805551816a02cc1c1554f8cea19dc579554d8e2a3442aa5ccef0ad63332aa4c3570715551e1998748aa8b15a45b4554390ea220aaa0c3e70cf226aaa9fc4d1099e032a4e8c9d10c1154f63978703100f17d440348f58e2a23d2a9dc56d160154e627885f521b954de07084c8aa6b1bfc1f0553390ba1f1a16fc8b905bd54c62da8788959f19dc567552f81c20a848a7552da6ce032aa95c3eb07d2329aa94c3eb07d2328aa93caf90ad62c2aa92c09109c5400e1739002a3a707d48e955238ada2eea556c1f115594f460a18176915f22dc45750cda7a243328e9d1d31659231636e88c49f47045c46690c711223e8a865d0cb2275510e2b69442aa2b15b42b38cec948707bc5215511977654361f48958aa0f0aec4be5503a1aa54069f082f68c6f085431b54ff8f2625f425d8ecca9fb007401781228523016c14854f782ee05e4a75c0490245538e15f94b2a9c30b9ca3754df822e4752a6ec61f00a607faa6dd0c5209e1dd2711c5eb1c45536615d8dd6a993) (ReplayFast.packedGroup 6 0x4ef69de8ed0ad6b1c0c33290e32d695ade364865aa563007495856b5857a0c6411656b3806608b2b58c1f113a15abe35a90e4ad5b1b2470856ab8d6a1882245c48b22a1575eaeb8034abd312ecaf456a98e5616dc3c647b786be1c64338960b0f6e460a76cc3e50ae21a9c33a8ed8ad4f12ec259934ead4b1ca4364865cad4713bc1ec560b842a582a7d9c70f050a121435a945e9eff3dfc11d82391f1d3dfe7bf82411f6506e62df81b8ad43036414d923cad3f145ca59569d8ece1da40bc569b83ae4d92167d66904820b3a980c7150d524c02b4cc3e7135547862c591e0ad2f010406880850d5638a287fc0f3030643faa63c3c3087e531c1f753c780964f1ab4ac35f05da0d02b49c6b30c4d57ae2c18510993301fc15d95ea987b0aa41104bfb993230f41af8bfa9c631294718569187561fa2b47c0cf00d523160c280df0fb91ee682183510f711dce2c5904d112e23143b9568d8f2e579c3c6568987ce03da966d2cd0dad2b1eb45968916392ad658b8ac703ea2ad25eac1ed03de2f52b45d68b162a19a458d568b8ce219dc69056899a4619b469356878cf2348aa4ed49d01955a1611d8decacd300f4b345683848a01bab40c03d00d159fe11d95f8acfb08cc117831721c559ee01c8084acf342249b2567781f2052ab3ac6cd04ae1a72b39c34b02f159c6a2d8258acdf12cc2ab94bcacdb12cca5e42078c36081a8ebd45b215d0b3e8eb82ceacd718fc38156698482019ab33c03900d1599605980c709ad598600d9660acc70bb41a150f380ee01d46df4e9d854243cc74e481b9b1e362440d8d8cacc300c420250d1806600c4868552f89360994a975199830659848cc812aacc304ec6c8565f80ee0a6c12e90f4acbb0a6c169565b8086021ab2cc8630fa1595e35a861eacab17ac33e8620aca7077c15b822cac5f58bc119810b018a04e2b28d397032e05dab27d375082a593600680130411592e10694610c49418683086c0ac93129c24d85c0ac3b1ab4b0e564788964da2b22c5730b3e1572b21c2bf04654bae2ba8d4093a34bac36d89d0a5d74bac39b49a981b226a40355641892a1322103c053040d58fe25984529147164c0a587f3114558f63578efcac771ae4463563986de0ecab1bc4510ab558d60299592a79311bc9e44fed8b5a55aa783cf071fd958ce319862d202d369614e8da4850b05bc14256318d6e0b6a888c199222158be8718230927f01fc03d828d127d58b63259070ac570644481562980fe0adc0655627893a0f14209562581ea06040a5562384b2079c34d562187460e5c3b6561f832204c2b0ec5ed0d39583eb078856924315d4490561b86e20ce2668c34f19a1586606c806aac2f15b476256158ade22fa1c8c0e10721584e25281cf23d5584621d869aac1f210cb06c2e90685582e1768304ac131ae44a85607885240cab02c5832161580e17683510609580602d805900ae1cc4ae086ff065d57fe35a8d3b0c4957f632b95669d47125c7514e9d85423a7274ac18b1d29247609d891c93d702544f54e258f3a3892776c6b71dd94eae35993aa901b034c4064a258d5e2892736c0d11cd93b363c98ecc976715cc5d9556f8af255baadec6b52b794f7e3a58c5ca3970ab48e5531b86964f7a8f1c0e72635388e03a91e289171c8c711448989161d9c24451458c6645048a28220a3d718cc8f58024abf710cc01f8068abf3204c3e08067000a08729a3c13f1d4610b484a88eb0022000c9a355f780ea26927a3cf47213d269e38389a6abeb0b5c16a80caabe715ac46655e58f2a15ccaf255f18d4a2332766c7210f120b0476655ef8e521b543c555ed80a2100aaf5c0eb22e54e269c48736abd30ad4a1f55e786ea0dcc06555e58b3e1782a80d5012b15578e2c587769e03022c78055e18d3a2094332539d80fa01ec9ce55df80f6020424755dd88164c6424355db826a0caaaecc49f0a8a2752aebd5692af11c6e03e807b015e02e438d55d58e024ecaae9c6f90df60442ae8c5ef07ee187aae2c5792b89573e37f86f7065157363f987bcab97195438155c98696071c9a555c7834e0e02ae2c9e90ac24d0c0d080ca995b32b42b685711945570e25484d4ab831cc433055bfa73206640cf8178ab7b17c40fd86209df702d477d55bb832a4142adcc17d02f20404a0955b7833205caadac2391f6956ce03e9051017e00d2a4ac733292956c62b78abc9767166c9c64ba7974e2ecc2b58ba491ff139c47f55a585d25692ad7c25d07152e563a78b9498bb1d343a78c5cab5b0fdc27585109ecf1cbc7b355ab833255f40e555a98ebe05f27c1c355280d25c67eb89711f054e7605780b92739564e0409592ab4f15b45844b2f86ae0d5459755a586aa0d0aad1cadb0ae22b72ad0c56d0b89567e19e8326ab3b55a4a13556f82a655baa13c4ef284d4946928855eab370abc15a869ca96302cca5855758bda1884aba959980a6187a73ac0451ce9537637f81db29b9565e0ce8107027156560cf9050a6df00bc9b75593879a00d276dc7051db5564600488b287b30f6422940178bda005a2a1c843102a150c1a1558f857a08baac6c14f02ee065c08853af8e3a4ebaac5c35507193fd62288e3a9fe73fcc2148ff4ab1305442ae54758e2a51d49cd55878e6255a43814bdf86aa2f7aac2c03b00d152d60f68ef8a74f4e9ca5a8f78ab07))))) (q (q (q (ReplayFast.packedGroup 6 0x365c3228d9f019a00f4217824300d61eec3e18e9b105e363cb90c29b04ba0b4274dc0ed1b363a6c24b849b1b2e195c6d04e9b81da366c01e86292e423a6c6cb572181d2361c06680770cae368415391271166360c0c39720aeeb0744151823904395dc60768d9b092e1264b908d96a54303a46c380ed1b36033405a92a11b165dc4bb7822eaee7440c8e45771819a03b46cd80e91b0e4a846c580b52ee6365cbb8822eaee703a46c380ed1b3603349a35771819a03b46cd80e91b0e4a84ba68d8aaedf34c424b84991b2e14ac6ce52a180ee04fc0c182a304725424893951305fa126424d8d911b2636746d0839925415db609f976b8272360a939c29b04ba49cc1675345832206340c38d831b0a4d146c3576990ca5ce482c90411b2e18a43228419085e367a83ac49920e95d9e6c891231b115d96007821caec710b42e48d9aaec301dc1529148a4530a741518d8f24523632bafc2392ebb364418a8d8aa7e749949f9575b80b234c4b3480671b1200dc0eb803f006a49946ca57599b220c546c157579b1e090407082a128ce0b44baac25d1b195d4ea0f842d048200f4ba35751848600f49b0574f87323642ba6cd3103c60784598574ba32e5d261d58d90ae8f036c035574581c21332461d72f1b16075c07088c3228e22a425297410c52519ca2b8d8d057a51646c9818f1b0608c4ba1c3151b215d06216973f894a1062b9ece171b11208e1538822ae77594cb9cc3111b21545e03b9516ae6f0bf4b9acd8d2e674f9c6c257318a3a360ab97c0e1055608ecb96c42d1c615cae25284a72e53365cb93c5191b3928d6316823d053a5c94005821d146a205ab92c29d0412453c0e681d304b642bc6c656858c5a243cb4257239b065c862968d9c921f0004005890eae3f01e424a92228cc7041c331506184823622215c2a10c5610ac24b906108315c7645486c0ae37451c20c5713ae26361c0ba9719820e5c5e6c2818d2e2b14746ce57138302565c6c256cb8c660f04252841aa90f4e94b064c95869a42ba640c28124dd31b6320948698770d34045817c985f1aa43538b5e97f7139cb654bf999020d546284beb97f631b41a88c2e969f30ac64a835118d12d265a48bf906be30ea5a4c35706aa2fa25a0cbfb06ae0d545f54b318a3e14543814b2f965e2cc45a0835f169d2cbe5978b3f06a22d22295c5250a56438ab88d0491855457606b915cae1f14c4381570daad24ecaac4c5792b115c2e2c284869d335c2c74c845d1b355c2e23184571b315c2619f8250ae0f44dc48e47d98e1e1f62b82c05308115c0e22b964111ee220ab20c4572c8132a63b88ca8ad0b0aac11f9222aa03465426454eda8ce518414a54dd867a4ecaa60c4a7224d4d661e684069dc30a9c3614ed5a2162504764c01108253a867508f9b04723f02750c23f04863de26f2cea1047e09146f24ea1ad0a37f26f6ce651d423b246f6823b1dc137b676a8dec9d9308fc1228ec926b237927bfd4dd04012f9e1aa835717cd39be2dc89df01953996a768e65047639ba770cdfd26b23b8276ad3591da93dde7bb8f7e97bf0d5c5ef4c879832315c1a88c8695cf2aec5528ae6a93b00740198406a8f3139c86e50698d6641a285bd049216e410a928c07b00fa160cb3950698b020fe4aef4f898afe4982010c9fb004228b251dc2e928dd0086a3c80211475277e05e80b9010201f49284021804200b40148019005653147c480af003202e44ef81cb00f601f40b980290a6e048a7c6c75d0ebe4e727c5c07b00fe1d6c3af82949ccb08fc1228e6493bf199c4ef850113b13e2629c8a3a9f031ac44e04f118d6e41a2760c08100fe53026edc2e92a01241e333842f120d008605d80af14765c0cb82802105c2260a010c96500425c0c05780bb05b2090c122808100f601c400c807f005601f40ff949d1f0e3e347888f8b1bb63e041178315062212741e2842f019e18a47608f89082a062415287aeae0b2594b818769069a02ec015949d138208ba010c0212e060ccaa4ec0bb015e006401582d903fe3dda010c021017202f405780bb293a5c0c33380bb015e0b847838964ae07199c4ef850113b225ca7bbc23f048a090c7bb5701869a4c5a7eecfdd1c055bfe05d80b912160dea6d8c6fb1b615ade39485f32d6d464e3599192adfb102c98c848cadf700cc01882f2adf31acc30f4d3b8b020fe469d93aaadef1d54b58c6772d6154b61a6952cadeb1adc16a95f52a7e11148414ee98d6a0ffc77452838b5a4a0ab79c3552c1e562ab76d6ed1af95bc68d488e2ada310b421996d0addf111c34d56d1ada235e2b76c42d1af15baeaa98bd29d4f00ac03f801900f63a9c485494d916a2534374860aadd31a9c4e841d5839e075417a52bf95822f240f78b26a50b014c95f840699bb33749428b6aadcf1ba417a56e58e1e1c34344552dabea54b2b71c46f01ce12a426b56b98d525ae2b68cd7700a65b42b70c1cf053a0872b6fc01304395b7606a962708b64d8ab6dc7c9010d5b660748296adaf036cafd56d583b258d2b69c71927115b46387871124d55b3e387870d158d3a760708e9cad9b1cc419756cba98614cab64c6891ded5b1e35896c58be61a72b61c1f100c15b068c295e91c2118de38f8636ad7f17ccb5ec6c90d3944261a8904307160924884532b8e220d3499556bb857a52cab5cc1f513a1) (q (ReplayFast.packedGroup 6 0x4b6418a8e168d8b0314b4282fd20ee078c09f80651b42361c96c81950336075ca2b93fb1b3a57f43148d972c3e128c3625685818a08b40eb907703c64b646d05519825a067c9fd513d894a368283bc17f018a41dca2b822f28ce08cc6c492d91b1a0bf4120975f1b4201dc1538d8f1b063644b428311261e44f46cd8d872ede036c0ca93fb226141de83b8d9f02fe18a4322864b1b42365c25295191b06068c0ce81a5032e364c6c28d9d1b0e0ab43b8807501ae1f6aa8cd0771b3e19146d0864b1b2e1294a8c80b3018a08b40eb8d890482363c17096859b2209046c783ab073244f46c355199b2e3684314817f05fa04bc3f7886f0832106c031800d002244c415682a72e76364a83bc0b3018a090c1228d891b22363c70b83150622360c09290771b0d5196062822f0c8a367cafe8d97045a0bf4314817f085e51946ce84a32e86360cbcb8418a8cb06940d3819b1b0604946c352d99b12090c12091cb9b3e4b646c746c58fde21bc20c43e1914e21aa0f1c1e307c2361a0f1c1e31b3e0314698813f1b0636443628d8b062a08cc11686490a2e438a362d72b027e360c2908d9701ae05fc0d18d93055a06746c280752292458c8a386c51cee106c03296de8d8b18cc95043e1ae5603140cb81950332360c6c28d930d8a36446c5905701b2036c6c795191b35078e6c8972b0cce1ae406291cb1b161b146c18315045a08cc0f1852107c1472e316823f055605fc8e58d83032e361c06b9685085e4a862908d96a3970aac0bf813f1b0e06540cd81991b0a36746c9807506020884899881301b2213c74ad1cb1b1d1b1609f8d871b2202cc06286c501b24a82362c1991b260ab40cd8d9d0ee2129c0ca8d8500ea05fc062923d0fba213c42986c50c5208cca3382fd1d2a3632950d0771b1d449e17e80c5045a594c0eb8d8d1b1201dc15392a105fa594c6c682a700ee031411681d71b1208cc09291271b3e12943258d96a27b04946cf80d71b2605fc06380b3018a34c489e82fd1c2e08b4b2982331b22362400e803303c607846c686290c96192432282410e06365c6d08d8f094a5d84723915f1b2a5a042168d9b0a0a4c3c1d28403075a0b7482d84daa27b04946cf80d71b260314698913d1b1209046c792d91b420ab4a328d970c9608bca338d8d0a5601dc6ce84a722694b6605980c50c8a4bd4170946706924b62a32c17f055a12944a0913500ee4ff60068d8d083618a4a33513d824a367c06b80c503ae3d5ca2b8d970c5219146d084a51c8e4fdc6ca412581ae364c0bf80c5017e02e469881251b4244f4b8482431b1236440eb8e1728c25eac18b830d05fa18a43278d970e0610bcbd48d9d034236149fd920128ca1fbc84a8d9510de1f049f9806909ee001c47284151b3612749fe5709a27a04946d080d71b2605fc06297a705fa43b46c4803d2c8608b4b2980670cae07346c687bb22be365c152976122d2128c6ce81a12e123612bd3c0d702fe5e9c6c4803d2ee6019abd3c1251b42035c6c997ab1b2e10bcbd4806f1b3a1eec0d087e524af48046c2513d824a368406b8d9302fe031c0628d8f053e0e24122959105fa214489e876f102220bc9aa925704b6209436b8d8d0cae0cfc6cb881b1b0a5ea40d08d9cab2309146c98389053e035c70b8d89007a0b3c12e8d8d20b241046cb86290d2e4d846cc412581ae364c0bf80c52f4e04946c281a11b3a1dc4ac88d8f048a214473082fd105a385c8af97adacd23622ac8c0d7024a36140d08d9d094e5e9c6c9817f018a02fc05c8d312f5a090c6c48d9103ae385cbd4946105fa0c5c1868d970ca21c0c08793f31b2a4744a3295910f755eb66ce84a72f5a0bf48768d89224e5ebeb2980771b195eb66c98d9d01ae05fc89e88112395214606b8389048a21441b457ab818a195ca2b57a981ae05fc05980c5085e128c6ef829f054a363c6c697a584de0b72092d7a702fe01d40928d970c56129421787ab0fae090c0eb8d88824b06ac0928143035234c429580f92f4e03143eb849b0942366c6cc97a507a605fc06280bf004234c470b82fd28ca365402990732b2655a432895788faf03e403a817f018a1f5abd3c0c70166031405f809d054e0ab41508d8d1b26363c0ef8e5d0346067c6c38d831b0a04fca1b97a59b1200f4121923b2f470bf4116571f855608fc24984b7095612c43628d9d1b36366421b80db2e3e164426654c181b647e2950c199034e361ca608d9c9d370a9c6d0829b1b1e3a6c9505751aea218a4b215751813a5e8c6c790ed2ea23622bd1c29b2f355e86010979f1b265e84b9dd73b1b195e7e14f82ad2f3d5e8614d82a72f3f363c6d080ed095e486a10fc42f047e18bc10f579d8c5247eabcdd6531b195e662598d9caf2f21ac84a812eaf2b0ac4a3082332ebe3622bc9d747048636246c8831521d95e4624a83c3087d5e3e004812aaf1b10d4bc5c42307963652bc4cda10936038431482990a42360c0c797871b160adc6c6945911521b143b89726af0f063c1808949229244bc8b1800f04452526004800b12915e1615e972f1b155e0e03b81d304765342bc0c29905620acc6c58d9303a60c0411187eb23cd5dfe6d080c9016a126c25284a71b36365c6ce841f0be636ac2cd84daaefb0a3412e8241154d5dee1c488b30ffa0c548ae8d82aef3060c0c297779b060c7c6c94e9b8cae) (ReplayFast.packedGroup 6 0x366c06d89791b2e02fc6c580c7086610dc6ca8d9f20e2146431486430a4236746d08d830442078c15597872bee364c0cf8d84824b06ec6cd8125093236744bc8d6b8a32365a10cc2a92f0d049610c8d870376366c06d80bf1b16049403a8001001236140ce819f1b06364c09f8d6b267904960dd8d9b01b6049405f8d8b02fe369c6cf823f20ee488a6d3c9791b2e369c6d0864323a347fc6c84da78376366c06d89791b2e02fc6c5817f03c60aac8a4915f00d2000c8859464843306ec6cd80db024a02fc6c5817f032e06540cc8d831b0a4fec6c9807505520c049119131047636440f18d8f1c9e3682092c62912f2365c0dd8d9b017e362c0bf80c7024a108c20583bf079636646ca8079285200fc8a491f910c208fc1f78d911b3e17f495b4125817e362c15482190426364c8e88da7024945a603b807922d2363292bc03f1b2925e605f8d8b12f2360c0d18d93055205fc0ce8d8500ea06ec6cd81971b0e037c0d28d9d085a125c91e88a72292451c2df80c7018a495c2cb52cb884a4b6a92bc4191cee1dbc31486d71b4125e60dd8d9b12f2361c8fac4972243037c9a349798376366c24b80bf1b1606540cc8d851b26036c82b4221894644846cb41bb8376364c0cc81a3033e361c6c193fb04420e9684a88ea844308846cf81bb1b26069c6ce91d1033e06646c380d7074a365c8908d8500ea02fc6c5817f0f8247646c4897924794486253849f1b424b2c6cc4979817e362c06282a3053a47d21d2c1bb1b26067c6c280750332361c06b81a71b3a068c6c193fb23a202fc6c5817f018a128c1c7951d134a42546c782a30f8236348ec87b91b1106ee1108d9f017e362c0bf80c70166031415489791b0606740d281971b0a36746c3807501ae0e948908d8f24ae4cc43fe81baa66305fca2588b31b32129c2518da11b2e4b2e1e987a0a4af0e1c9875121874a25e46c181971b0e035c05f8d8b02fe031c059823b071244840ddd2cb037544861d289791b06065c6c380d7033a361403a81a51b3a02fc6c582a902fe1ff440188b32bf2128c31491211b2d0e964bc8d83032e361c06b819d1b0a01d40d28d9d017e362c154817f1a62078c6d08d910a42365c25188b310520e946c7823b1cc10e96b3280c70166136c06283a525ea1adc3d44979818e02cc4bc813f22db476c6c34979817e362c180817f025e02fc6c58301055205fc06380c50fda425440890fd12f208e411d8d891b1e3644998930f20f209bc1c38d871b1a0da406b807703a6350c3b7916d0c52177c6d04979817e362c180817f018a544c4bc90f701b236248facd8d1b1e1ee613793308443088406b91f51b0d088611080bf1b1608fc0bf87b91b2e18bc217964f20ef0aa46c991d120ee369e881806e8f7302fc6c5823f1b4e3674110817f24ae366403c87b923a2364ca239163289e51962908d82a89f0aa4180821b001e44ba8e8c1990346361c09f8d828f73495c6cc8079017e362c11f8da71b3a08840bf87b923a247640338d951b12001483986290412534415196848f7301e405f8d8b02fe031c05987bb0f82457c3f287f12896200ca2382a3053a364c0cc81a3033e04946c38d831b0a136c9fd85450b7605343dc81baa4af0f4c05f8d8b047e199c063840b213218a492b8d95007e10d403587bb223a450c6c685f30d2e197292bc0c70166449a110c0bf1b1608fc06380b3013e369c6ce849f1b32088421a91cb9b2a449e23484d684435cac6d0809f1b4e36742518d9704421eec24f8d9907a601ac01b803f1b2a11a49f294b09b4f02fc6c5817f034a069c0cd8d831b4e364a110d11d0fca02ac05f8d8b224e18a48a1821d0442363400791cb1b060c046c9819923df23ac6c351cb834a367424f91698d2e3662893c7e5013e02fc6c5817f224e364c8908d9d034a066c6c18da79b4e361a893c1990346067c6c38d8327f623aa890c49f0816366283bc17f0346067c8938d828d8b0a84169413381b259a2092c1990346067c6c392571b0502fe09280c51a6202fc0f18da11b220c5411986552d3d02fe05f8125032e361c06b819d1b0a068c6c986c50166031403387bb0f8645a44178133045a594c0e681d71b1a36246ac824b23de363a099d743024902fe09280c5017e02e4698803d007e36246ca81d7045e08b4398831d02664fca74ad7391b252916ba687d78c9608ba092ca451b42360c0f181250fad29166c180c51d2a08b4a3282fd027e361c6c88195033606646c293fb1b3a364c522961e9d2b3a540928d829d2b075c0ef8d8d0d8a02cc6c38195033236146c98d91067e5a44551cd8d1b12363c146825d154529163f387ef229621bc52281cd03ae077c6c48d8d0496096c12e944f1b1d291611795fd0c5219146cb8d9f094610bc20c47d79b0e06646c9819b1b3a06546c280c5148a08b4a3282fd1b42448425382ad0fda1f5c40880d91d2929166c381991b2606546c286c503be29146c641258d8a035c09f90771b4251940eb81df1b12363401e80670f761f0c3f2882f2a32364c0928d59239554660bf9518a24f4fec0965077827e035c362817f2e56449c83b8001000600f48988d8905420a9cb42cd8f25b350dc6c65077827e1b1489380d702fe41dc033800928c541de0f186c502fe035c893923b224a3614156819f1b251b1683b86c51b0603140f18da11b22))) (q (ReplayFast.packedGroup 6 0x59aa32cc23b01b214746ce84a72e32041c6c28075222245248a3918121fa14846cb8633078f53c401242ffa5420bfc6d08bf10052008c05f83c70196033432c8d8b020e361403a91110c6612946978d8703024dd4a794d2f819a5cb4a0f42ff9a660f1c36b8d31017e042408582ff1b2634bc6cc8d330c524cb486e8d969a5f1a4c6978702a1bb2fc40148023017e0f1c06580cd05fe364c32c8d8b020e3614888849d2e2a01d40c69209226534ce0148023017e0f1c06580cd05fe364c0838d8500ea042c08491111a621dbc3c287870e0636740c686931b32127c2a2923d114e16625f8c2ff1b2619645f88d8a9a5f1e14191838497e308ec6c892f71b1d0f1e1e382ff1b2602fc06d8d9b01b2035c6c78d87073e455a1e4d3211b210f1e17f8d93078e36441899712878f124c05b82ff1b2619646c581071b0a01d4888918122921f7487e914710f60f1c6d083c9096212a46cb8d9b0c66239400980250476363cba782e08793041c6c280752222124c32c8d8b0fba21ec1e38d991b42124c03a91110fba21ec8c088a91c760f242a28d9d096e365c31986c08793124c018801b088611041e18455080a36521e3c493097212ec25a8d971b3a0f246cc42ff820e361403a911103160bfc18183c7092612e425d84b50fba365c6ce8d9910f60f262a2913e878f0bfc0838d850cb2362c08581091a620f1c3148c6d1b3e08fc5f883c91b192fc688881d3067e450c54ac80f0a63452c12843c98d2a43721e3c2ff078e0c0c0838d850cb2362c084810b079234c429787030d2a2a521e3c2ff0606041c6c280752222062c32c8d8b0212042c1e487dd10f60f1c3fb80f11a6236745f88d990a8a3a2419f8d8d0d2a1c0c22183c50a62365a5f8cd850d2e2a565f88d8c879334c41e48d9d0946127c6cb8d990f5b1a4cb8743c99a6214b46cb87ad093a36621e3c2ff0606041c6c2818b00ea042c0849111006248f41e48d9d078e125c2968d96878f00c4084810b05fe041c6c2818b00ea444432c8d8b060648f40148023017e124c1e48d9d102634c46cd92391b1e08ec1e38d97093a36643d68629228658623d6c6d70d260f863c18702878f34c41e343c99a62128c6cb83c7a65a530a181c023005202fc06680db019612bc6cd42ff820e361432c8d8b004600a405f8da105fe033406d80cb1b3612ac25684a91b2e36746cc854522820f8472d42ff9b42041c6c2818b0cb2362c03a91111a5e34ccb4f95cb2302452487e91470a42365c3198e770836004c1e483c70412088c18182ff1b221eb446a842f00ca1cdc6cf874715295a7e397810b021234c42f98702ab97042408384a7094a36748518d968cb35d0cae546518ca2196438156919a62193c6d084a50c5201d439787030c7e367c21797130f55593e6cd941f01da361c6c7813f085e5a0aabcc02f045d4446888964f1d2a0bc469882ad054a36846c686952af1593e88882992b9700bc11651999d2e360a327c64f2b9544466c5829d1b1e02fc014829922220aa46c9802301960a8c6c682ab1b4200bc69890af0d2a0b5caae837aa223008c6c592291b360a8c6c6829d1b1e0aa46c982ab1b42027414c80f1017e34c425d8d9d2c9e0e14888838105fa0bc46c3838707321a542df957f064646646c1564f85561b3c6d052298556368405f84af245143ee3c286950e05174e3c486f70d350a1e14c84990b0e02fc69885d3062643ec6c2810909e614842918d970e0610b41438d990a8a589c43588a70b321dbc1c2428786260a64b278d8f07320a1c3499685a2a20ceab27c2a105363684b0cc6971b1957f60c997130626364aa8cc88b2e8941d60c39074a89f18b4155823f043a205c44588532e3d50a63408ac71b3d4fee24d84a50942366c6cb8d99010223ba99ec2b501960b8425d918490a31dbc6c3818305fa03340578d8f057e02fc09f80ef1b220c446c9979f071221441b48d9f109a19148af94572f5946b609f8183000646b2998c18f22be036cbb08d8d0f762194004801111660aa46c594670c52195c4728d96a5e3063c09f92232ee64ade06d8d3100d210b421b8d971b3e08345985223831e036c0008007000600f40958d890fde44dca30886f0c5223946cb86571b4247fe24d82ad229141de6c98193030a36746c380e920ed45ce6c680771b261eec8af88b3288e36746c890779b26063c6c1818b1b0a041c0c28d87017e0eac0e58e4f8b3641423dcc2af0f71369e11d961892f3131c22a85d7128314fc2c94869856a45ca1b0c3610326061c6c98d872e9e4bc21b0c42d01b612941538077247a22cc3ee90950f7621bc1b088690c66362ca308dfb1b120bf401e806b2f2a360c764961e90d301dc15384a501b621a21b0c0db0fba21bcbce424f85620b7412d86b9041a125c2068d310966078c6cc920310ce21b48a588751152250432489791b1a0a9c72f8e8f0d8e093c1b081451b2636142aa96b492f30ac412d84b31b32480c433914b128209d4b534941a8ce08bc6c681cd103b0a9c12641e38c52078c6c582b11bf60b8416e834929da1ad434083311b21078e314849701b602fc3198da109760ad42ef92c90ede364c0f192250196363403e81d3103a36120f1c2a900ae360c0c783011b22393ca7c8d87070e04fc1b4884d109e44dcbc7923c837725042094125a1fa350a05fc1250376) (q (ReplayFast.packedGroup 6 0x5ce41164367804a050cae9802f06ce036c06c8d9b1b1e4624158930f05e20ca41d580d71b0d0d9e6c983671b3e18fc322852f065a365c6d087f9894a14c60128d8300ea06240789111225d14be1968d971b4212940128d83031201d488880f1006200bc17e85311b1e03641169653222603246c687f3067e053429f8daa86cf050c1968d97004a360c0118029017e199c1b382bf060614bc24984970196366ca0f964f01da361c3dd8d8f0fca480409f82fd2b2114be012832d0286199c1b382bf0606360c0c48075222248f484a852f23cd0d9eae995350cb61bf4088432d804a360c3fc80251b060d9c1968d8b1b220c046c98e4d1a5e18a417e9111017e3d444168d8f20df0e641bd482da22203647268d2f0c5208eca8b8d8d004a360c1b383011b260bf4b92882d00ea0e1cb99482d81b25c94169800b221a20b27a8c2b30572363c6c680d90476545a196ce4d1a5e0d9c17e80251b0600bc32591892ca608b46cf8d8f1b1a0af406c82451b26063c196945906a220bcb2e4e4d86ce0bf40128d83005e02fc8378f51027e5cac6c88d871b4239346c583011b260b041cd837aa0df124c697836705fa00946c18029005e02fc83780b52146367c122823f1b1e486c6c550a38c96190c6c58da1060208ec24d8d931b1e0f246cd506f817e08b46c5823f0476367c6c7864327f636827a8c09f015234bc31480251b064444078812d212a57e46c58e898cae5cac6d04d699b26500c6c64d33804a360c0118029017e34ca697c0311a5e108a699d2e101da364c90d83011b1534be1b382fd004a360c88880f1005e032405b8493096e12c425582351b3a36646cd8d8b032201e406d83011b2636448858d6917e304fc6c34367804a360c88880f106ce124c25b84b1095636746cc8d9b032201e406d912e86cf0d9c6c78bf11b3600c42798423004a360c07885191b3a064409890951a5e04fc6c3941f23b534be06c8629004a360c8888d312cfe362c3288657021a36846c284a72bed0d9e5f88d9b0062108c0118029017e0d9c07688ef10d24894bbf4bf1ae4e036c01884230c5213cc0128d83222203c46988191093244bc03a89491b0a362c0868650954758b46cf484d909a01aa427c23b1b4e2136002821a8ff30644b934367804a360c078803106ce0ac415982af1b16364c6c684230c524fc4208c7eb1a850d9e0128d83222203c40188023005202fc69880cb11de03340748d9b1b0e04fc0c1812b2262425403a80010f823614034810d021e10dc8498d9e865b01dc0128d83222203c4014802f017e063c1b38d8f065a362c1588411243603a46c3813f0a6244c49fd8da10cae08ba298c2b10a5f00bcbd1441186ce363c1968d8b056200946c1818f00ee44440178493096e12e491e91811b3a368442788a923e21dc417e86c70c5208d2196c0251b060c040e9818f222203c41964367804a360c0c78077222203c42088d8506ce36642978d8b060244b4426914906d64d5424a849f0ede361c6cd8d9d02a641ba297c4111b0a043c08680251b06063c0178d310ca214bc0648493096e12e411a94591b3a368417e881123e114be69884111b0a043408786511a5d0d9e2088d85021e04340188d3109620d9c6c5865108450d9e0128d83031e444407881d3060244b440f884d23460d9c16590f7102642549f8441181e200946c1818f0a5e0534888853f0822362c18081d321a6479a208c077222200946c1818f0492050c298923d212a5164454802f082236843fc8a958c521b023fcc0251b06063c3d6d11101e200bc89787a785fa08c2208c2bf0cae1042298c025005e14c4726865985e23d42298cda1094e12846ce8d9928021bfc851452f804a360c0c7824900ee444401887f50fee44dc91e849305fe362c2978423057e5dfa297c493004a360c0788023005200bc05f80cb0822195c6d0849b283e47ba208c23505fa479a17fc7f9102220843fa916303a60c04125821b0596498a012d11101e234c408381090216361403a82ff2e3200946d082b505820aec6c78d931b1a036419f84111b2e14b46ce87ad1b323a2424f87a688230bfc0128da1057e362c32c82bb1b1a074c888801b056a363c11d821d0c5e367c0838d850582364c19f80d902125c6403a810b01e200bc6988aa3082205343fc87f7104248f412584a304b63674101852f258d104617f80251b420afc6c582b51b1e08ec15d8d8d0cb2074c888821d01b25c640838d8500ea14fc29887bd2226127424b84111b32366c6d3906d24ad14c617f80251b420b0408382bb1b0a364c6c6833f057e14c232cc2ff004a368415f8d8b020e36141608d930576363419f81d322222a52012d71905fe041c6c28075021604248888d310cb2363c15782b11b1a362c5f8880f004a18a48a18d91047e367c69990911b2d34ce05f84a52226036c06b8a679b36361c02fc3ab22ad00965f8880f05fe19646c782b11b16041c6c282b31b260abc6c6833f03a65c6403a91112b96444c6998d970c66009402f8a669a670bfc0648d2f8062108a5f8c1071b0a0bfc32c8d8f0566364c1578d8d067e0ac4298cd8b03a644442984659821604240178d310cb2362c5f88d970ca204d41184bf18cb2362c06c802f0212042c5f88d91020e3614084810b222200bc18a969104612fc669882451b3e364418a82310c92) (ReplayFast.packedGroup 6 0x195c295822e846b02fc3c380252e720e12092c025017e03f647489fd05fa4a5c6c94025857e0b046c589fd1b25008e698832d1b2e03f46c2810d021e008c25284a3093a125c6d08d9d1b32366c34987030f0617242ec402381fa36140128d83222203c40118029017e08d46ce8125082236848b484bb01960bfc6cd941f2482361c6c7813f042d0bfe17f85311b0d0bfe1968d970606362c2168029004610446d082351b3a57a46c7877f1b4a18a40128d832222049417f9169255e063c9648d928eff10446d083031b1608d46ce8023005214c46c395e90476363a298c125046a367417f832d1b2e00949a38d82882308d46ce812505fe03f46c2832d1b2e00946c180230822363c9208d9b0a624d1c6c34531824a08d46ce84111b1e00946c183031b160bfc888832d1b2e18cc2984411865a365c1818d8b0c6608d46ce812505fe00946c19111004600a411d814d0306361c91b972f1b3504961818d8b065a365c0128d8322221044092877f1b4218ccbc38d9305660ae46c78d8d04765e148a18d9b102e21bc8a096cb1b3241b46ca412581920c0c6c582351b3a0cb46cb80251b0603c404d80db01b2366c6c78d33056a0abc0988da11b1a1fb431981248eff0c0c6c580251b06444407882c10576364c6c6818f060248ca208c3031b1608d46ce80fd1b0a00946c1911101e2155c6cc807908221dfc6d082c11b26063c907477f81fa361411a8d9d0aae366429f83031b160cb46cb863328a5104606482351b3a00946c180f10136036c06c8d9b1b1e34cc09887e710ea1e9a181c77f0c5200946c183030562363c06c9111056e363403b82bd1b26063c8a4914701fa3614087810d065a365c69884190e5e10bc20847a781fa36141968d970a7e155c72f8d988eff0c0c1588d8f01b200946c182bd1b26063c15b8d8d00ee1eb2181c303065a365c0128d8301e200bc21695790c5210644359095045a0bf49f88e9488231c0c31f8d9e860708d46ce82ff004a360c01180291b3648dc6c38183027e08d46ce80fd1b0a0cb46cb80251b064444078910b1bbe01e42148d991b2a155c83642ff804600a405f80cd01b6032c2568d9a846b00bc17f8d8b06060af4bd1823486cf4f9c8bd8797291508d617f8d8b06060af40128d8303220cb46cb80fd1b0a043c086911101e200bc698961f0fde21bc1b3912f00ee01e40068d8d1b32106c31482350d320c843814367805e0d9a181c2ff1b1600bc181841101b2363c158836786ce1966314822e8823364c208832d1b2e03c40128d830606587c3f7886f226e0bfc6c5819101fa36140869111005e44bcbb0800d1b1a106c15b8629276608d2208c32d1b2e03c40128d830606587c3f7886f226e0bfc6c5819122221044897976127f9104607e8d85021e34c406c8d8f056259f4314836686070bfc6c582fd004a0cb42c380fd1b0a043c017892504610bfe0128d8305fe0c0432c8d9285ff0bfc6c7832d1b2e0c0c6d08633082200946c18191222203c41b38949225d196617f8d8f065a365c1818da10c6610442c380bf05fa36441cc9685070510460128d8301e20abc1598d8d1b260c04208961e8b330f246c94531af0e364c6c88399232d0c0e17f8d8f004a360c0c8911101e202fc15a830322d244bc29882fd0602361ca178d928a630bfc6c782b5060600946c18191222203c409f910a878f18cc11d814c85ff03640128d8303220cb46cb911104760534319862f1b42367c8b480251b0644440c88d9101e2442c897813f05fa0c046c38d930736233a0a6d3752c9a106a07ec0fd078e36840128d8300ea0cb46cb9111004600a405f82b50606053406580e901da361c6cd813f092e26920a6c3c71b4200946c1818900ea0cb46cb9111092612d425787dd1b32366c437814c81fb0f1c6d080251b06062403a832d1b2e44446c780d90a621f7443780fd096a12bc6cc8d9b029b0f14216841281fb363c06c80251b06062488880750a621f7445580fd1b160bfc6c883011b260bf40a683c71b4202fc94b8d9d070a00946c183c71b42062401880bf1a621dbc3bf85990b2e14fc2a28d9908a61a341bd839b0726361c3b685bf08d6366a298c0251b0603f46c582ff0602364c17e8d8f029a0f1c6d0832d1b2e02fc25192971b390bfe6c7814d01fa362c1968d97004a360c0118029017e0bfc24984970196507c4748d8685ff363c06c8530829b03641e38da101fa362c0128d8303120cb46cb911101e202fc16082bb1b263634180833f05fe14c40a684a3092e14fc6ce8d9b0da217248b843c781fa362c0128d8303120cb46cb91110c6612941e386591b1e03643d383011ea2364a32cc3c7065a365c07e8d8b0c6600946c182af2f0236321e3c32d1b2e03f46c58633004a360c05f8659078e03641b38d8f0602364c8378d90878f0cb46cb84a501fa362c31980251b06062403a911123021f7487e886f105a363c11d83c6905b00946c180fd1b161e9c6c883011b26196405f906e8ff3480c6cc47a7865a1fe46cb4659865a365c25280fd1b1618cc0128d83031201d488880f105fa44bc1b3c32d1b2e00946c180f1004600a405f80cd01b6032c6cd84ad0952367474b8d9881fb00bc1b3865901b203f46c7465982860d9c32c802f0f4e14c232cc32d1b2e009401784a51b420afc32c823486cf00bc1b382bd0a5f)))) (q (q (ReplayFast.packedGroup 6 0x5d1a148c05f1b3e078c3f48da10182362c3198d970c52102c6cc82351b2a41c406482e0846b12f4250803f08663a64a6385fd0d05078e0608d8b0c52017c6cf81e325ea0b746d080c90c66365c8388d950d06108c20583bf1b3208d46cd8e730a5e1acc24742358942036c219970283c7017c0608d8b05aa08d46cd825b0c52367c34386830bfa0a446cb8633085a078c6d081f91b1209bcba790310bbe12d496841f98472073c01e974703f2202c3e1429180be367c31486870182362c11a8d9b017e102c10f84b7052212e46d042919b3a366424a807901b60e1c35c82ab22a25d3c6c98771032646044088369042a2c7a10fc05b043e032a11ac629017e14c46d086331b2e12ac477821f805a108a060c62900be367c158946128ce03046cd930f05ba0d2414a86b50d050306314805f1b3e519c6c680c11b420a446cb836103c63672060c2b125ea0b841a486b129d9017e01080c10c520e0c10f8d8b046a518402f8d89007a0a446cb862b085e368403584b50f760cb46cc42918562104210fc0c1004202fc316862f1b42365c15a82908183087c02c8d8b047e25746c8821f084203048da442180b2362c11f805b1b2e015c02f8d830cce008c05f8d932c020aa40c78bf12a26125cbb68a671b21087e0108023017e34c410f8421047e090c6c58d891b22486c15890ed03ae0c5c8918493061a017c9f98d95086a32a46cb8e471a6641e46c34ca99b2a364c6d084b7096212ac6ce879109123a646544421843e36840108667017e41bc2108d8b0cbe3d4491280cb1b1a017c15980772286364c8b185192e56511c6ce4421a0de087c0108667017e486c24984211b2e54d486e8d9b095212b4bd08d991b3a44348768d8900be428a886c079085e251c02f87aaa1bb10bc01080231a62036c8518d8921da075c39893f31b2a249401f886f0f8a5d1a837c02120de362c11a82b128c2362402f90a30822365a869d0e3045d428e217803d09264d72837c21f1b4202fc1558f51244a363402f9143223a1eec8378d97094a2fc2837d78d00d600fcbc54f518556124c02f8bf11b2e513c0e98d8d286e073c6c44bf1885e1e8a10fc021017e049415a8d9b0196036c25c84b51b2e3664901886d21fa087c1c19361007a3624a308d8b22864b621c1c23f0486362ca308d88843f02fc01081251b3612d46cc84b91b2e480c43787c510da43f48a3807909763674249843701b60ad4369821f1b1619541c1979300d2360c6c8907917e10e0e0118d31000600fc01e8d951b1243b40eb93f305fa0c748cc421f804602fc11f9447043e01bc6c982fd2eda0e0c770c39f1b0d10c61e583d31b2a366421896409d2f363c6c48e95855e5e92748c2dd04b6207272fd7991b31249624b8425251121366cb8d8b053a036c249972f1b4212d425d8d991b3a01e41e2842d2236008c05f81911b06589c436886f21fa1f14492884c9c9b061c6c34dab9b4212d46cc84bb1b3a10b41e2807901b6124c0ef8d8d0536446c4d2d345128f06440c99776846b02fc697921a844336441108d8f054a01dc69980d705fa0c544d28d831b3644d407682b1017e124c9fd921b046a3682110c2a5049201dc699977901ae016401182c3128e09141208d911b3e362418a977b03ae360c2498dab1cbe01a41108d9500a6393272fc49300b2008c01b803f1b2a3936ac9962d1b3212746cb4dab871236aa110c42904425ca26d5c7c1100645724a3cd332ef20bf46c780d900465ce46c98389128e364418a8317061a360cbad91ad28c5251e6c98d8d00fa361419f89469a6704fcbac4d2f9bf603a46c380ed1b3627f66c889a585fa0c54188830d1b064bc46c9492585fa04e2434c0ed0be6032425482dd269e09d435148518bda1892416cd8d030a5d823d6c0791b311e9e09c85170a4655ca298c7a70a62363c6cf84af1b2217543d68d8b04760a746c380d9004602fc69887ef0c52190c31d86411b2e1d1c344882d0f4610a46ca861b1b12073c10e911d0f7659a409f976d1b060c3cab6482d8442367407e97308fdf47446cf47ad816a191411986d7062a21446c147a7895e367c05f87a70a62363c14e8d9f0f5a36442ea8d8701b212bc3a384db0d0e172431486431b3a365c110818702991eb625780bf0efe08ec6c547a79b161dfe15f86452945175607584af23b516661e587a08a6312bc69880ed056a135c2978d9101da4c3c74286b705b914be26b857d09b5017e06b8d8701b2363c06d8d9b017e017c6c8452b856214ba208d74d045d0d663588296865b2194b134303a0a2361217fc0bf00b258a46c687c3105e1eec43980210196486c15f82bd1b1e36846c980d9048a12849b986c506b23b82167c18728950496076886881fb361c09f812501fa363c2cc805b1b2e12746cc809f015601646c58d91018202c42498d31060254246c482dd0baa0a0c74885c708d61362092c235017e049415a9238846b008c0158019005a02040108d991b3e12746cb8643298903f601280bf00b203f46c541259b0e363c0128493017e032c0928d8b046a364c16788510b920bf46c38389004a02a424980bf1a6216e417f8d8523921fb440892631b1a1a54a13830d1b210b3e6c98389004a04fc04f80ab2b22385c6cf8d890c8a0b3c820975485ff34c417f42359b0e049411a8d8a85ff17646cc849d1b2e) (q (ReplayFast.packedGroup 6 0x1f0c41797208187030415b8d8d00be03640618d9f048a078c4158d8883c7017c0618d9f048a016401181d703c658d46ca843515e5078e0eb805f01820adc15f8299019202ec02c80231b320bfc9a88d9500a600d41e886a28187030415b82bf0186365c325931908160f5c35140c381820adc06182bd1b26032402f80d9058608340f1881b071245b2106c2411b12078e0eb93f68187365421480c301820adc6c6805f0586078c6dc977d1b11078e06082b71b1a0af46c980c90442361c6c887470bb634e426a40c381820afc6d084a5056e363403b82bd1b260a64064805f01b218a431f822703c636648938d95007e0f0421480c326bd078e21d86a2818718a425280d9004602fc69882411b1236449fb8d95085210548a387a72292063c6c140c180b2017c06c80bf0182366c89c8d9900f2078c6cb80c3093a0f1412282410a6236246c88da128ae448c70b8315054218a46c98d83031e42320f1c0c11b36016405f84ab019600b40108d9f0c964c62061c0c11b36016405f80c31b3a12b406584ad09b65d8c4a740c38182366c02f8023017e030c21785311b42078c15083c5093a01e406c9149228e106c15080d926e620a43dd8023017e18a4a2b8d892cd208246c38d332ed90826150916722ad030e24e80790182366c02c805f01b2030c2988da1054226943d591f90c5200f4a2b8d8883c7251c0c8976a8187017c05f8021019612bc6d0862b0542473c13f8d90818303046cf843700be091457940c180be29146cb8497018218a43228da10542030c0f182411b12230c36041e381b20a4401b8007007e00f44728d951b1221b430d81d7105e477410140c38f762194ba040c1948a365c02f82c3017e515c6c4803d04820a443e1882f2eae08bc6d594a280bf363c02f8d9f018603046c582b1148903060f18d9b1b1e030c02d80bf06c2030424d84951b42366415a8081019503061c183610412363415180771b22078c6cd80db1b1e030c02d80c1017e45248b18d4305fa08346d082b50fd2140406544119b260f26180976a841b363c06082091b1a0a8c0f18d9b01b60e0c03b914922c6350c8c088210fba214c0e9820d05661b1c128835f1b250e0e6c88d8f25c641da1b0c2091b1a074c1518d9103c6366c06d8d8f0186032424984b7097236746d0820d04ff57f40c88d82841b01dc8c088211d21082610482391d2d08260f18d9b01b6363c061805b018202fc6c8827f244a083424984b7096212e46c48d9d1b3236840e7807929960aac87e8383041109fe6c881e31b36036c6c780c300b6030402f8d9f017e363403b82a32286458c87e836104fe032c24984b7230236741c1d5fd295a360a13fc08104fe257a1b0cd8d00ee036c15a82b31b42364c83b91fe84ff18f432186a2841b3a546c741e39b1e02fc02f8d9f018612ac1068d8b03c6016c9128d8d03a6136c29785311b4239cc06082db2c62096c13f880f2296207213fc2db2eea350c6c482fd04fe36447ff8334841b0ac432594a283c7017c06184ab1a620d842988da1017e016c9128d8d054e14bc73984550182074c16e82b30706364c236847b1b32365425083c3087e21dc43c9163104222a46a1825106be1b1a061c0c100be365c06181e30a62368410684d70a5e0f2422a84a5070611b423d8d991b2a10a421f922708290f261e283c1239636621b0c4d70a5e136c127c6b7213508363b581e30186365c1068d99224e36542148d9700be030c0f1820d1b32449c6ca83c10a62368425280c1082a093c8a383c906c20b846c98d87055e035c416436183c6030c698823905b63624141827f0b9e136a106c1e30186083406b916c849f12948f5961303a636243dc8d8c841b01e402f81e30a6236841558d97094a0f2417082db1b220abc12d90771b1a46040e9926883c7030c6cb80c1017e366c1278d99041a363403f92252436362c20880571b06078c74782a90ff1078e0c1818f03c508366cb80c11b36093c6cc920310da43f43b4820d1b160a8c6a183611d1e1dfe17e97131b050836124824f0186017c6cf80bf041a1dfc3514769849e36646cb8d9b0ed21dae8c68d8a8ed3030490188672296074c1518e8f0fd236446d09077103a0acc8e1424f9b2e366c24b842d01b6030c060824f082236341708d910566364c83b971b2ec1104605f94f92449093e06180bf0102486c6c58d970182093c6d082b50196015c6c1961906c3125c06d8d910732364c83b83012ec2458c6a1424f892e10b406d80c1004602fc155876b047236246c883ab0732361c6c981851d2a36348b99761228e458c20a8e57000e0bf4bb680688187365c064841105c2485424980c100be093c6c597491b0e035c0618d9b06c2368425d84b50ed236746cc914700f2511c3fcd74f1b250d86155876b047236246c8826f0732363483b83611d1e397a061d7491b0e035c24980c9018602f405f8531247212a49148da11b3a36640c3807924151dae06d972c8ed314c425a87f91b35093e90a876b0ece017c6cf94ed0c8a368412788691b35093e02f80c91b3e093c6ce83611b1a594cba5842193fa361a208c0c908221da46c8907902f9104606482e1070734c47428d90852310b4ba341e39dc2364a060c0c11b1618a40f187e91b4218cc6cb840b0522366c739907309560b6c297933e86d35db46c3432da5fa) (ReplayFast.packedGroup 6 0x363c11d941f00ae03346cb93b5085a4abc2ab87ac80af00940668023017e015c07680e91b36361c06088650412030cbb68d331b22362c18985211b26365c0c282a9085a36da061c0c3029a362a104c0252ee2015a0f1c26f05b505d62df859681875d0c02b8025029a362c697872f0185053695080c110ca009402b80e91b0e03b46cd80cd085a125c73b96271b42366434b8d8d0546377c0c3971481870304432802500ae03b46cd80b51a6234bc31494b30a52365cbb891fa8183009402b8d310182362c697872f0a2e438c8c4975d01831eec060823f0472367c6c48d91004602fc69887470f4e184c2f994288183009402b80e91b0e03b46cd85210a3a365c6ce8497030e017c1548d91050e364a02bd2a11b1e03046c5829d0476030c3dd8865223a015c0a6820d043a004c20b414d81861eec43280571b1e03046c5829d004a08ec88e80231b3603bc24b84130026086c17e817480af030c3dd8d8f0182362c14e842d1b36083428e80571b39030e01180bf0272363c0608d8b05fa5c5414e823b004a128c02f81871b0e507c2168291109e001c993881680bf0094066814d041a366c216805e8183008c05f97430271017e95780010521015e2518865004a033420c841b085a0034a0f8e4d1165009601280571b2e030c0f140258412366c01280571b2e016c02f80c11b160a7411d80d9004602fc1288d8d04fe365401f8433046a47e43dd8079001644746cc821b09620bf4a01841084ff015c6cb83cb04a2363403f82091b36015c6cb805b00be02fc13f84232806032c6c982bb2f1109fe02f80d90182362c14e80571b2e12c46cc823b096e3674a25882905a60e1c1288d8d017e09fc6c982b70ede4e6215bc05f0182362c14e80d9004a015c6cb84b11b3201e43ee885309721b0c6d0427f80be03046c5829d01b2009402b8d970962366403c87dd115608ec25b8d9d289620a425c8da105a60e1c3b88e610b2e361c2dd8fd084a308246cd802500ae365c02f80c11b160a7411d80d9017e01dc0e9951728b2452431488211152457c11a8d950796530c2118da101923a7412886c3070e0d5494d8d92846b00fc21997468413009402b8d9700b6017c0608d8b053a08ec06c80bf09560824298802101960aec6c68077046a4524a8b915f0c524d448398d94846b082402b8d9700b612ac05f85310042032c160827e8413015c6cb84ab00b6017c0608d8b0476036405f820904fe500c6c682b70c5241cc6ca803f046a21dc8af916300ce04a487b423580ae365c25582b70c52108c1df82351b320094916843e85ff060c6c342b7846a366402b8d97095602fc02d820904fe500c6c680c11b16074c012805f053a08ec0119143101e452c43a825109ae1154220853f028a0c0a104c2351b3201e402b8d970956009402d805f0182362c14e823b01b202fc1049517056e35a2104c05f0182362c14e80d9046a366403c80251b424dcc41480571b2e08ec05f862920e6365401f8521224a360c09f82091b0d0ade012805f0182362c14e823b01b2008c05f913305fa0f2213fcd93031e064cb91423580ae365c20586290182015c6cb805f046a364c0128d8b053a0364bc39464846b015c6cb84ab004a016c02f80c11b16036405f94031b1a102c3149783044f14840f1c5191b0606446ce40258186360c24980571b2e016c02f80bf2e5636840f18d9d0932127c6cd8d99227200948b641e380ae35aa061d2a100af030c05480568187008c05f822705fa5dac02b82270186364c02f80c11b1608ec14e81e31b36083406c87a3017e06440c18d9d1b0e3644bb18fb082530bf401180bf02525daa113c1e31b36017c06c80c11b160a7411d820d17e214c46d087a3085236548a28d99044312a4893420d8c66089a02bc22100ae08d424e84a31b3208346ce423583c6366c02f80c11b160a7411d80d9029a0f1c113c62f0a623682106c1e31b3612b405f9139044e10a4bb1820c844f078c6cd805f0182362c14e823b01b238c46d08531057618bc6c69143102e447443787bb082e001c6d3422183c6366c02f80c11b160a7411d80d91b0636441108629044e36842988021085e2fc42518d9d01fa174411a8d93210a0e6ca87423584760c0461e8813223a42543dd93f10006369a113c05f0182362c14e80d9044d088602f80c11b160a7406c82211b42089e25283c68443360c0f18d9b00be03046c5829d047614c4257862f085e28cc6d291cf239a36646ce80fd0ba21a5c6c69143223a1eec9a8820d9b2a11a426a41e3881a017c0608d8b053a08ec06c80bf2e5e213421684971b421e8c31481e31b1a01fc15d80cb00ae360c1068901255d08360c782211b25078e0608d8b00be08ec14e849701b210b43d186292e5e3684206884d03c6364c160820d0442360c984807d2e2d08860c892c91b3908360608d8b00ee125c216805f053a08ec06c92ae83c703046c581d300ee125c216805f053a08ec06c92af092e10b402f80c11b160a7411d80c30436205c88e87bb1b4e001c99340c3831e1dfa060c05f01b2030414c82bf056e36846c680c31b36126c1068d97085a078c6c488c3152a017c06082bf1b42030c6cd820d1b2e10ac3f7420d8186366c06082bf1b420324106962d0c96365420582351b31083602f80c31b36367c122843715e5078e01e824100d6))) (q (q (ReplayFast.packedGroup 6 0x44f46cb405f804a02d405f80ed27f6366c6d084970cae365a002c0c1000a362c02f80c3ae72015c6c18025019a02d411990ef1b1209041218d8f1b3e03b4074864b1b36361c9a38d9680bf00146c580c100ae360c02f813f1b22361c188928680bf015c6c180c305fe030c14387c3105e1eec43280c1000a362c02f814d1b1e04a418c8321044e365c0958d89039e36340ef90af192a0d620e7c025019a5c82095c025283e02d405880af004634c40eb820b1b2a19644924129804a030c02b8d830312361406080051b16017c0a68d8f019a02d405f81291b1a49ccbb3412983864f9a061c0c1000a362c02f80571b0600940669125000600f48988d8905fa0ada02fc0571b06009406680b5004602fc698807700f201d40508001001236346cc8d8500ce077c3dd90af20a21f943588551025630ecb109298800b030402b8d8300be1f044018d91000a0e1c1cd8d870017060c8ae4005817e00146c481cf004a033405a80c10186017c3dd911d04360bf400582091b1e49cc6c6821d00ae360c10693e7257a06246c2400b80ae360c0028d89039e030c02f87bb223a086c6c880c1004a033409f81291b0e22cc1cd800a80bf00146c481cf007a030c06080571b06009406680b700ce04fc6c88d87283e03a411a82911b1e36546cb822720e218a4a6894191291001606180571b060094058802304fe04fc6c3941f04f61eec11a8d95000a205c87e886f00be01dc03c8d8d2daa366202fc02500ae360c09f8d87283e0334a568d9d0a32365c216921d05210016061802500ae360c13f813f1b0e507c13d87bb046a36540298005110203a46c780c11b220e6c066821d043618a417e8129119e017c6cf8d97146a10c4a618da0800b08d46ca8025016202bc01181cd000a00d414883cb1b2d09ee06080571b0609fc6c8813f1b0e0e6c0618025019a34c488e800b116604a40c48191043643dc6c28d9d039a36348578e3302ba09ec952957c801701dc03a800b1b1a361425f821a84ff030c01280cd0412363c16883870f7e030c01280cd00ce0a1c000827e85a308246c780c30182015c6c18025016a02fc106827f0322060c6ce8d87283e089c6cb972f25223682143c02500ae360c0c18d87283e06446ce80cd00de10b46b5427f8412363c02b951d1b05083602b8d83004a033403b8075014236346c284bf2209082606180c100ae360c01280cd01d2361c0c191051b220bf41cc814d00ee01d4b9a414d80ae360c01280e91b0e060c066951a8187030402b8d83004a033411d823f0472363c6cf8d891b2203b407483991b36361c09f8183018622cc3dd814d0006442a061c0571b0600940748d87030604fc03b80752e6e030a0a6c025019a02dc05880af004634c4afd80691b2a10b430d80531b2e49ac3a3907107960cecab488fe8183015c6c18025019a02dc6c9818f0412363c07680e91b36361c09f80c11b160c04a89823f2a12367c0a68d88818308246c780c11b2607868768d89007a009402b8d8301d2361c09f80ed1b36063c06691892ca607846c6976122be4ada104c0c10412090411d827f1b12075c6c54209804a033402b8d831b26063c104914922c644dc1068d8b06020a1c00793f0841b0304106803d1b120ade0eb8025016a08b2106c0c100ae360c6c9818f004a033410488b30f7609446ca80b5004602fc892976d1b0e507c70b820d1b11094601f8250841303046c980571b06009405a80b1004601dc03c8001001636346cc82091b120764b1a8d9504fe09443dd911d050e385c6c542878602086a13fc025016a08ec1168d8a84a300940668023017e08d4033941f06d1082606080571b06364c12082091b160c044a24209af5e030602b8d831b26063c01280cd0162008c17e80c11b16094403b8079001236346cc81df04fe3654b1a8d890412366ca0f80ed1b0e363c09f82868413008c03b8d8d03be01e46cc8025016258d46c4800900020bf402b8d83097a08246c780ef041a1eec3f293f0841b090401280cd016e01acba9820c850f04ac881966884ff0944004800105fa015c6c1818f004a033413f8d8f01da03a46cd8d87086604fca31806884ff094403a8d8500f2366403b8d8d00120bf402b8d83004a09fca0f8d870712466a13fc025019a09fc43282b70f8620bc1438d9f048a0b4412d8824850f077c01280b528ce1f5c14342b7804a02d411a93510482367ca338d891eae0a1a13fc433004a02dc69887bb11024d446cf94671b2218fc398830d0e0654dc2ac845507b1094602b8d83031e009406680b5116645243dd87fd228e09fc10482511b1e365411a93510482367c6c48f5728ae0a1e6cb8629124909fe02b8d83031e00946cd941f01da361c6c7838922b9094602b8d83031e009406688b30f7602dc05880af004634c425e82091b1e03bc6c8830d062e082c6c4803d04825d4c8fc820d9b2e10dc551420b83ae4fca104c02501d21082060c2fd00ae360c6c9818f004a033405b80c12a26542411f823b1b12367c6c780ed1b36053606188b3229244c43dd91630006003cafd806904463654216862920e2365a061c02501da366c02b8d83019a01dc0048d8d025624cc84a8d950f8257ea060c02500ae360c09f8d870416364c0c780cd004602fc39990572f0e0cbc6c286290e0241442bc80c10a324402060c02501d2) (ReplayFast.packedGroup 6 0x22e441d85f48cb71aa40fa88b5106617d6b7386088b7b178c36d8e590d39165e10486fd2c8d15461aa8ebf273623d447085bd10b6562a298c92d273509462b690ea81df15b43858fa280b70944388876100b60b040d387870aa2165c2fa834b02fa040403e80ef0a62176461c848e8a631c3c38887612a7e12fc24840efa592094438786f10dea1c34388876100b614c42a885f5069605f416081a70f0e165c03e84bb0802196c2ec84d325be45ec07781a7073257d4a1b8127104a276cae0465b8202069c72742518582069c3c3825107091956a958cb107ce3332128c2c1034e1e1c2a885970bea0d2c0be81012b2a016c298825125924aa4a1383190a3236c2128c2c1034e1e1c2a885970bea0d2c0be81012b2a166c2ab855500b614c40a1807d09761ae42c392c92552190c63682e505de02c433381131872289426980ef2bea0e843b686ad069e09446928bdd18e2474c46942518d5a1de447c88fb116a20cc45886550cb615bc32c85c115e6094462095811741196e5d78b5d12fe338232cc56f254d195665c8cdb16223454b4c8b6c81630484287938280b71e1c2fa858700b602c433386b9146e1f4c51e40b181620d2c2a885871dfa1f543cc86b125ea1d1c1de405ba5921e1c16084bb00b6016439792cc8beb0b040d392908b43060c0db4597ace60e022a8c5790afe351a298c787034e0b04842807d070259cc48a857922e114be32296428a571ca42d386d30f1114063cb83b7076a57a43c544218842109c57d44bf80a2408c203446d81aa00e49b192028883020c12f8970887b0af49744431830624a2215c02f006633248c98406884f2bbc21083e515e110864c38aee88374a343c6409f90ce1ef4209809f00d1105e1a8835f18ed105624f941488230a4424b94e8881b05e4024817687a3013c025817a879308ec14e9124878f1ac481a43a58d420a5425a94be87071684ac443698d5e437a127c6ef049d0d860198259057611fa190c5fb04110c5e45a883327961822181c1f105d2454a180c3fb138d0bfe370905c85a70d340bb42d18bea107c32d42b7aa9a248c6834287810212cca1e40bf817e37f46f0825d1be909fe773813d1cfd09ee0d0905084e3559c34e42518d5e4dec5a842358d6a1892113c6b92c390876845930c843703748a7420d91960d7c0a193a311e9082e33a860e8413112c97d41e3806a13b40f0c3f32bd5077e6848cf119ed073e2c1809107f6123a0a6c6b7288904ae37f86f7064d04a624c8193116503f6160944081830d2c1dc40078932035422d854502961fec3fb887b0f9a10f40038086817f02fc7ec82611f1d02fe132825f1f0902ae3ae95a88153067cadb405f81be4c2a02bc04d2b2500de36b84b50d41009607282732875008e22386af269d001623a945e8007008c17e80c11b16015c6c18003004a00148768d891d365e6a002c02305fa03046c5805f000600946c780ef05420a6c0028da11b1a365c29890412ea2199c32a94d71b31008e0608d8b00ae360c02f8d87027e000c01280cd004602fc01b8d8f01de0a8414d829f000a36846c68d931b2e14c40ef842f2d06030c3dd92751b0900de0608d8b0006015c6c180250156364c01b8d8d1d3636240eb852a806f02ac6c980c11b1602a402b8d8300be361c09f8025019a008c05f81df0186361491d8037007a362413781fe815700940768d9b0182362c05480571b06017c6c3813f000602ac05380cd055a488c6d080670f764cc449a40c3a15e41442bc8c3a8183364402b8d8300be361c09f8025019a03046c4803d00060aa46c9829d1b1e0e641518d8d0152008c05f82db04e2030c46782fd24763614a66905081870094001829d1b1e0aa46c983990556368405f80c32aa248d419a87852a8d030e02b8d8300be361c09f8025019a03046c491d90f761f9400180a7084d030600182a91b260a746c783990546078c6c640a9800602a46c5829d05520a8c11c8d8f1b2636346c48d910732078a054c05f1b0e000c0558025015e02fc0548d93053e5e7c6c78d9b13fa0782054c0030156030a02fc003004a03a46c7829f1b260a6c6c682a11b420a746c580ab00be5da43dd405f804a03a46c780051b2e000c14f8d93053a362cba99766800b000c14f8d93053636341508da1053a362cb9c90588007009400280fd1b2e017c001812b283d017e0948d8f0476017c6c54003800a04a401280ef015236646c380fd1b2e015c6c1814d1b16000c3dd87e5223a102c314976511d502a602b8d830942127c06040039b0e05346c580571b0604fc094802501de363c054800501fa365c066806704a2000c6ca90730c520e94b3f414d8152009405a973d00ae360c09f81291b1e02a401280cd016a02fcb3487c3105e05346c68d5924e6364a0a6c7c3105e1eec43981291b1e02a400280fd1b2e0094066904120b218a46d086c51cc20e1c6c995510ede1afa02fc1291b1e001402f90608253001401280ed029a366a054c00505fa02a46c5814d00ae360c0128d9b283e03b46c388e91b1d02a617e80a900ae360c01280cd025236240a68d9b283e03b46c38d8f027e5354b34414d81fa365c095c4992e4d04a601280b501fa365c0eb8e89045d03f602b8d83004a125c25284a31b36507c060cda101fa367202fc1d7004a02d4117805f1b1e09146cf8f570c8a)) (q (ReplayFast.packedGroup 6 0x32c46208cb5174228ec53951418d6e025414a4f9f903a3e7a89fd6b7134a175c405513d8d9e4542351c5f30d921a8a89ac7170e7144c63538cbc943b0ffc50e8510a25b566c8d7512b93c613d4b1b8034a24f1c0c890c9e324b5446e2cf93ee844f092411351118e564e34acb9100a21b1b24a4551058b5a40c2881c6af20ce4e7a6ccc1171b320bda87ec74f188143de358876ca1e717cc364869d0eb6522a877d5bb02f943b6359907e9da703a47694fc988523f22875c3c107d9437e353908c9f331e741a5912a9337045c4cd4f459e8a3e642df8f96a1bb0ce41d9435b8d621a72108c2ed04220d6c18250db8e2215ec9304f7188523dc286cc5752775435624b8412a17b1ad499550a38b364402850c3512b5e410a846c74d2be536561738d94a1170d3404a90778d6e0a5a04dc09b00d141be3ca94c891531a9c45446018c024592831c50f18713e767ca86331f3941862f9905d8d923eba82cc3690dfa4e7a82bc1c32aed413e0289470a08b579c2804a27944e581c81b4ad18e2e1c64568503d8dfe1bec380866129c654d27ecc69b0d420aecb38448b8d92122a69ec6b307f2160469e46238dee188a7d8c711020a14244804fa38be2075c3104f8f88b6238a775d025202e128c80b8f63204244847754f85869a0d6266eccdd257d3b8e03e8ee29efb35bc7a9cf531eeb553c65e867b16293d4e661968716393d4625896a29e7f126c25384a120793b5612e8ddc870b101c20186b30c6106ee1bd8fe10709003676a800d0375372603980791b913c562a984b307b132765bd82cb19392de61658b789e03125422d84c7232a0222770c4ed0a213b76a4a95d69d871e54af744f589ee13d401a4ebd89361332756d30f019237d2752c5ed1ab335643f74e9d8096081274dc6a71d853a66b1295cd00cd3a5e35885fb04aa1a7274ac771147d38b603f8e2c9d2301d49234e8f853a036485089a89d1302cc06384da9cef42b4a11939e9ce71c449734e61a092413c7fb4e5f830e064475e4e5983de07c45964e5789363cfa729c78b2bd21e32727c5f3166138ce71981729c9b05cc0be85792b29019e01d80d70282019a723c2db1fd538cea6681549c6301dc14d91489beb03b426d4de193aa489cb134ddf8df61bfc32e4db78d521a9c5ae466d83e2247c33692d69b5712d4a5e466b8cd61794b444da78e5a167c5764da586ee57ba1c6c143071936863438dae971b1d343a78b8c9b3f09241a24d9da17a152a6cdc5f315dd36664198af090830d444208d309b2f0d44a814d958e32547a6c9d469213d364639583cb17e2108a6c7c43b25a136365ef8c429b171a9c6254d898d924d3a6c3c7350a7935d6ab480350bf63a0a43cc6750d4e21e2668c3551ae92bc645688570362334486a47b58cea1ed45784cd199a2170a1c6d60f07192dde1a882ed20923bbca3988d711c204ec0c380f3123a210c42d91372086598c1c5880100ee0a6c5bb80dd042e16240db4d85896a114a6c1c2c1070135d61c6918b230535ae117946705620a326b4cc4b0d4e319a6acc6cd269d3536029926c9a8f4fb49474d43819e523269cd493127534ce3a78eba9a630d44b314d2fa10e2f6a684ce53027a3af267bcd010ada3472678cf1d1e1a3c544748ea499531a0c3a44bf997f233ea64ac6990e050a9615482a51f552f9e5f38c8c987b07a476e4b4f8d26156a47ac35511e92d265a48b4e8fd7598c1a0927d0fd6450a5f8c5b528412d461af877691ff060447f480b8be6202a40ec6a71039234e0c988d295e315b490f4aef8e2251e2551c34b26cd2a5633b96c294cf01dcb504a4581a2596a51ec49b2a6d28de1a58f00946b08eca2449d5893a27524fec4572f21234621b88d0902f03b440b424f8afa093a4f0c49725950ade2dd82b685a31cbc16849db84f243624e3c19722ad26962f996a48bef17dcb3a4987819e599a4bfc0392d1d257e25493c880b30164b1449298afa24a2295c7950a5525762ba938e929f1ab497c470980e643ca0aac19d02a9150e3a7854284ef076413b46ed8e121bb24a4c4ef2b89251e178957e928b1c2c822493586e65362499c29b1d59169639985a4925b0bbc96a49298f3a4e1a1eac3cb07aa1442492c4ab2499244648889029203013c86d48ff81a206da47dc25f2cf523be0ec90ae91cb01341e684750809234e15691c691a300f412197468743067ca014395872a0e843b648cf8df235d23edc1930ee21f6a461d505202522de15e8232915315bc1f593bc90f31c144668739116e1b6c83148739ea61cf2436c1631a9914063cb850090d31c7cb0548538e463df4a728631057e385a370c7390e6e1b84a5048519eea1d1c7af484f836253ba426c57d24c120be35b932a905b044c9e8482b8bd64eaa414c34d012a56e414b481d8ae2484a40dc70f13c1205e25784da902b204c06585b32d19204e2d886cf1fc12046ae2844f0196203e2d7958890171b249a786a30d6220923fdc7070e1232ba3fcc70d0e4a5a8c38147ef8d421a6c3f4c2bb0dad1f5628784be8f8701dc8b547bf80a24c4a3dcc0e903951eb6b7d93288f57014428790a702451e8e194832b057a434a3cccf4b027e3b2a3c2c6170d051406280878c8eff1c6439c47798d5a21423b5c1f10d7d1da63a782ed10291b162d686c389de4e7a360c49709911afe38588d10eae) (ReplayFast.packedGroup 6 0x8bc158828ea51f1c5c694528d962215b45835289816a4bb258dcb1b15e619c46604b1b8cf619bc58d4ca5994a3dd46c3870f0cce17acb5581fd00421ad4ae884e723a132967ba85eb0e621c3c010928926de43946c384e7073a014c8e8439d8e1e0084333861f0ece32921c9c39307394a267ba85eb0042199c9bf8d87250f0fdc57782ef09d942ae8558b0689db17ac1ff84ec8c4f189c93ac6672ba21c3c010861f0dfa1bdc65252738e1e17b4aae4271a8ce09c2936c22f2ace281a934c74f18ad498e28287029b07067c6c1526187fe496e8d18e828c4f008433386270c420ffc8e752578b0e5822926c72d06f216a43c65247a8b60a3a922c6a72c2949062b9876c840700cc00f8202a477006c04b5239abaa434a91bc4e70a6548d62b88cf2a46706f41a5857902a248b620680972ce5203e277880ea2ff588c34f51638a3a0cba87fc34b299942ae2b6857115f13aa605980b70b71388e0e181769b631c44274870289db1c4427691d09b1b0ddc0654d2f8e020c742994cbf869a0a5265bc13f1dcd32ce1478e9d052532be19283270a4236c2656cca715fd32ae38a85670b1642aa653c57123ed32964808510993f461425d8e1098ef1d3c4d34c35823e240236ad17d27c246722cec59d089e156a369c6d50da6032a602c56f0ada332a1b7c36f019530061ef8e7697e7468c3814b9f829a39540299358973713c48fd4b7d81ca3e625aac08f08092b3609d90fe91b720f4a0447fb88a21a6a3f5c34d0eef02542c281788ed30c14661454386be41348ac87770b0e150cb3145ff90b6456a2a1c14312410c167a985430b061c140778305069631042ff8769198a0d7c64f949b11b2161c5d08ea91f8a4c040a1811316a624840bd8095196a32948468ca68ed32b3460245ff8696160c0778cbf18022e7c1af91831d523f14a4d88df0286044c2c388b102ee24840d581c719664efc65b43058a86160c0778417197a327c46b88d51066210c41e8c4118061c64176966306820c1c1828143054617fc1bf949b094e2e8463a96d30f6645fc06e8e228bff1c645d18c772a3e5ae4b69811316aa06ac16945978f3a071c0604543998632c46208bf3197a2df42a185971a5e50ac33b835f05da1c5486289a128ea235c46a8117108620f43f594088b2f15e45f987fb06be1c548c18ed12936235c46a8587108620f44659695028609242ae84df0ed217942cb8a9522c2236ca0445978b2e2e6a2a1cc4117e62df41768cbd0e2a1fec87e8543196a13842b485fe96fb32f46208bf3159b2df454a8acc97e703bc66246038ae23b6a2a1c0ef18061c6439b8bf31882150c1af8cc48a8732c417687190ff603bc6628eb3196a1cdc46b888f12b215a42a186031db52fce46b8899111e43f46578cb30ad2138449d89591d7630d408983df17e632862c29162993f1cdc8c18719180930d646c88d70ff643f465288bf194232ac8468c9e97e732b465e4bdf8d961b34065441797be105c5f94431807a10c220bcbdf082e30d25efcd8d06a22f7c6025093a652424a914c7112c09489e27391fa81df03bc29b8f53197a3104661873d11ae20cc5d0891f15e545ae0888301006944c639486c90f213296898916b194948962da80ca9ca71e5c1cf8e529c0b4894702845b08ae3802702d00708c63812912ce0720361174804522386e25bfc8e350efa1de05ea90fc0c12c360ef290ed0512ce5486e89d891b242b07a4909c11322b5434686884049d870ddc76151438896450a6cbc2e91b2d456e7fd915b211545061a691408153106c054878ca41f068c299520ba48a0a3a904d5972ca12a9e1328aa6a40748040df80cb01ce4d2a7d8c19f27b51daeb7b876a93c7278c7d84ee193c63b82716c9e31c593b8e4f18ee2a08b278c82244f593c613d276ec9e31db935d64f18d749203278c4804e5393c6394a408c9e310210e864f183a0902b278c40a450193c61402058c9e301610a1e4f182868857278c215520193c652ba403c9e3100d47ee4f1953ca273278c89c405793c6015a8f8c9e327e547be4f19634824b278c09251eb93c64cf207ec9e301f9078e4f181e2a3bb278cb8651d993c65bd28e9c9e32a5947464f19586a39f278c9c94e6f93c639ba8e6c9e32d81472e4f1968c9933278c64c51c993c657d28e3c9e32bcd470e4f195e89293278c4a451b593c6564a8d7c9e32b3946b64f1953ea347278cab44a1993c6286272ec9e31cb9466e4f19224a333278ca1f519593c6500a738c9e31ce1464e4f19370837f278c0df518d93c64db2842c9e32109462e4f19240a2e7278c91c40cb93c6032a01ac9e3006913b64f184eca2db17e4a52516b8d4e329a656c6a916a532862b4857119411bb62d686ec94774e2c88d40ef94761b1407746ed869645442bc8fed0d1a3bf2302c9e31c4a04947cc40ef995a43f46588ca7226214e465c8a7301de2e82300c6b7213917fe30085ff0c0a1bb2656ca3b0d8a32b28b4c38b04920b0c4f85035908634c482181430492165a656ccb1197a43f481a8cad194e330c32a913122cb459436e92aaa06b43f46538cc3124644c42b892aa917716b48c248a98d6e40d207bc57107d622a436d86dd117603da768c81d1da1459e2929670a2c70d3404a89eb02f610ec988515d8be657828a9c34b0b0a58f28a2c6af2d79450e3578d889477)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x160493d4c378d522db2345c5fb0d152fd636c86e096932d241f48bf697c32f841af8357186d2f865f0835517e9417e860848e8d174484345807f26e1348e064905e99231c049af4c87990e348a632c5f906c30d849fd4c2398ca32441a88c228d17448434a868b0176423a643c6a719cd2fde6438bf706aa0d5c5f154198d5e4bec15d869aa82b29f43538a8ea807108ca61840b019245faa00c6cf0f1d4ff639586cf2a6131663a6874f18b1483e37d8701034e483a847c5f926e2423c36b53fb88924bea9a1c44f26854fde3ae83b12ce54fce3a78c68a7e336dc5b886ab19c14fbe52b86a9151d4fb6357937ea7cf27049e852e780f6020405780bd25cd4f86357940522414f6e90b8df4900f1cbc4038664a7ab18f45984e3588ea1a641494d099a12050409f8e34a7a317cc5cd4f67966219825cdcf67173600d27f8c433085a3fc29e5c4870816241a9e4c031080d4f0e58884c315f94ef604684daa77712ac26d53a38b061614200538b8d5e4e2a9c7d38f15153bfeb29852f2c393bce77f8ef2a7274adc3b4538f898629f29c5c581091d15ee2bd909aa70f53048fc80cf1c0d40669c3862d0c5e40629c3cfb90c563f0a9c1cfb9085a3ef29bfc0370d394dd6226869a85770aec12c53718d3a1a7c0409120a6db014420353678802230a235c46b2b853e5e7ca842d1f2d4d867bc8de704c23eaa7e4cfe908523f9a7e3cfc9086610b47e34fc99f923f32513c03b0072000a483c907144d3bfe21984291dfd4cde0769336a6a34d4421b843320194ade95b93609187230ca8294d2a6c340842169016a6bf1bfc1ee49d98cfa27629aec4c319cd45560649154a6b3563c19553559f2e08e47de5351a04210d48045333877a0edc9ea82b326654d1e2bc881a8c6318c4aa5525ba39e496a9a2c3ff024243629a0c72d223531fe63c83eb18fd412e3538eda89bb558c26e904aa67f2eec49d8bc4994324ec4ac811319414cf603f807b05294cc608981e925f934162b7873899e733cca8a85691a094ca65b3930d16114c9e2b88ce8a6432c942b68b26a63315bc6224b8f971615b45c741278d66049cb495313869a0254283531184925a52985c1f122754c262f58aeea5fb3fec97cd08b1da64502926c121023e473a912c23b1fc92c8672a91b502992a965528ae703de2c8282bc5b724493f8e355857107ca39823bfc56f0efd3ad65f88eb49a5f1bec6974e238696388a75ec34920ad03860708ebc91f7033c47d42ff8db20bfa215c02b0855243e04c890e82eb12640ba41b981be06e25f8c72b17e137263ca924c89d701d46e441e189d60782283c56d1fc502c628380b0874b0e9434e43c981b20f22181c6770605395e2b687388187067c06148a38542395a429c18d1145204633e88528ea313bc4084411885a1042213c455084d0bfe3a882fe88830b0c220446d88b611b2215c01d0855243e051890e80bf061c02f4175830e05d2003c18d000d4bde21b96d09f67038c7d951ab8e1646aa0dcc187037125563a78954a5eb1ab4aba40178d62005a874d0e90e114a7620f89c499a7334c94e52f1837e05da932c70324ca1424af652ed984215b460b52e999f615b468b52e789b61222971c08d09c54b86609856d183d33cea8a8cf2a5bf375c2da91c6a5b3071c2bf95c9020259ca96bcc6b0cd2319a650c3df19414b562b68b0ea59b56c45605233816648ca965c75b0ebe0a3a318c5690c614b2625380ac85c70a0417152c7873a41245c152bf873a309c3348c2ca46b0e74613867715a5488625684af037540f61738bec99db2a4452f835714d930960d281a30f192fae38c871718492d065a08bea99b31bd481e456ba442332c2b58cec989b31442b88c48980b301491a8cd8976b2d7c2b78b6e975350cc5da85711751304663e83511899302695f8c090ae2304295fc56f0ada301a7b7c80f09de55bc7b747db894e1f6a567c39d159e304a69ec3f91a792d3e2b986f7169d0c1639a83049ce71adc73952bd92465552913c711244d4ade21b842f20254abe62f856f189140be0f4902e909b1c3c359884ca2cb07b45794e619cc24592817c9611805398637184fa84374124470885b1cc2129c8179549030e086a4d0c71905ce045c4d052a992364ebc09d902ea54f1cd433a8304a54b04eca3952638e1e18549314b4f8dfa167c5a7911aa5430d3440d529bac3a4b4436784528563519c1585201a39207241a483b88217042c19451918096013c0be4ec3a7862b12293d0890a4e0cba1cec39d279d24b65838531a3ee2932276c5ad0aea44021cecb1b0a621cb47ba870f004217acaae8ec309ce24b41ce83f709d90e762f5866726fe187cb57839c9d8b0fe4b7c4ec3804214c493a9201022e585c762941b0ae21e542958ec3249a248c4cd9191189549d6583867b19614806526867b14e546462d18795216346b49004ee18b5a4d0269ec5830cce1acc69e9693023e49d2652c1131dc1259e2bf879d216114c665285350a6118c62b88cd48a6314c4338863119fa34a438a867117b22a4c4cd8c6a8c633dd435685310cf62e847ba86670bd614c433d8cb114e6331408b871512ce1882298cb1b0c6207a429846319eea199c31886b30d4a4f3c57e8b1f160e15c48c852998cce253a94bc6671b5d32966528b1a8a632b1458f853115c54a4630a8edc8563) (q (ReplayFast.packedGroup 6 0x1c3c4b381c485db1cd42c78b570c821ad41a685ed0ef20e941298daf1dfe0bb419a84d30d0e51cca6593a706fa3b4c17094c71d52105c5f3938304723d12176d29716ae163c35a834d0bda1de41d289fb1d9e28dc38c873711ae223c421825304920f7c94582ed2d2a4b140a1834f1a22364c3cb8113266606f4a5280cb0d3650ec6715333869a05cc13983b89a2334444ac8d00a517316c4ac8c528c831ad4387857f0c812d864078b6096af163c6d78eff252e1c641a693470e6e2d5c46b88330af21ad476787351f5e2d64999928b05a54cce7c5815116c328dc2bc834d16c13ebe2f687790e1e3ebc3cf4b61a6861d448e48253051d2d661d883af274d2d5e2bc86b50e1e1cd4320d09b0c8127de0e3879d06961cd4411c3392665163e39a8daf1dfe27dc39a94f30ef20f7c76792972a1e0d2c35687190e1e15e4a7a87970e6e235c4198843111e4c342c783df16ae2d645a18b5f0a06044c465814328ed163e38c873711ae20cc98688df1162210c5b0856f16f62d1c2c7806106fe5a540f587b710452d86a788b610ae25332a87c7190e6e534c46b888f29f32d944ac8b68a9e71ab438789672a1d533676d8b6ea81f503c5dd526586723e62767c7350d5a36bca7c8ecf0d0e0714932932b0f3e10f4a3952658e6a543a4fbc2db29e507166d787790d0e0ffc1fb85ed1dfe27ec356852b29e60b6cacd82e1069a53340e2808b13ee00d2767d4f90e324a5c5dd873711ae223c9328ba90e6a1de41ef85ed1b5e1c3c27d84df1d9d544ea848ebaa4cb1cd4320c3350bda36bc77f87790d5a1c3ca87834d1f121a1c8538cc905e64e9c00b959b1da60094170934b24ca52ac320934eaa1f0cd46d78eff05b64e9aa7cd2970e321ab4387896729f22eec91487370f2e543c5e688dd10e2235c43e8daf0e6a1a1c314877907be4a5c5d78bdd174215bc26184391956514c232550fa52e1c6435692290e6e235482687970e1e259c5e69509146e2f745c9950f06be578aa7cc6ad0e1e0d2c3bc83df0e324a5c39b88d7111e2564a8a87790d5a1c3c4b384f9252e1c6439b88d7111e544c1ef8ba929f1544e356870f06961de41ef8719252e1cdc46b888f12b2542451b95132a2b1e5ca7a8bc4aa2754245ee950f93f62f145c9875106fe1ae4503550996521aac5d755058dc63aeaa7cce611db62efa295c52b0d921ca46c4911b297953ce19c93a6a9e32cec9868b6ca6d31ad414b43e188960da41048255006a13d49b4939f021a0f82a77d6f11a8553b612a8e9725a21b2c2294ecf9992429c1798ece9f5f332485382f3289120261518808887b13a42f68ee90d5a1c3ca6186c9087a3ebc12a87fb021a4baaa71c68728e71ab42f69472a9b313bc7ec54d58e1e1ca427794af8b5a52baa69c1ed24ed33563828cd5292633348468cee99ab256466a8cb51fc62da2a68c4fb29263b6c68053819b5e1cd434342eda7020d1c1768b82a417519c112920aa99b095400b54cb8c86175c71d4aeb8116023c5ef87fa95cb238442d88d710862b5c572910915d54906b1d961c9b6f1e7492047eda5461fb2599c6a70d522cca558cdb71561532638a874b23061ce446b8ab1134e1a9c5544ab195621aac57d54c7ab6a3e42488c19112215316b0e8e3b04b20324a5e548da91a2d1aa51c90701dd522612a83a4a1e72db42b68b6496f32abc2b68aaa817b2de458e4021817201fc05780bb017a528c01040bf8be61b24b644021804201ec05f493f80fe01ec05780bb291102fe05f8f77127d1a8e8798f150d45530e364961ca12327eca524c9b86f236325bccb7919353ebe2f986c9134a42447d754bf8cce2694b45412787ea049a1b3d0f322621b241b354afa1e6475c8984ceb87a233aaa52c6d10d9e032aa50d05723950b8e02582e295ef2bdca935493999a1aac5b2548d8d56312aa3cc5f30d6251ce39486c9087a36242eb8664a8c7518c58a54718f2e0dccaf7480b8be61b2440596c8887b1b24b2996c70879363e1a393790492363a59dcb3b0d563032a27c7290d621b246c4944f213951a63538ccca8cb1a9c60654638d4e2bf2a30cab30d562bf257bc5670ade2bdaa2cc7370e72235c3a786e3111e13ec56e544f8a9e3f82a25ca570d5629f249ac9352869351e98187951766067c6a3543f8d921ac43fd506f8f2a1b24b63910d20de094ca1f4ff3887a269261bcc371a293fc67f88ff2a10746b4841544989de411a43fc0cb20ae0de443f544787fa1892306c7070c19511625a8788a8871bf42fc84050a215106350869b0da250d2a1fc5a906f550f634e869f0bf2114a2d9c5b32b1150ee22694018d9e1a6a66dcd150d4e336a9c7d38f14e50a4601e82908f071e0cb1f869a99c7114cb369400985f30bc6714361a2420d8401a47fba6e201fc89087fb006936c6a488db0a6fb12ec3f7443d8be61b24394882521e61a7421e937ca8671aa459d542f98ce1aa45a3542b982615c46055429989615c462952938e524a4aa11c56d18bd5086630856d18a5313e2b88c4e9a0f510c683856919e9163eb24858f12a1308e353875697cf2f9c6114f7181f2214a671cce30d562dd26d8d1211b613a3674684331ee147068e0844b0fdd507e1fa8034a0b3161c35c9058a8371cdc46b89a716f54fee0df934aa6bf0e0c06552938be64ffc412865ca183102c949869aa11f) (ReplayFast.packedGroup 6 0x22e44d58465185e396417f96b917b90bfe17f8bb50d7e2cb2232c0c3117226ac2329301175e1c544d5918311ae20cc40788b526021d2caa08d051739119606188b91356460c46b8833101e1d2c232876b1645119606188b91356460c46b8833101e1c543a58d05149d10e62b7865909860f9c2c5846528a610e2527ccdd13a22c9a4d5c9ab161e32b24d5c9ab2306235c4198a4f16ae2d6a527d18311ae20cc38a874b149e1aac6828cdd179244ec60f4a4f96d615bc5604977894e3dc2482c117062d22e645c80c30a6a2aac5848ab716322bfc56b8ac907d6293c4bb890495572ac43a5918311ae2bec54f930115892a7e5548a9f155615c49184afb95f62c142b894c8917314d445c49ab97ae30aca698b74917334440618d2516f622e44d58eb907d65ae45d84eb9ad722efa45cc8b911ba1cdcb5c8eb89a2314d4061918311ae22d46888f59260245364d58bbb07d62eba7acd18311ae20cc5ab86ab1db62d5c2b8942b261a2eda688d18311ae20cc688880f1a675ac476d8b250ae22c8a688cb6316b615c4560d3f11db50cd69808335158132b655b8b192d722b22587cb0f15f62d7e2b794c896af2eac9868c0a966722dc750493f869624fa527cab716324534564493f86720ed2407c6a916661a9c9858b228b4b34cc688458f9a9e08e46ad452b85820ee21d2d6fb07b508d603e80810abd07161a594f4818707145ac9381074a030c2f58ee9046a0fdc49f91a32611030e9c083a516b214ac35a85eb046a332485386c92d7a362450383cd278a57b41a680c3052e4814a5e40c38d924a0c1a684ef0b5a1d7414b91310aba0b8476980c28a572d649c085eb074a08d4853893f2d56071461c852b1b0e0d34a6590a70afe43bc04793c50116514471d85a517bd14ae9c085eb074a08d435a90a7187233245ac893f0e6a0d342bc8017268e203c9a182530f3e2bac9fd43a5a70207141d285eb13f64a1c3bc43a5874a1cd49c086ad0ef214ac29e44fba7862bca1d2d3810ef236bc5ac81c5252e2d7c5ac93810ef20f7c39a92970e7a235c419888f038a36bc27d8b570e1e0cf42c783a510860b6c2f594270b360b9490593a7158a568c7ac8a4f195a3402905c64b1a5d163ea148ae90b1e56045a64b5f87be13ec4d88b578e7a235c447950529a113ee1ef87310e1e1cd43aa94932a12518439e88d71066210c44784fb09be1bac9ad83a5291a2d347ac94af16ae2d7a900c1ed1f0d428e09a87a2a0bb482c1584f0181aa3c027d7c6b92c213dbe4fd877924e636da7acd42506aa0924920483f819220fa7a2c229065d3bfe37e924d2bd53b3e46b8e618e6e460c9474db787fe0fdc92d4d938b06006c09090ee9a8f160c1a583ab2ce605f408f90509a67565491d8cd49a23071c2bf834b2459338e9938d0097372e6c01a8701083e14ca66ac1c70afe4b6490e4ca78ae6428a5acc1c513f61de42f68b5907ee4982112c22526fd2fb60de963896b32af46c34b578d562dea59dc79d06e2384464f8dc924025292572c3710e5a140255ec6ad15771c3c4b343a58bda1ab43438cc9298a1b2c36694bd04b21a8219ad615157908365608e57157d07161068583038a4a5c38787350d5a27ec3bc85ed07ee0ffc19a8ae5069a2cec84e83a528e6522486080350a1e2aea59dc20d0d5a4a5c0e2833515ca4cac4fd87350f3e30346108c331806130c6558b6118392b9659d8c0d18422fb42b78d3295b31e5c914443d8ade3b6a19ac5350419089e2f694cb20b908360e28c17170630346538a60838b071419a86b5087a4cac39a8daf041a089ca71879e9577160c39593c1241248dc0868d0e887b0cd40e28735041a089c1d2c7790d6a4cac2f6879f087a430455d4227838a4a5c38c83350d6a1cdc2c18ad8838b4a5c38c8735066a2b941d287371b5e071411394790d0d0e9619a8ae50bda1ad43bc834d074a071494b8a3704a627ec38c8737044e1e5c9fe872b29412b9619a820d15ca0d349a387351f5d2b9619a8579252e1c6439b86b515b30714387909d044d10c6588856f15f90cd60e28719252e10c419a4abb8b5a1cac7b74431886236bc39a94d50d0d0cd638294610669190646b888f281d10c694b81c50e321cdc113c8d71086089a19ac73711b22c348468afc841b10c410686b50e1e0d347c492970e321cdc2bf81c50ef217b41d28967066a4a82218c20d0d6a1c3c1a68f89252e1c6439b81c51b6e4d1c00b833584921904173837d0b761cd419a8ae515b23e44a3a85dd08623d62113cb1f044e2b8a320cabb216e2ae2106c535041a1de41ef92970e321cdc46b888f11b23352106c20d0d5a1c3c4b38d46841b14d494b87190e6e235c4198779041a0f7c42181c528c25164ad18227265215c457f422786fe089cb4a420d8e1e1ab44b392970e321cdc46b88430afe19042748b99172634c410681432c8a2f72320c77907be4a5c38c873711ae223c2c7d509175e2eec2b88e6085db160c11a924d2bfd071639a82ed038a36bc34385ed1dfe3b3c38c92970b1e532c82e873711ae20cc98686411b5e1cd43bc86870bda532c82e83ff07ee27ec2c1834d217a53b43cf803516b2533c577464196da2d745b4937b19562dea2c7c73505da07146d7868713f61ab42c18ecf252e1c3ca69858f217a190484e843c8c832d843cf458f96a6019452b41c58d5a))) (q (ReplayFast.packedGroup 6 0x4f4cb2980bf10291dae10585fd15c20aac39a876b15b20a0c932476b8bfa2b84155873515ed183e2ce860f27a61ac4b5f876a84170aac0f4820b1542274257cc0331e152a862fe8aa108b1082e1558baf03d217f4105830495ef071c2bf834b067256e41408f98905b427c416960c92af255c5e84ab7956e2e1a570c20105552b6e35794a52ddd2b5e8aa80fd1cba4ffa568d6bf2ca62692565cff720b2390a564c6c925252b0e33a8ac18bfa0c1255cc6a916512adeb5c8b3e93eb47847d789f4956354445e24aaf89d22aae1b4939f0d72556a554d27728c90b7e174903c84171a9c1f382df04152a8e3a593f2953f1e546e4872d294a1e24a5c85a71b192a562f991d094cb1a9c1f586d88dc314fc2eb46db8492509236cc7050dc21b6c36c9480949303745664a2d8e96233243cc6a710f1255eb5c8b6e90f321e41f38bf491832dec8b08c32917316745e9481597721dac43942d78d5a0b5a3edc5f322891b1e2fc943a8d471c44847460583c245aa058c11f016114062bf92f089db0ab43ed443d81be41d21b9c72b09d90d0e11a912a85ff08ec74742d781923a92155c2ff055638441a182b5193e0d2c1b986b105ae47340de919300fe0a5216bc2d71c220ad48c2970120ad0dce17f82ab0686384439a82b506e21cb41a582dd28d647a4072850106e633546a3853c86e70bfc45d82aa86870bfc1558e110d920bfc06182ab06e21e5c5518e11018206f439a868100425292155c2ff05561b2417f8343087a0dcc15582d706ea25cca52437385fe0d2c1a18983087a0aac1ba8373102a52921b9c3730c090aae17f8343087a28b43cb82ab06ea522c3588f812d4e4722155c2ff0f2e030c3518343087a22e4516943107320dcc1ba87350d0222dc4b98f9b1f823d8c8e48493204e0aac12d876f0d62255c2599173096e1a7c810963304e6037c3638e0b1182010c72249578926409c155876f204a174c0c385d7095258cc8108a330d8e037c4ab4a2d91720bfc21e83430696260c40a91c7120b1e5c9fe48158696070c51b808b0ece5a74405c17d02025652302c5790d6228dc84e94850dde20522d2c6f913d110f61a1873505fe1e5c49f82d71bae1b244b996a929490d0e1a1880b01860bfc35187350d9210f42d28339149110f64058a2d05fd0d0e06182ff0d4615e4919880b0e6a1b3c3648a2d069e5bfc3c392230c0a0d0c19c890486874fc4568843d066a1cdca8f88d70226210c7118ab30286196c1a18ae08c0b0ce43024a2d8e6a1b441a58797127e0b740e18339076d202e45c80c305fe1a8c39a8dd706e6169451683391016292606193f10e6a1a044828d7115ee2b4439c480b8be6202cb6496b32c7d28b617f89ab8e563f822d2c37519aa0ce45be85a4920b1a04599443d887a1d3c55c48b985fe1e5c941443da59a10f2351c7970e6a0e7456394bf0e521b242f996530f161a8c34e87612d75203ea3d8b888b3b1a9c5d7458f8e224f02232d6b9156510f689a8ac2866b0b9c1748aca85ff0bfc0618f7485ff10f417f833508b25ac458f44598d4e33a221ec2ff0186349217fc33501860bfc5508459087a22e457e4459866a0bfc2c78c61152a2c4217fc0c319c216742b784650b06460c46f88b111ae2264419833505fe0d240618c67213e3b6c089880f1a164efc65581ab08b205dc0a1854a901f1ac49958f8b16c116762c780c31a2911962c787150e960cd40618465154216744078e57155116760618aa10e2a1d2c682874b2306235c527904b2dee2c0a232c2ff0b1e030c68a8ce10d62460c46b888f145a33e42328b611a15163e17f831701860cd44d58aa10e2a0bfc2c7880f0b3a2b6c4cd8a488b3b460c46b8a9503e22414532458faab21bcc3588a372306236446b874b149e163c16a859d1555163eaac86b12306235c42183490e6a165c932828f069e163c12492c515b926ae19a82ff01861ac4aac8a370de62a7c16a859d0ad626aa2cec9150afe16749af4a9faab21ac48c188d710860d2439a859724ca0a3c1a7858f04922a7a555c7052d6242345804aa9988e2a5457c4a4f8ae2293a550c6a71172518a54fd2c515c1293e353923093571c543a58739282a47dc67c48b9952a312a407cc45152a2bd23bfc71918310cd619a8bdc862f1c4418b433581861cd49ec8baf0efe0cd48c188df1162237443888d710fa22d45e6843917411dfe19a8baf0a6a1c543bf458f8e6a3e642cb83110d12163a3bfced117751afe3588b6088cb3e94655845712b10cd60618bd2862f1ac42bd42ff81860bfc19a831708ca30bc1ce96b92d622ada232cbdd062f0cd417f839d08ca1afc980831715522a545a14317818614d41ce9301062e2d7c557431781864fc41ce918311ae22d40f883170c1e044c1ef89388d7f0cd417f8baf158a2ca41ce918311ae22d4aa08ba088731a9c335843888cb0bfc1ce918311ae1d2c19a80c308ca4c0435f8ab1153d1afe1ce930127e234ca232c465073a1afc555476b975a0fac5dc46bfa306235c45a914c88cb0e7438a8b231da22c9219ac0c31a4a0bfc1ce80c30e961c548c188d710662dc49f88bd30e720cd45879581255d0cd60618535073a460c46b883315f64fc476d8c4d2b022eac2b88bb685ff030c7ba88b901861c144d582ff156232b43a5918311ae0cd43a58aaf15521dfc55042ff8186) (q (ReplayFast.packedGroup 6 0x39525dec7931e212ee622592f4976b1acc2f687790896510255bc4ef0e1e17b455b4bad87be253a5d5c8171ae92b961a58ae4973b13a4388924b26692e1e029803496fb468c9314b7b8bda0da25bcc6111dfd2dbe0eb827096c3187c31080531db92d7e2c2925e96b70fd41fe91a296af0ffc28283f717e52d0e3428ea0967f1c1c9224b339a362c2e2b68cfe96072ccc581856916152cce2b3953a965b548c5e64b27991a15b46414b2585962ca255fc5fd19ba15b459281ef157d2c965bc81f1264107d60fa9129156507d60f781f515892c8e82f84d2957f07d455f46a98d522aca521c7270e1a48e41924a4194862902528c51725a5290652081f114a12c6617895da962704dc0cd95d527692c3e2c18121209e57aa224cd1f0ada340a1eec5f3083e11241f983dc960b0fa45d24afb889227aa57bcbcf0ada2ef256dcc850ada323a56bc74b24d1121e5128487277a42b255bc44b1fb12ac668d935d19852ab6357939f08961422521c1f514852a96ad38b12952f2f442b68bbe951317f45524a8597be4ffa4f1c2550b51255eb6386a10d960f62485c019005a101caef48c188fe00d2411c4ef1801205e35783f308925c2a3b9c40726da5492351c833108620b2303c58501223bd22fbc095069a16147fd8af702f10c8605f85f70b3a0d3404a83210d5e16142fe86070bba1734351906b1bd2504c9cf90ee8c0f02541a685852b721c443d486068bef0c8429a83210bfa0c149d485f68c6b09548a0460f97be008a303c58509221f549a545f78cea1cf446b888f0bee2ac41f4865b16c917de39e88d7111e53e4b5c940e8a134df434d4321817e1cd42fe83210a124f642fb92348a1314241904337889200d2190c0bf0d5e1cd42fe833706420d349db859d1bd22be4344853d1ade4cac273879f20761cac84480348bcb504c877459d812a0d34357858525f245048458ffb02f2094c12a930f02020b84a4c94ab09210c866c387110b3a5244274903b2c8e4e7c0a983610642146ca2d459d817e1cd439e88d7106616742fe8201066e1a246b88f9b1d7633742b385e48bef25849988e3e8bcb2ab45e2459d8d52167455c45a98af255bc1a1457b869601f49fb8982875b13bc73b40bf958602fa0d4c34b0b0a1abc3cb8f0515b206a472983ac8a1319dc39a85fd27b248d48b08ab2890f1abc0648447049e45fa1d6c1bd03860eb4357834b20ca2b5c1da43ad8d5e16141a5879720ca3c1456d90448353242c0d4424f8d5e111c257970a83531abc1a58797076e41942d440bf817e093c38881a90d6e15ec05f8585049e1c440d486b7012a0d2c39e88d7116a0eb40de81c3090e0f7ca02927b263a27c4845825303d2032c3058a05088e178c257869a890f0eb405f81a913d639542549252875b02fc2c2824f0e2206a43008095069649447fd8b052ce6047cacb848707e6142401a882f2242095474b89f122824bec25a88170bbe0eb44f181db0bb231b484c8eea890f093c05f81a91ff6047c1a58b0524a227ac72a8449006a095474b881713e106a60d481c3038e06f457d824f0e2202fc2c2834b0e6a17f4485848707e60c142f286af24f60ebc27385f70c0e17cc3978d9b10463f649fc847502f5181e33f9403256d17de357858520fa11f41109253273e43bc06484af005e096434f45e5890e143c1274487817e093c31a80bf0352071c0e1824f0b0a059c357938b0922111c26d420b8956494a0d4c73503522bec10541a9817e2bec12787110696161439e88d7108620cc45a88d50bfa1abc273873503520f7c24385e30bca17dc3978d9b1fb2533c22584750a1e43ba2fbc58506961abc33f85a70a1e138c0bb88e50286565c34d8d090d722a5c54487731509169e35791c0890f17f43038ab9285e50cc460835f105906a605f8afb049e1c441a5858524f617f418286af09ce2c1492887350c6a044c08f912106c2169c87090ad0922121c4ab815f088e183c39785f728ba032c9b886b9118e1f4c1a785870352148419c88c28c1f19fc9e545a79d12183c0af85a68c1f16141a581792166183a4abcab70e32255a582c1212a49255e9ef8ab712ae506c6ca8567178d2c06143944495f7093c05f879706961a8a554c5850d6e52141a5879720ca41ac04a8ffb2ce6040457d8aa907712beeaca83690f0e4e7a57bc101187116a61ba85a9011a2b6c91145a98b0a0d2c2d484e295533c143c6878b03420ad48b990510aae1232550c6811add27de57c8900849f1cd4127853c9253023487f936d1449208e357844b06d208245ef8e2d19321fbc881855f02b2281240ac6af08960da440a8bdf0fdd20562c2844b02a2157a3b5cbc11775183e357895f25f6506434d8257095e2f7c36b45a9ace6040461c85a7944a4142267c5bf19b9093e05f8585038e183c2d38095049e59cc26781a10ed633522d3c9150f3a16141a586af24f61bbc26785a70b52205404684d121c2572496c8c38902b488ca528dd6899f24547128929099e472a307c0bf0e6a17f430789f68ed7071c2c280952ce6068435b891523b2155c4f885970572420a307c79d0d123c442fac3391add1676a19930b1565082e3ce834b038e208a05fc5fd15c2082c05f86b115b102fe39e88d710660aac0f480bf116a2aa42fa40bf84161cf446b88b5055607a43b585fd15c21cd42ce860f1752) (ReplayFast.packedGroup 6 0x8f611e8b328cef450433b82490226456c0bd902b10ad19de84f883122b20ba41a691412116092416183471e8e050c0d5877689eb31542b68c62871b13d4ab08034847b2c9c1ce823d198e0f841908cf2847b0e741c68c090cee30140618ba903d22dcc89d920721560d44418823d11b519de1c6867721550e361ce83e1071a0c8497092e924e22b2c62f903511f10e361f0839d22864b5cb758321071a0d4497046a383561a8a5accb5921e513de0a984f72c8d2d664d88bbd16b12eb666485f096e72dcc6278c4696e715b498c49e38d620d3414b9281011e278a5acc34d0aca2c9ca108b590ada347458b8bcc96b30d345dd8b171a012bee67c856d1a29250e04883fd091d20d61fe91ae85f74d6c17d82eb10b6501c8cf8141030a20d42b6894286eb0dd4b54460fa34647ca1f0c34d07c23fec3bb81010c1d28162c2814d2316156a1f0c70f07c217b43078105140a047c392853c8c1f183c2f68eed13f6397431a80348c1f0fd457d43e1940a2d641a68585012a05ec0ca89fb140a17b4776870f24f60164307879f07c243bc9fc810f208d28164fd85850e1e0d3493d8059012a1ad47c485cf002e281412981be8c1f0d342c2809502f627ec38785ed0c1e043c0868ed68e7f1cfc3814b59812a161435a80330062007c1fa8b2127ea2c8a307c0591cba4be202cc5850e1e180404a834d0d6a17b493d89fb0c1e3b14b5580592b724c740e181bd13e2094c0658447140a323471d460f8bda3bb44fd834d0c1e3fec3bb810116b245043bc8255283d2d664fd861b15f63972307c5850d6a1c3c98e81c3037a422c4f8861b04a627ac89c8e5480b327ec2f680950b0a0d3435a870f1d8a5aacadc931d038606f44f889c10c1e016477b4b5383d2216c9094b2b8eba1d6c1a6808b2db230ea1c6c38d0226427c418883322b2215c8b492c4871b161404a834d1ff605ec0d5838c962f0d5404a8b1710ae20cc421909f1fde583258bd58b233a06ac16187772116050c61e4af3a6225872578c10d05e521060a18840956b1c2ca3d453b88d2134c29d840094e7035c95649c193822f7a4f3c61b08010afe32282bf28ad10562ab963e87870f0c22e84152a66021a088c6fd0dfe0442282c505080d279603b92ee80b7421403d805a917b30c405f8c2690d34b6c20c900f0c663eda429c54510a521361a48982906f070c06547af8a12156a31cc2011a9e17fe2ff8ab48c6f230c10845ff8bfe2f549618b2a8bff2c5c5ea8b72824f1cd409380c286070d2c387879716bd0bb62bf95b884230bb41088ba10cce330c1ce8305205e36ba176c21119862e8462082e905da07a47d042ed988208441818cc50c6e31d45d080ef1986279c06194e70c720d34176884d196232e4b0b873d022617fc470463996a645945d0463786063314077821119861c3c1a5879716be2d640f48ba129ce3102181c21119860c0c5d082111986460c46b88330c6e07a48be8c408c6f2e841088cc30e2a030c6208fc5022634ec658899b14e508461088a728b6f1c8c60042119742310429c82e90e1a43f465c821118ea1e6c29b8cb1022e15b4a3790c7196a1a940e242118422331417483552a06045c75c42118422310227ec56d022e2bc41aec833111e13f2108c7210f26279c5d082e90a7232e41088c0314e63a9429b8d9918e908460778bad0cfa33043338af30a7232e45d087210f2629cc38f821501de279465e8837106222f444b883d10d208441a7835d0f161e3435c85870b5a16dc31c8637196a1b9c2b385472122589c24e80cd0f5d2eb65d68eb98a6e32c25d6c0ef0f262e847318eb918ea0cc46018af314e632f441c88930a7232e42b68bad26913ae629c8cb917420ba4390879314e614dc6ccccb10ada366265ed003197a32c2752c33115c93a3e3c990bc997b560485e8b52860703bc6628715197a2e84620830315e539de0f482aa89fb0bdc37584fc924f07a44934bf597ea324a621c7010df23d125d1cba322fa310a72ec1fd03f600d272cd1af027129ae54e835f14d52d2e3819089021a47ba037c0d700dd193e15f967d0c9e19141868cd895cf01e424e9148951333740d88a8915ce2e5c0f68b4a9a6719f4b554b6396c647b45db465faca6197a5dac4351a651ba622589eb176916f637486db0b791f3e96882d72869171e36095430f9d0a2e0259455278e0a2c2e34e5784de0802722c0b501660dea138c8d711aa226482689f481a7034c7184225a8ce08941384e25889627ac2434e23820a504a360c49508ae45da212c4250d81380e3f2886509463b241c74d8d807e01a4b6b80d71e9d33ae1448cea94a736347018a529c1706640cd90309c070b2c52b4d8d859629ba6b8c25305290a0e14182da9a6710bc7b44d1f819248125e3c17d178e05ea688c7b9018a465a682c01b2791340e1ed845299ff3f449294cd5856625f2656c8b72c8625f2647ce0308523802646c4af0dad32161fc9692989b3ee42518fbe988b0e744634c33a73246941494c018cfa1d225facb1505962dc2151c4f1138a14cc25985b883a7074c15187c297e70a547698296979f563cab3897c97931ccc8d190a3006917c635a85f103f61892454c57711512f065e093be978f06543dc4bc1a19e24ea58cc73316312d5e396870f0c222d5a5dec70d17790bb61fc82ec8217042c38145f78bee)))) (q (q (ReplayFast.packedGroup 6 0xb3e0758fbd1f860a847df849b019a01ccb8e94ac84ef03ac2198fbc840714640c1d38301d703346aa80ed01ce03ac7d68de71e9601cc01c86bf059e04cc0348d431ef2142451a81831f7226b4101861b04ee1f243448fab0a760a6c7dd849d2225060e0c18fc301da3eb40738de70d7e0b3c6a18a3501d63d2c28481331ef2355428c85990c861e847df8fb70a42147c2058687077e0f5c7658fbb0a6e117424f8e23087e399c7258876859f1afc0c18fc301d63d2c0738de701da3eb425e80cd015e35543dd87bd22be21743e482110a120b3c73385c91f7e18241c28fb7086a3f0432187a108160efc7dd845d0c9b127c21f43858a1e41cc1e5859900a2194c32683850a2a19da304c0391f7226b4626842f0a1e01440698fc11f5618244f3861b08aa24bc12d80888b9300e42e485191f7226b421780511f82134c22a880d01123de412d825f0c3624bc7d546f38d2e3eaa167c7c110061ef43e487bb1aa6355c7368e292d2e06dc0da88fb0ade0b1c7d5869724560b3c7dd46df8d2e3eea35fc21101d63d2c3cc81411cce111629080ff042f418c4d6418381ce379c01c80eb019a111410b8fbf0d7e26b40c18069094b14743cc41838d7e3ee425282171f7e03b47d682a101ce379c03980eb1e9603343dd81831166060478b46bf842e13d628c8fbe842f11140768fad05421ae40738de7007201cc0758f4b019a129c0c38e9f222622cc8a3915f0f921ff427a89ad0dbe449410b8e671cda0b2c0da421781d63d2c0c380e71bce01cc25380cd01da3eb415084451f6e3a7c8af86b9228e13d44d686df0d7e02bc6aa804f0a423b2c28a851f042e4224078803507a63eec9a6825b21c91b7e075863d8a421e6227ac9870f3214844348fb883071ef43e487bb088a3edc0768fad0542039c6f3803900e603ac7a580cd09ea22cc0c18ecb010e11747dd855702a913d607680e71bce03ac7a584f50f7a1f2405b80b3016a02bc6aa84a509423ee47dd83d32952155c22a91ad1c523aa420590991cce14944d2863d0cef041448044f58cee1ef2101c053007228d430d84f50406096c0448e6d08aa399c28789e68d7f01cc88986778f923eb4304d2491ef111160758f4b088a14260c381831f7e14747654445888a3ee425280ed1f5a0a8435c80e71bce00e403980eb1e9603340598e9f2226457c3e48509224a019c3cc826d1cce04d4831450981ce379c0758f4b01da3eb40578a35274e186c02984f50062201c34144f5880a1efc22a8e291ccd11160768fad0542039c6f3803900e603ac7a580cd016e02bc6aa83cb2132146429085151f7e3b2c3cc84a7030e449410b93a701e242245c342fb9f7a4e0c21990711f6d09b67a587990282441c733420d9f464e520f7cd3f0ed9077e22586af06d22ab428487ef0de6157c257886d24f5016617d8d07251a33dca10820d0cce09b44d886af03be01643aa8b2715f63e0c1aa81ef10ae215445a8843209a16f4304426d9362112c0ef805916f64b4435c8249164e0b2c7c1835510ae23f442186df28490836a10928d04da016416589b104b62ee41068cf70daa2cb217dc9b10d8a341a136c1df164d08f616581ed0eaa235c470882710660bec13641df83be26c2106c05904b62afc66e856d16c5077e222823d0ed60e7427a805904b61d4c3aa867703be2a9438a820d2d72018496a8b628cef111411e876b073a13d435f918311ae20cc33b8b2c8c030ebc0bb44458ed618042f585651a0e1c3c27a89df0696016412d883521ca236c22291af1dbe494c8c848db80b2096c87285eb0d661c3c2b289df128646ba454c44b0f9d20d668386010bd61acc2b2870f0ed613d44ef823d0c4a049c41a476b9a0e180402c825b11521d6c3ac844b0e5e1daa454c23d017e0d2c57d88158e1e2d7a27acd0700b2096c3cb830318ca1abc22584f522064194833869b0d42432c71646018c024a3235fd2e92dee2a5a33bc0590eaa5ac4ac088a88c03180411e8afb2dee2cb2300d421060633dc11e80590c023464338918311ae20ccac08b2c8c03341c1818cf70d66016412d823d0ada33f43db92ed0e662ada11ec565069608f477e8b3289eb070c494423d8d5e26c20efcadf0ada2b7202cc6770c02077c11e89b121e6016427a8cf28c0308f44d890f3012a1adc02c834b0aca112c27b8a250c0205344ef869f095e1afca7a88db041223e440a46bf812a289402c86f104121afc47cc2551e91205635b844b1ab2053404a908b146e4fdc8c5881491b71bfc37b85fb0d2a47c48a0469f812a289427b844b0d6e0da474b869f0dfa1bfc37886f704a6591c50291f106b1180635b8aa90c0252140e181bd0de252941b448a9a84631423b5c5f329b119de87989b1047a22a4683423d847a26c2224c17b049240a211ecb5908922c2c11e4449847a112487944f58eaa19da224c8db0ada1d545dd96b1251908f65ac90f3047a077c27a86c5089113d627a8adb069a159458b8af6847b08f459346778ed65ac4581423da1e6236c3aa823d171e5ac456f423d96b243cc46d8095047a0d342b2875511f21dac4e881e90ced23e65ac90f31596236c11e875511f216740f4917922862f2a565c23d159623e45e84acb869a460c668835511ae23840d5884310b61ddc1c582c30286367c4f848f985d21cf44898fa116a6238246dc3e115f5) (q (ReplayFast.packedGroup 6 0x116c7e18fbb0d2e0a9445940e381d63ef40068fbf0932000405980e501c63eb47a585bf030e05d41eb8fb5071206e43fe88a10b250f5e084831b027105d60758fbd001a3efc0718f4b0b7e03947d68183019a02dc76587990b4220043fe880522be380c4458d8d02ea3ee40708fb720e2190c7e1432380021bec38080b51aaa096c12f8322801b03ac7de800d1f6e1094b6b87bb10ca27841eb44258a3a00347db80eb1f7a14647dc80b7016602d43cc91931bce118c212400d81d63ef4006849707af14647dc4323ace23eaa0bac183130e01bc6f380e51e0d003600080eb1f7a02cc00685190a3a3ee4765832302ea3a8c7a590950b9a49f478b93f9038616b4ad54323800204f4733810320c500367da80af016e02d41eb8f4b23323eb414f83231bce00e403980010306033428c851d1f723b2c0c7800d0fba47e409e886f274e399cb1381db020647bc7dd43d781d605d47de432381d63ef40718f4b02eb14641918fb880bf12547dd400187ae379c0758fbd00be3ee424b8001030602dc05980b5015e35542768f4b0b9a46647d6850902ea14ec2128fb70a36186c7dd80ef0b7214fc6f0442581d63ef40668425110a451c4f0453b9f5a3de414891a91019146e1e685cd00a6186c90c87bf01de141420285d90a3a55ec3024509815e02dc00080b500be3ee41eb84ed1e9646647d68de7030603ac7de845508b6118c7dd8fb7079a14248af82cf1d620a42284c45500020f5c6f380eb1f7a116c7dd84631f6e0f3420a8f171e2a02bc05b80b500be3ee42768f4b23323eb424b8d550a3614743818ecb0d26062474f8fc289db03ac1918fbc887b3c5cb378fba87af03ac7de800100be3ee40718f4b064714748fa8eca80bf1464000c0eb1f7a02dc05980b51aaa3efc24c80010b7e3d2c8c980e91bce3eb40098fb900be05d4126c51f0a2a424a0bac18301d63ef4066940b059d017e00080131f7202cc05a80b701d63ef47df85bf1e96464c6f38d5508b63eec727840a802702cc05a80b701d63ef47df85bf1e96464c6f3803901d23eb40c1805f1f7605d422a846300263edc7e183cd297a0a8412689a9146a3ac49d3424d9f7a118c7db8fad04ca097c7bc8fab00a607642d4417580be3eec05980b5016e03ac7de85bf1e96464c6f3807301d23eb424c818302ea097c7d586971f860a844518e930b224a8c4444175816602d405b80eb1f7a16fc7a591931bce03a47d684990306238c3e5914722be0b3c14889e108323edc314861b0d05017e0758fbd0b7e3d2c05980b5016e464c6f38499078a03ac7de845b0306033421f885d23f900067df80011f72017c6f382fb1e9603a406981bb1f75034e0748fad02ea03ac7de84990306033400984c711061f24471825f0de5004e0748fad00e603ac7de84990306033405b80b3015e355422a84630d2e1a4c7db8fab079a52f414d8013103e452c410915f222652b4148818d1d96014c78b81071cb1004e12f829b049a4fac0e680131ef247bc88c80d3031a064478b81071d950bee0c380eb1f7a12640c180cd016e0bec44288a5098e115422d84631f763edc4a094bc85f706ac0c180eb1f7a451c8af89870f32050473380ff13c209de8318fb682eb3f0c13b8fad01d23d2c0c180eb1f7a0bec734888511020c8c45086bd02e90c8e0c191472e7d0bee7a5807301d63ef40c1843c84ef01cc0758fbd0932060c06680b70166355416182a101c22214441888122be1f2445981291d220a440c88fb51e2e06ec76580391f76041c043845508c604e47db83232d4642248f7405f80023ee47df805f1f7603ac7de8fbf05f609dc7db42fb8d82220c43a89fc84ef3eec1e280e31e96061c0728fad01d63ef424c8183019a09dc7d591191c6109de0268fbb01ca03ac7de8277052209e4497861b25e90a469d382911ef109de1e280eb1f7a12640c194e884071a5c7e1405f81ca3eb40758fbd0932060cba280e31e9603ac7de849903062214440914705f636d402f40019f7e00041018fbb04ee379c17dc0e505f509de7df827700010bee17d8fac84ef080c7dd82fb1f5a03a413b42fb85420a6c3798fc284ef080c7dd80a701d63ef424c8183019a09dc3dd87c51142222c4bc427783060bea101c0eb1f7a12640c18203110a220c8af88750f9209dc7d680e501d2379c17dc63d130d09de0c180eb1f7a0a7c150829b1f6a3f0c13b8de71cea3edc2cc82cf946a25fa13bcfab01d63ef413b8fc111a23de413c88ee84ef3f0c0758fbd0b3227f47db4203830603ac7de80cd098e116c6f380e52e8a3eb2000c0eb1f7a3efc24c80ad1bce03940718fad04063d2c0758fbd0306033431e88851102457c02f800100d1080e0c180eb2e8a3ef2056c0eb1f7a3efc24c8183019a01cc2908ecb032202b20ddc0391f5a03ac7de8499030602d422d8f011d6e096c12f93a7286a3eaa056c8b3015a220429f84c708aa116c0dd418381d63ef40c184371f8106ee2eb8fba8307060c07580b70376190c17d41bb830603ac7de80cd016e35547e1849b04063efc13b8fb720e20f2c31493d50c8e14847658191059e3eb407280e91bce3d2c3cc80730b7e0e14733805103763ed41568a72870b443c48e41bb816602d405791a303750b3e7df8fc3019a02cc05a80af05860b3c6f3804d01c6468c7a581bb07663ed49bb90c909d9) (ReplayFast.packedGroup 6 0x3d2c0cb80011aaa0abc8cd945b096a05741cf8e8b245e3cea0aecfb50326029a091c039097a0f341e58fbb1f72041e9c196dc81ff004c0718fb681d351f44fb406b897a03a4765806b01d714849c1406b9bce00e47d6806b1ef24e9c92491a92e8d01ae6f380131f6e00e47d680d500a601ac7dd83cd01fe0b3c3de87c911f603ac04240ff80a6186c10084051d8e27c2035cde70072116c24a806a81d3379c0098fb700723eb406a800d1e9604f4733805102ae05a478b818901d23f0478384372e8e1ef43e4924911f602147bc80eb9f56096c8d840e98a1e379c0748fad00e616646a68fc31ef24e9ca9740e99bce12f47dc938301d21efc34183cd0c5211b47dd40e99f5a379c30d86171ef24e9c14b8aa681c703fc83140d380ca0842058c437042101ae06a9501010d004e2198de708c60f7c25e800d1e96004c05892f300d502c60068f4b001e118c97980b104b64ce43e8888b22ee16ec68882d5001a3d2c1d483b104b64ce43e38fb5001e35540de91c901a60a9415682751f861db498d91c3096a05747338fbf1f76384c78b40d39f6a0354039800d1e9600044598129031e062c7df8ecb1e2e12cc08389492b7502c60068f4b25e63ed400780d500e6000473a87c710ba0b748f48299116604a40c7818b1f7e27f47658f170cc63eea035cfb500fa01fc0408f171f56122419f89b48027379c7d6806b10c23eb46f3806b08c60f7c25e8013010212244e9406b88c61f2c43b888511c628f412f8fc31f561a5cbc88fba80273eb4231804500e6451c8af897f059e4e9c0098e6700d627847dc85211aaa3b2c04488a31f861e841df84f10a3e0fbc2fe89f68113064427a406b9cce00c407f81011d963c5c0c488a31f861e844f08fb8802704f476589e10a423ee2007c49b09323f0c8e18fbe801b06ac3cc8521001a06ac25281411cce1e6400981a3018a02e47df818701fe035c83189ad1f6e31347dc80ff1aaa145c291800f1bce01248934013811206ac2528c4d1f7200340a08e670f3203fc06b8d5504da1ccc28b95710026379c03d804923f6473ca7590630a6e3edc4d6803f25b621bc3e2806b13ee2d0a009cf17189a3ee47df818701ae00e407f80750002418c2228fb725b60f0c433914700263eea044c1ab094a31347df81870282399c3cc80d702be379c7dc80ff007202247dd9063088a3edcb13845d26c50226039819d01fe000483184451f6e4b6c433914700271f248a48e75053244e47de400d835612947df81870282399c3cc80ff01ae00346f3807301120c6c8318fb7088a14847dc8c4d01623efc0c380d7002502c614c9149228e4b6a053c07304b21a5c12d8fc3010a0ab43d84089801a379c0d584a51f7e061c0a08e670f3203fc06b826d24fe14840628fb9189a085c009c277001f3ed401c807300024b6c43391470f924524042829f04b60b747d6400d835612947df81870282399c3cc80ff01ae00340d1819d1e2e14846268fb900ea3ed4062804900f6003c0f28035077e004c209914722920a7c7d6827304b1004e9c189ad08fa5992007cfb900ea3eac1528eab2ec24604008800f228e2084125841304b64e0c93789ac801b012403d86ff094a1e6407f826d06360bbc30785211f6a057c09183bf1f72313478b850f016201d44d68413228e5d848a48fab055a080a000c0891bce03947d6800d1f7e004c7a580eb1f7a16fc24c81830002546440240018112379c0ba80e51f5a00347df80131e96061c0758fbd0b7e000406680b3037206dc1c48fb5063609b2044c00d1f7e004c7a580eb1f7a16fc24c8183019a022426388830f9200e4043408981d63ef42318fb7014e03ac7de80b708aa116ca5e8fba8027000405b80b3016a464c0748de71f5a004c12d825f1f56079412c401380261f2c05980b5016e464c6f38039014e03ac7de80cd26723e3c0448fb71f761154a5e401381c6399c05980b5016e464c6f3800d1f7e060c8a3915f130e04f476585211f72004cb1380d281c702cc05a80b72326379c01c80e9001a3efc00086fb0e02060c0758fbd015e355408181571e2e063407181bb03b624041df829b1e0e08140ff85fd0c36096c7db8463267259641f7429b800206ec0ed80b3016a02dc8c98de700e600e40748fad01d63ef40068fbf0932060c4bf93870f7a0a8414d87c91f863eac12c869704b63e3c7dd41bb816602d405b91931bce01cc01c80e91f5a03ac7de800d1f7e12640c193a71ef225fc9c382650f7a0a8414d87c91f863eac7c786de81c703a47d680b3016a02dc8c98de7030603ac7de804f00a24e9c7bc8fb712fe09948d49338814f14fc0758fbd001a3efc24c8183019a038c6f382fb1e9603a47d680a700263ee40dd85211d960b14b3b83231e2d0b1601c80730fea1fdc8af87cd247a25fc1628084864703a47d681830646055c479813d1ccd06ee00680131f723efc0c880ad8a423b2a053c2fb1e9603a40718de7001a3efc1eb80a7015a06ec7dc80d381a63eea1ebc0cd01d63ef40c1800d1f7e12642c988a7110e133217dc0eb1f7a00347df84990002033405981ab0b7e061c17d8fb507ae164c45588050f3206da17dc00d1f7e061c0758fbd0b7e06ac0718de7019a10940db87990a420bec7dc4425801a3efc0c380eb1f7a16fc0398499030603343fe88051142222c2ca84c70ee2))) (q (q (ReplayFast.packedGroup 6 0x47943604039801a16ec00380391bce059c0af8f4b1e2e06040228fb7007e3ef406f81b71002457cb6b403f808a3edc01c8de702ce3d2c0af8f17030205c400685bb000e00046aa803f01ae06dc400915f00d226b425584d709021ea2022c0391bce059c7a5815f1e2e06040b88049001a0004022847d287216ec0038d5501ae06dc400880322be017c7bc81331f5a39043d4405fa4de11f46aa8c8104f20a2c7d68fab189a299a022c0391bce059c7a5815f1e2e060400685bb000e3ef406f81b7100a222c0228fb9092e4e0c26640458072379c0b38f4b02be3c5c0c0800d0b76001c7de80df036e2014445880122be05c42bf8001008a01bcb408f7924aa3ffc02f82e3260e3c1a02fc45508ea017c2634045879600e46f381671e96057c78b8181001a16ec0038fbd01be06dc4018171009201ec0b484371f82143c2e587bf2bda35340788777014e00d201cc0451f6e00e478b81238202418a07fc0cf000e261c07f87c11f7e200c260403982463d2c01c80cf008a3edc00685bb000e23fc3ff87c9010e11543d54169a5ba14649c14123807201147db8051001a001c0ab8f1702d23b2c2ed8fbd024603ac0ae845527c905a6003818902d217447df927d0fce1fccb3b853f0a8a41b47dd416981f20624003911f1f7a00e406787c7282e021c7dd8455079a4f92022c0cf001a05a4765804507be16ec00380011cd63ef42ed8f4b0b4220043ff915f0f92261c04389ad08aa50e20b4c00d0b76001c28e8fbf1cd63ef42ed8f4b030e06dc400915f088a261a0aec987019e4bfa083c4bb019503fe06f80070072261c3de87c10f92200c043941711fe115421e4013a6ae49f2006c007001a3edc0838f4b00263ef4b6b87bb10ca1f944f08fb90a423b2c93e81571e2d004e07f81071e9600347db800127763ee400987bb10ca4b6c83e8c4c8027001c0094107801a3edc0838fbd025b10cc10841078002035c0968f17020e05743dd885d20f6134c26d895f1f7e12ac7dd8fb908aa57620aec00d1f6e00fc00380ff00d1041e0068fb7007e001c083412d801a3edc01f800702be041e6f38107010e1f2c8af80ff130d041e000845508ba52c494491391f7503fe0068fb7000210cc4d693bb1f7902e69c78fbc801b02e40068d0501fe3ee429e80071aaa1c9408286110c2a3f04750842f148d03c66aa861101e103fe05c800d00a249ac2f68d5501e3147c08240b9801a30e2053c7c10f9a035c03a8455000e00047bc842b148a04cc2cc8de71f5a3f0c23e93c505ba3cfc14c923c801b00347de80b90a6e029a05cc00d1f7a143c7db843309f2001c538803f2dae1eec3de87e510be43ac1f683f11f7200442fe80ef0a3229dc2908fbf0b2204b476540a78a1e3edc089800708be11842198a591dca29d2006c00d09a501ae13294ee801b115427c80070a1e3edc01f800d04163ee44d690eb10c61f14009c98702ce379a006cfb7000200347a5400f878a1274a748986801b00349dd89ac801b035c01f800700d21eec3de87e510be43ac1f68fb9002214844758eca800f00347a580071f7a176c0078de70072033c00084db09a6124c25584a908aa3ee47dd8087078a103a007c0071f7a003c2378fbb090200347a581591e2e059c73380f502de355409e8ecb138e029c28e9621263a3efc7da8fad093e151414f80d92229003e007800709a63ef2007c00d1e96001c2ed8fbc800f003c7dc8497000e12f40068f4b000235540b3815902de399c78b80f52706036c09e803b1d96065c00981cb014e01ac7db83c10a3a3efc05c8fb5082601d443391470fe645248ff814b05323f0c2a29193096a3eea05cc16f0076588474583a30a46145c2088f07274e012c30c82892529029e0c6851d1f7d01ae1c380db00ea35540359621263a3ed47d68eab053e3eaca608f07274e186c4ed406b809a000492a84851ef2517c9f1827d1f5a4e9cb2f8faa8027001c0068f4b01b6056478b816d02de003c7dc8497000235542e685dd1f7e1db40c680131f6e013492a848527c6025c1488fad04fa457c7188faa8027001c0068f4b02b23c5c0b38e670b9a3efc2ee85bb0076003c25e93831f72004c0358fbb0a8a171a035c00d1e96001c0b78d5502da1db406d81671cce056478b80f5001e3ee424b84770d2233ac7d593a71d564bcc7da401381b6125c196400f800e00347a581671cce04f405640079bce00347a58007032a3c5c0098ecb01f206647da806b0172003c06a81bd1d563b4c7d5400780d6004c7658de701aa00347a58d55027a399c9798fb5014e1ee40ab816902d617342ee8f170eda3efc07c8006814f01ac0068f4b0762004c7658d55027a399c9798fb5031e379c06a815726363c5c07c80a71f7e001e24c80071d563eec3488faa814f035403980010a323ee424b8eab1f560abc71682871f863eec15687b1282d004e2908de7001a3d2c0cb8013220e399c020806b027200a400780d5097a3ee405381071f75029e0068f4b032e441c73380412b2e3c5c09c80f1005e000407f8fb503163aac7d582af014d03fe0cb813900520acc1cf8e711d16348c39587951601004e6f380131f6e01ac07f8e670082035403984bd001a3d2c29085170a3a3ee49c18fbf189a5b747dd8081079a05749798fb50c1e064c152805311664d84a08415d9bce399c0208733001a) (ReplayFast.packedGroup 6 0x17fc024c33d1f0d01160df803f8b3e446c1608aec80771e5c16e91c72aad00e619a82f680270d349b44011a5be26aa007cfd3207e18cc81b40079faa18bc81c400180723efc0088fb7001e004c7a580070002017c84a87c12dae3ef425591da8073146400740118072399c00780131e9600447dd8079000e000401f85991f86128401d8fbd01b614642908fbf1d96017c07981910fce44dc9d091ff13ca1f2414c82a11f6a3eac7d6839f05b2096c1398f8f1bcd00ee00780010956135c6aa8001001e12ac0088fbb007e16647e184a100263d2c01c8e6708aa11ec01d8ecb0a5a3efc26d85bb0b9e01140ad8f16808b03d4429403b8002003c0348de70172033c01c8e670076001c0c889032db61f9a01fc00f00263d2c0088fbb0072399c000803f1f7a12ac0228ecb00d2379c0678519124a3efc22a849f0322017c0b487e71e2e1fcc024406988fa50e2022c521001d00fe00780ad000e3f0421b80391cce00ec06d80690f761f9400780891205003e02280131e9600fc0cb80391cce00046aa803b001e26b42ed91570baa53ec1c38fc300da4c946f3809708aa11e423d80870a3a05ecb1087c71f7e565c7da884b05fa234a04bc0131e964c8c022406d819e379c23e84d2801f00e4733803b008a00447dd8fb9078a004c7a58079000e35540079627013e379c43787df02b21f1478b806d2b0a03d406c87a502363eb40f591e31ef2012c7204045a7063ef406d80111f763ee4b13886f0f8a00e473380072b0900fe7658fb900223eec01c8e67000e00ec01f80452c4d00fe01c8e67007e3b2c07980111f763ee41e2849d000e4e0c0538fbf071e23dc3f3404590d621bc84a87c50136240a01fcecb007e3ef422a801326463d2a01fc45500223eec0098f4b0002116c22b8de71f6e517c0ac8f1701b6062401c8e6701e63ee40098f4b00223eec01f87e7226e1fcc573814b053215147df819b232612ec7e182a1054e3eb41398faa807f062401c8e67000e240a009c0070026061c04e8fbd01be16fc0db880101d6004c04e8fbd0b7e037c06a8de7007e3edc00080d708aa013404b8587035600447dd80391cce0f2c02284f90b06257416981551d9600ec56640d781ae3b2c070852101d702747dc938300223eec1e29147013a43547de40e1813a004c7de85bf01be00447dd88852101035e01c8e67002602747de85bf01be00447dd849f09965c1c442403f813a004c7de85bf00223eec003803e813b004c0c380391cce001c06b8ecb123a44dc84a88010f8203ac14c809d036a0e1c070806681d7004c06b8ecb0072399c07980111f76127c0c38079000e254a06bc0eb1e2e035c29f815481af14847dc80eb1e2e06ac07880111f76035c009849f030e01e40038a73222616ec43a89d508aa134a078c19d00fa00e40008299019612bc7e182a1054e3eb47d5930f0696009471940eb81ae00e473380111f76004c24f818700f2001c2a28e992c4a1fdc3f8923d0ffa0a640da838701c30b249878fac80273efc28c8013270602e67df80a780024cba009cfbf0a323ee40088fbb0072399c28e962701d63b2a008c011002613d2008c0b91bce00e473380d500223edc023800701e211544d6815c8027004c7a581870172379c01c8e6701aa12a406880070002148402f8ecb0fce0e143e485bb014e135205cc0e108de02e2075d0971239038607880b8802700040098de7017212a423785db09b102e67de80111f6e001c05c87bb2dad02e60088fb710ca1f944f080eb1f71004e06780391cce00447db8047000e000406a84a90bb6004c4d6815d08aa1362009c0d50072399c0088fb7008e249428c84551f7e02e40434011802600446f340d59f7a035401c8e670082001c0708fbb08b6505c0ae87cb270644dc075c51900be3efa070c0111f7a3edc0038e6a81731f2c89b805f8072399c003852100bd004e23a804d079a001c9f296e30171004601c8e67000e004400985190a423efc7658191120642543e08986802300447de846901e1004606a80eb1f72125c01c8e6700820f340038ea300d21f8c3fb87bb0f7a1f1443287c91116104c008816b1d9614747df80ff1e96038478b818d1c4e52ec04388f309f214fc22a825b199210046d594c481ff16fc07f40e1879a3ee407580d5000e00e4733804100d21f1444584970f762194209801102d63b2c0ce851d1f7e145c03980810002565c07084b5019603f414c81291f6903867dc8497000e00e4733804101aa01a43dd8865083201cc7e190191f8203847da82ad0251038600380391cce010406a80690f8a222c8af8d5525e64b4c7d6861101c23a7c077859114ed05ae0038ea3212a125c93e838f1e2e3efc906841481d712f49c140138a323efc00984b1000203ac2eb853f02d608847de416b8072399c00384990a423b2c48884c50b7e130c0b48f4b02b2379a075c4b108aa11a423a8fbd1bce035424c816901d63b2a0b4c0730072399c003800101e60644885890305321f9c77187c91c523d2a009c5190072399c01d80071e2e05a422a846908ea3ef40758de701aa3b2c009808682d3102c1e680010bae2ecc490938d2572100c20087671f7a014cb2a80c3156103c6254800109ad029e01c8e6708aa11bc7148de680df14fc836405fac563b2a024c5452975011622a845b080601346f3403fadae)) (q (ReplayFast.packedGroup 6 0x1c140418bbb017a2f143a684e10ad22e4c0708b9901722f3406788d711be23844478899117e22c442d940f267e035407580f101ea16242a384950b8103d60a38145008e452445987e11102046c0d895a108c210cc26440f183660e44ad040eb814e02f404180e1019e235c447940f07be4a645cc8b9306a624241648ac481ab029c05e808301c2033c46b888f281e0f7c3bc8899108623645cc85ed0d5a03545c98bc50e1e2eec4cb80eb1a624de41728b83087645b49398e5d288102e606a892301c22e6405385ed0d5a2e4c0418bbb017a2f142b484e10e9a1c3c4cb92ab0e76431446b8f89111e22641a6940f2a120f7c3bc80b928822a7c21d8b8316ee151a075c89b108a363a056c7970e1e1b24a38910d0e5202b2070c0d5014e0c0c04180bd17762ebc06788d7111e503c06fc3e50421036eb5491d281ab2f745c980a701b603541aa8abd173103565ee80db014e1ab406f8b290e1e03845c1839d2306238442d896701aa2e62070cbdd014e2e4c9cd94db11ae1ae44218af281bf2f745c980a70e1e265c2f680df1c764b4416b86b904aa036c07092990ef2231c1bf81fd286e35b41a7835517062e649398edd0f3a0ee472e8c910382072420e841f043d03865ee83df017a020c320939a81bf2f745c980bd014e1c3c06d9559002e15fc5cc83e104920d3406185d704f21a5c06f918319a2235c0d5884302f2050c9dc40df8cce0e7432f8ec281b7029c2f686ad017a2f140418bbb179a035c9cd40d5a80e2b1205ec0a70e1e036c4cb80bd01862e4c0fe80d517ba17b406f858712a23acc35c8b831fea46ba06fc0a7017a030c06d81fb03fa16a206dc083177602f45d7857101aa2f74a848ebe81ab15e40538b930e9e035494c80830bda2eec05e8baf0ae2030c38789971a823b84a248451021a3974a8940d5814e17b405e80c30e1e13bc3958d4116963b8205ec6c52752112c05385ed041215dc38789971c4a0ff41fa84ef235e169c927872f0e06516c57840a797a6029c5e693d70422020c5dd83e90e7a235c447881d281e4ea45d740a7817a020c5dd856d17a62f64aa990f101ee235c46f8baf111e22c405381130a06208c99f40a781aa2f4c0418bbb2aa603dc5d7832117b243c446b8899111e15b45c98c771652029c5ee88bb013e2f12053c34d0106036c1ef940f09de029a06acbd317b243c446b8899111e020c5dd955301ee2ebc2b685bb0e6a03545ee879f0e96269c594834d01b60f7ca0784ef155a1bc474340db81062eec2b680da81ab020c5dd955301ee2ebc5ec90f111ae2264447856d0d8a2f14a07874d07be269c06d8b28817b2f4c06a908701062eec5e980f70e7a2ebc46b888f0be6037c1ef940f09de450c05e40df81062eec5e9873d11ae2264447873501ee2ebc2b6804901b7027c04a8a25178903560418bbb17a602fc1ce80f70e7a2ebc06a83df11be22c40418bbb0ada1abcb5685f317ba035c1d68bc481af138413840d581062eec5e980bf073a1cf446b888f01ee2ebca0784ef117617cc05ecaab17b9020e9e78083158a02f45cc8535179a2ebc52e81b109ba084205ec0d517061c6404180bd17a6030c29a8bcd0e6e235482680d717ba036c0fd81fd17260d7c5a895e30b0e16a45e240db8a6a020c5d78bcd0ade02f45e980d717ba542476d40d5817a2f4c06a8bdd01af1ab456c40d5a306237c45880bd17a617b435680830186160c29a8bcd175e1c44273873324e628745d090890cb2161c2c58343178902f605e80bf073a14d45e68083175e1cf446b88dd11be22d443e887111622e8432c84390b0e46145ee40bd81062ebc29a8bcd17322974843873d11be22c4ab2821081071cd405e86af01aa020c56c882f0091035635780bd17a6265c5ee8535179a035c1a580bf073a2e4c8c180d511ae235446f8bc5209a22c42b38cab23c24efc63b84bd0d7206ac5948817256a1ddc74b8ffb020256ca06bcbdd0a6a2f3405e8bd30e6a2e643cf882f157215445c940d589d213dc557903b224102f629a8bcd07f24a644cb873d11aa413405e8bdd01aa2f142748eae81ab0fe494c873d11aa413477f93ab0d66160465591e1097a1ae424891b30d3902f64cb83f91dfe4eac1f0871118ca139c967872b186902e626890e08107020c05e872d01722f1427485ad273d020e04188d7019f4b1c39e408397761b145e284e10e9a1e5402c879717322f343af875b104e223c44c940f013e0f7c59489a717a617b44a787790cce07a439e850711c2020c42d8b93288210ec56293790596501c19f8268817b0c845e985ed27560fe41f086e9178a02e437c877b207646c4b0e40b98f262f6c05c90871a7a2f4a05cc79317b61e545e68797173229740d885670e7a237c45885c30b0e171425e899714160d3c05c937709ce40ec8988817175604d45fd40b997322e0c1a88b92815b1ab4a61916722b900ee90b803a814f16149d8869f24ae4e7a04fc4e1194102762c2834d012a11248a0409b811e0a4a04bc9172caa204402992b281131ac4a00406d86aa3112034c70b0439017e52a8a5b03da292a024c20100922dc45e9833d00d101267a9805f03ea01b40248b2913a21cf446b8833123e50ba024c05f1ea601b40fa820105b602245cc8b250091022602f8f532d7101b62328ac480d30b6c5fa92011629017e16d80bd0402) (ReplayFast.packedGroup 6 0x81402995ea87af241c10843018a6e0cbc29a8d9b1d061ac4399834d09ce1c4499e9127060217b42fd86b105621a1456383cf85562ac42698fa91fa608e40d6432f9d0617b42fd8d9b0d621ccc1a684e70e220cbc1e785350a1a0f5c742839501d20ac419343d78bf217ec1a6812107a34edc01a43cf869a139c38889830242449a197cd9b0a6e1c442738e830a1a05d409a85ed0bf61ac4399834d079e0cbcb4d82b0879f0e4c3d143c7a56e08421e1c32f07320b220bac13505e200bc399817529b90f063878b5b25210efe7f69594855f0abc5e643b9873a1cf21d8c75d0ebe0f421d6d57127650ea6172839e87470bd4125439f85ea020a008c9050e56472c00886d120ad041e0cd81068723075c74e438faca637ec147438592aa29a21bfd4131e224dba1a9c0b5237d0d0e2008407009a41da19ac6a7184d0cb62e89210864717cc32185d70d350c6e7a0842d1e790c5e84f8c6085f713a486c88e50ac10b661208f9485af0ad466a42cf9c16455a164cf7703590b1641d96e6855f45f463042a5967202fc59e429f869a43da14cca5d052307c40d64289a74e06b2105c57f2541080e642882b0d0d05a65da8168835b2b8c01cc1ad040610c41488113158a1d3c174803915d2427c863883128c651848ac820b163e1b6c00b420b84162b4c14f8b1d0e4e080c0d684310522044c56282e90e9e00e45888ae9218e5184a318e8f0f262c1c27e8a4c841706b41488113158a00e45888ae91b2e293201cc20b00722b4a105cac50e9e06b4101843115fa0a440898b1112ca0a7c84f8b1d10721c343cd8ea511622c7c10586a5038a2c34108858b0cb100e65268ac50522044c17e8039107623848248b1d0e1a1e6c14c82a50a6e0a22152cac50522044c17e8039106241343a781ad040610c45888b1f0416578c35281c516190a6652681ad158a0a4408982fd007220ec4709049163a1e6c3a7820308620d7c58f828905324e12101c29102262b140d68b1115c6080c5698a4d1b2e2ba41018ad3158a0a4408980391076238482491531639080e5628ae30522044c0d68b11213e20cc42b829f163a080c3cd879315d22c7cac581b11499080e14f8b1d0e1a2b14148811315c6427c41c8893035a29341018b0700b234e49a48b0d07be3c44243420384060a7e571829102262b141ce891285371d6c5f980aa85230a2c148820285331a94995946085230a4457181ad08621d3c5628299073a2b4c982896128c607a406142998e9e3aec39e946311ae249c061429195c60a2c562829105322c741ce873d11ae20cc421917d03d234ec58a809d03e90a6629b828a85230a2c1018ad305162b141908b151a760fe40f4929924ed0a2e562828b163a06b458380590a610a2e58381ad16221c3402c8ac5149a045c14581b115d21e6c14c8b1f05222c3469c8ae285231d2c1488ac48517293414582998e4a2c1c56281ad16221e4c27e8ae9051325947528288851706b45888b07158a293408b8b1f17822c3402c874b0e1a2b14145879b05230714352820a85172b145748ddb15c50a265698ac5160e53843768b0c81370d3404d420d8a5e0832143c3cf0a0909f63588d7084ef139c1ee427583322c4a136c07b0af5070606381c084d315a498a42658bd634ca125c08317b5089e0cf93f880471b2c01142218e5e2e6a10fc6b115d5087635b8e34842f1ac4a4442078bda510a0f5c6f70f05074e11389a48383032491041af8be61a2a0d6c1eb0a6a2c1c526820715d2085c58f81d315a608742dd8963073a070446b8843279a2c345d9814315c64ee466888f500da0a9c0d781ad2591087608b8ac4842f00fc5868539163a248c5628535160e3fe45264207958a081c2bf8539163a085c55e8b14842f085c4b280bf073a087c59d821d163e180c57e421f817e0e74232421d873a1e744b2834902ba2cec82d86f1163e2aac76d85691619085e3aa857f042e2c5435483c7062e24b458e42178d4a2aea105d0c705d22b8a0e9c1d303622c4456289a103d714e458e41d383d6074c103c535160d074e0e98b0d0ad214e458e91f7158907ae0f58b0713ba216446c939b040714dc58e41d38b36074a0f5c3570e3a13e45888059036243342c3858b161a074e2bc938d10822b8a0e5c3550b7907061ce9182837f223c44c809e837703740e941b9a94a58720dbc901259d06d62f686ad003e0ffc774929b0ef250d4a2081b38192114a0c9c72b0e222fec0c5d6fb22d906262f6820903b22ee410391b31449060e64e8b1e82df176c67f416194a62932022c833261500fe2cf8795221a060c02295e51b9226e4396803f169e369c2cf879502de058465392030eca29420c1c59f0ae644420b7c59f0ae612a42578a3a82c31cac02295e50ae6167c4dc803f223613bc2ad9645070605848d6840b08a21a347c48fff21b61c3c563867f2bda03bc0b5cd79085235da022c9b902d61cb40b7804482eb0cf49ac416f82d64d0425a933a82d74c0c0cc816b24f248ba0b6c66f042105ae2cf91850b3e15cca53911082d33dcc2148f6c82bb0d2487b414ba756030a0a3cbcf0d5a3e8a0a2ca2509d243640af96468253566c921411bab32188207fc35f14c503d62f7862481d71aac46640e18e66567a06ac70f21cd033e11c8f9c80bf290402f40bd8bfe3e6a05ccec507f241a477f4083932a))))) (q (q (q (ReplayFast.packedGroup 6 0x134c09086871b424e4a090c0ff0a6a004c2c1834d02f6025426981770e2243dc1d786b109ce57ac5878207218209e435088e50c360f1a07fc3730026160c75e850f0a6a0d342738b0f023e14dc0c9801b0e221ac487b81af04da0484269815f0ed203fc09a8687120e148428f85190f5a4404083803481ff160c29a850f00263af435881210e223a1407f415f823e14dc273834d00262c3c00d87110be2187c01a82f32a721a1a09ac01b069a139c388872f15de0bcc0ed9246824302545918e5481ff1ac429a85370026160c26988c326a21464343938d0645004e29b8012806f006c19c4013803614d419c8013023e01f409091210e220d342c190f70d62057c00d95970326139c3cf80ff24ce1a8465f937105aa176401b872f2112088207fc1930e220d342c190f70f3e004c08f807d024244840ab801b22f609541d982f3006a0cdc137953909a6368415582d28027139caf5801307ee078400f801b0e2203fc39790d081ff03fc29a801303c2134c1a684e72bd60fdc01983730a6e006cacb81930cfe2b1c108813502b20a0416a827d20f208b45a193c285030a0414b413589a634249c7827c81ff139caf5801307ee2be2009c37309ce57ac29b85350036565c03e81930e220f7407f8135080a134c0098e5d0c361854086833916620f1a009c6b5069a004c147815922f64372140c28d0eb645ec49f40ff89ce57ac2c185370a6a064c00d834d0e2203fc20292b10d123d4c91f9189079d03fe19c84d30d6a4c741ca817d1c560a04534938f0186400407f8a9c87bb0dcc2c187110d6e3fec98e84e7207602541f086b7069a46f484543d18a6e14d40c9879f21790dce2c185370a6a064c1a687110f3e43da0c9c01b069a1c4429a86b10316160c56c83dd0326565c1e88bc7026a025413982072d7e0dcc10e43d183260d3429a85830d622b649ce87110036062c39584e70242047c0af83d11202095465f4193869a14d42c186b115b24e74388801b03161cac2738b0f25d6064c08f83d1120218d408341938b0614d4395819287bb0d3429a85830d622b649ce87110036062c39584e707ba0fb458792eb040a00d408f8193a4124e5c6878fb12262064c3c843ed8d622b64388801b031614d41a684e707de0fb4af543ef8242047c0af827507a10fb61ee834d0a6a160c3588ad9273a1c4400d818b0e5604d410390d10b1e04341798e5d04aa4a021eec7110e56139c84583e120764aea1e1d3fd08450c06211863683c700640f142f99a32085461042a38f2e0d3473982aa84fb1a2419c902084eb46ec14b42058066041a0f1c02b13f600a20eec7570e7220ec95f913b2dd5041e35885fb020d059e358820503ba041e12a821c81df48fc102405b96aa57aa014c767040a4cf200dc73309ce1c44358801b0dfe0bbc1788301066e03bc04091b5006a14d422883d3089a160c29b80292422016c299819b0546427419e863680b70c3c31b402982ce0c0400d82ef05e203bc040803507a614dc358932b0b06139c22881e30a6a1bfc1a6871102f209e4140808b0d3a016c014858720a6041ca90405b8e664b4c02d85328053006c37f86b102ce139c077830105de0bc4040803507a611440f1834d0b0605e413c869d01160a0429b932b0a6a00a409b8107861e52941d9879e8053006c37f86b102ce139c077830105de0bc4040803507a611440f18107069a160c0bc82790d3a0cdc8da8535089a022c26a932b0a6e044c17287330a661df4014830d0c6d00a635882790d3a1ae414081e90b060bf457c86270052335c5588d1b0b8222b441982f9049500a60148e8d1f8e3bcc4748ff082cf139c180801b05e2041c17780ef010200d41e985370d624cac2c1845103c6113429a86ff066e1ccc1a687111ede09f434e825302ce0c3c1868533100e09d4139919902f109d6358834d052e022c26a833d05563d4c69386871562003a0b3c34d04ea0a5c0b3808b019621fc5f6879e84eb0d34139817927ee09d43dc427d81021ac41a6869709a64a0465f959b02ce022c43f879f055609f2077c1070a1e0c0400d82ef05e21ac437f86a100fe00d44e2841d083e14d434d83370e22160c29b84d30fd242741e1867f01de0cf49a843c38dfe1ac4343861e866f1ac419786a100fe00d41f989ea865f020419b43018242041e09a810685a71ac43cf827d95623d4c74286892041087634e8d850d4104d600c86b1069a4cac0478d9324962cac13e8750820f14d400d82f105de1bfc358834d09ce04d47b7933d006a078449c91b507961a6c35082530a6e160c9958b2b129243bc13981e305a608740de8107075e270464c8d2f274e2b1c33f82112786408210ecd0f20a64e5a0f1c2f104f6414c828413580361bfc17782f1026a1ac41a684e70b0657ac0bd91b504f21a820bac3792d5104d600d82ef05e201f401a85832b5a0812014c73d0fa6235c4198ba28037160c014801b065e3a0c2fd86b109ce1444029820709ce144429a834d012a1c6c7fd81e32b1a455c3dc821d091900a629b801b1b361ac4399834d09ce1c4499e802902ea449a014c32f1d06139caf5834d0d624cf4388850b009a43dc13e8cbf0d320d3459589491b25006e29b8e830bf217b42fd8d9b0d621ccc1a684e70e220c04014801b026a37a4158868507862f22180c32f1d0617b42fd84e70602) (q (ReplayFast.packedGroup 6 0x38ec9a78771145e28cc51489cf140227b402d893c8063049400680310192031c9ee84b50702053c223828080630494006810701da054c1a6870902ae06544f891c5006106561408708806341440188101232e3fec2294157856a499a0a9c1070e1204941a6915102a6469c933415380e6041c03b812522a201446f840ed8e4a0494006869722a21c340769399029e4fe43c08c94829f04948a8800d020e01d403c80731b9a37446e187710a6e0a32076c1250d2e4544083834d00ea01cc0a985852b7e053c6e68dd102f6370c3b8811301d9053e1a6847f1d2e041c0388195029e138c01a804f0b39054e092800d0e1a0f642eb94bd1a060a040929151020e01d403990e91b8a01d40398537241e414c6e18b49082d04960068107069a01d40398125016606840cd81a509d61fac0bc8dbb1b46175c6e3846b23ea372a092c00d0e4a041c386807500e601dc0a98125096658fc2dc803107b6062c13d8dbf1b821a5c185897c824b1c9438684eb20a24fe42aa802f0e0604942dc85370f2607e42f68a211396264c50484fd126104960398079019212ec25b85f3024a28ca0a9cbbd0d6e16e425984ad2931049670a822f1bd5003629b800c81db270c13e8998801b00345de8107069a03b40a886b707c20d34038807900e601dc2258a250d3e52646f98c99024a0a5c57c877281db15e403a807300ee36fcadf8dc300a301444e6400d869a1c34006879304d653d2006c579020e0d3403a807300ee27340068dbf2b7e01446e1400d939a041c03c807300ee05440068df32732383c028c27f147d00362ec86b102a614dc2bc810700e200343a88253035d0036ab584510af24d0c1a6810702a21ac4619870d053e054c29b825b00e201cc05a81af04aa1a5c34c87f9001a30ec0018bc7165652dc72e970505e6014413c830f1c1237fc74a8e0c80a318a4028831d061e37e47038e01000210cc17f40518e8a381c6d6813d271d00362bc93432ad61fe4228807102a600d405a870d053e1ac40a8807302ae013c028820705e603b41688629001a1d147038dd51b5a04fc9c7400d80e6119c18e800d1c0e38046ee82390866243a168c073044a09e42338e09001a381c6ea8ddd047216fc4ad42798e8a290a0d7c34d052a0a4ca098bc6820f0d3438681af0f26041c2bc90f6820f06bc3c98095069a1c3408381f90b0643da0fcc05900ea01dc13c81f913e626ec74d898e83f301d403c874d03f24de213cc07500ee27bc4db8e9b131907e6383889d03f24b944c541f9913e212444e87071c5e4b944d94107835e1e4c03a8079020e26f450b89931c5e09ac423932b113a4de45044107835e1e4c083808b012a096c386807500f23a3c35a8bad050a122c2f6926d05a209e43bc84d3278a430418d8f411e3207e478942d18bda1ad4390870d00e24b4410e835b07b64f74368887f2df50a364e18a1f14224de444f88491c5e2662139c07500f201dc4e48a1318c233d47e593b8835f06bc0838095144627344ff8a3f0422130c139827f86aa26fa139c57904fe01d403b8f231e7209e413982b92b8e278a13fc95f249d041e13f8793020e0a3451189cd137e28fc03a80772772211c45885372ad628342c3884f126d0a3613f8793035f288c03a807900ee273451f89bf143636749dc4107820e09fc3c985d90eb6023c04a828d2ade16a422781af03b61fe2146c27f012a1e4c2ec828182aa175c38687252a4214cc68180c70f01041e13f828112be239408380310bf211441e99051051a1a5c168868307ad0b463a18f7a851b4714965410780e209fc3c985d90eb6023c04a828d2596041c2d48d1f08a5041e0458095020e3a5c0a8844f1382177a146c15902ca023c1a6870d04aa1a6401a9055021a1cfa140c7431b5d09fe0b2870d053d09b61368a3904fe0a0429b8a0c85030a04146915313150a3603c80751ec20f944c4428180f201d49bc889f1092226c448941d1c5e246213fc98f125614dc5018117137609f69d28e2e84db28e43cd870d04d60712110c6452acd0786022801302ee2db40f085fd060a15bc33a887883c305dc1908b5d0026011619085fd00b2011467a952904fa328c66d8220808b01140f0954f01ed07862fe8305008a09b402c832102ee19d43da83e90e7a1b9c43988d711c21a9445a884310b6182c0f48c0d16ba0d340f04045864209f4603904911ae301c5d2804515e909f6560867500b221e2136c0bf04da320c19080bf18f617f495380f684db02fc02c832118f231fc67a8c730d4e088633a8872840f0d342bc89e3232216a20f0d109189505de2fe812102bf096c09ac7350091048639a80bf073a5ae412540ff86da0dba02dd565115e19aa01bc3171799004e00d834d09ce160c00980ff0a6a57ac0bd809502421cbc01b92091a1e14cc1e883cb00b500de09080130b060d3407f817b012a139caf581770a6a14dc0c9801b0e2200dc0af86b52b5a17ac269931d15de588409a810903c22ac413f900114d6298a0f0c5eb0d6a030c13c861b19b214649c6821c82bf004c2c1834d01fe05dc0de81210e5e05ec04a84e72bd614d429b81930036016cb3082fb07aa04e491b91710d120b4201bc537006d04862c1834d0a6a14dc0c9871121ee1e7c27380ff2bd6160c1a68013161e05ec04a82070d62430438890f702ee14d429b801b075e) (ReplayFast.packedGroup 6 0xac2c2807d02e60aac57c804f02cd0396363803480fb098401585852b2a01ee6f482aa80570d2c405967280530d2c03e802b003201ec01481788177472439a827880770d2c13087970e5a327c1b891851c2202ec48a81c70b2e372414091c900762b8205dc34b01760394088802b003200a44c8411181ca461408881bd1c22070c71680bb193e1cd48e186d313e21a0415584d915f25c1413dc519294504460728e1106e2327c1a58797262e0a0406d40e581760ee446f88b111ae20cc8c285871c220dc464f872d069609843cb8ae10b0a0ad44c880e501820a0401dc585069647a401d918d011a468413d40e580b206ac2e140bb8772237c45888d7106646142c382610176004c57082b501ca06ac2e1856702210396708837106961e5c98b80c123d247ac0728d4681770dc41a5879715ca0ed405780bb28fa0a8c16e42fb917245f46c542d391720b468be8c66856b337415742a9a8fa1cac729428da4320d0a140c2b50a5509fe564913e84fb45f44b08be884f30d2c3cb921e84c316b43cb910304c209e413e8ae1038602cca4f834b0d6247240458275040d09f613c949f0f2e471c8e5878f0df216cca524279889e1694409407980f209ce45c8961066a302a136d50922fa523203ac075010509ae02c8eba84c3098439a803f0a7909861308303018509863cb826121b21874914426184c2143c4a742618f2e1864914425f93f62df2003c0070c5a18ac7e6424f8ce6349a123c803034d089ea2380c284471c0417289750a21086e1dc88d7073a1c1445f8edb18b908660fe8eed018507e601f8b9d00b1005637a909d0f2e3624a2793fd08e252f2001c0030029079e001821a83bb000c95641d580060f220e7c003114506c600188c4835f000c3ee41a7800648f20d2c00322650656001912e8317000c8a74165800643d20adcf291fae0cfc7f24157803614f20aacc8f1186429488b815508523f720aac8c3222e50d47e4825f1fb5054e6dc838e829f0f9c58241458b6e1d6cb2a4131833e06848184125950e08440328b0c82232f143cb83031a162a1c58681772dee47dc5b4882f19dd043e5e28b692d72342a083c0b5016e2862080d17d24ee2f9207ec24722fa0754154836b0776088a076c3a508a5029608b835c81471bac28340a192e211041308f86813b1cbca7240998422494c48340798e0a25140ee874f172101de3568e3b0a9e1db203ac2df074501ce6938c2915aa2e143368bee80e32c740698a9880b71614357844b028a13dc27481cf07e64f845569227071a079410440518226027201cc6af25a2073c8d840318d5e111c127869a8007000c5158995052200e2001c0310006014494b873c80a307a401cc07500ee265477c89be806326fc46b88431c5e020c001400d8e0e308a001ca3904da14e40014009822e33d2001c003001201d401c800d12da25ac01896f2807300244b789af00ea01dc01c400d800600344df4039930a3be40f6894a801b0d54006403192f625bc0d8890c801b01d403b83451086215c7c180388007000c0048981138601d403b8999296a25a2001c07100ea01dc00693dd000600c481891511d9a1a5c79280511c8a03f4786870900ea01dc4af8f230b7e288a028c37900e2032c17e807500ee1c2478f919301ca0c4c1888cf0806301444be800300120034018870927ba1e4c386807100ea01dc88296a90a6e09ac1428f0d00b652940c5808d08a5016e03b80750e1225f43868693225a557478e94eb02c2050471b4051801a0024001878700621c249ee87930e1a01c42d6826b0d3a50f42fd858524f602441b081710a3a0442018d3dd0e421c3403a8073104a1a6434b897d034e475c8ca8f15011a36f46e885251fbe38f46e34003801a1c84004870d00061a5c8a8897d0aaa475a001c00d00a24f743c987210ede1c3405280a300e601dc0188557034215540aa827b27f2340c8238da90202161493d86930006056c6fb8dd30fda2472018c7210e1a01cc03b903122a23b340cf837b0f0237bc18586930e0500363c980090e1a0034018805b001201d403c80771e420ae404c826b22fd026603c807500ee3c84004805b215e079c0f288251e321b247998a330e1a01d403c8b310e8e3cf43178f4280b7002400687930e1a01d403c807712fa016c7908f37104a0aec34786951e320764142912d1e263c3c79582370712252a02dc009001a01463c9870d0063058c0b2826b0ed90036390870d00f201cc03b8df309d60034818897d0aaa1a3c34a8fd8801b01cc03c80771be613ac857802f077d0026386807900e601dc083800d024a00c46f984eb001240c48a89595044e043c87d400980b6041c01884eb00e601e403b8df30012383cabe83a0801301e40188073020e014470f800d09d605546d981251c3a002405280a101461dc44e789c306a21fb4098405180a2016c0068107006213ac0aa812500f201cc70e8d831c1e1c9429b80990a6613cc82895bb2962376470d85bf04e628a204cc07900e613ac0aa8db300ee37cc3f48099014a01e403986290cae08646f54051869a041c03c807300622ef403b8df30b0a56fc0288e0e80b70034083803109d6049406390510d6244f402d83e113d614dc682405b80e601e403b8df3019213ac0639051021e4fe4386902d1c1e016c34a8ed680b701e40398e1d1c3e))) (q (ReplayFast.packedGroup 6 0x1dc46b9049184d01de04c86670076028405180450d62016400a807710b2236482492bf159e306c0df913e80ef011462c8059011201da04cc03b0142028c0228c59002a1ac402c826b0e7a235c470885b00ee324c044c08918360cd40df8c0a8113210c419834d0112486c0df8bc2811309cc0f4910918cd01de419804519ea320c6098bb7021e486c665403b8e6a005402480a30076199c94b827f03d205b45ec8961185900ee39e88e110b6235c42180150e6a028c01d8c83011201da01dc73d11c2216c46b88431066028c00a803b01060264080403b91ae223c41980a312b20f7c3bc81e900750016051872b016a032436880db01ca03c438785ed2c3a38ec15c825701da1e2c2c28edf0ebe0cbc08284f30e0604340bd800523621de2078c0150da2036c09a80e581921ac474b8253140e50f472a8f492281036e06480b50142136a051c0e501460f8406d8c65002a27ec2f686af01420ee4470885b11be22c446e881911ae2264419839d05fa0164395876f010604440f49441055e45f417a843b089630fc5a386eb05d6316c07882690a9a16342c4814905161fdc1659583280e03f410981a682231c3c1dc88d7111e089c31291a31345036e1dc88d71066020c5b280db18a5028e07280150146320c07b83b911c2216c46b88330106314c8be9215213d03de5b2817719f1028e39a824b01ca1abc1dc88d7108620cc0508059002a028c0f480f7022230dc6308051006d044600a80a100b2039435780a303d21614b0b8113017a0d3404a8bc7211503de35787350772235c3828ab518c222fc3718049073a4c4a051c3b911ae20cc1ce82af19be0ee446b883322fa0e74a1782f5069a025405140e581420ee446b883300b205740f480f7022203944a2917d1ad103965c488b901c904460f483b911ae20cc3828111017609b4407411193f617b438781e90e6a07f40fd824b0772235c41981a881ef04441dc88d7106602840ae81e9055e0e7402c80f702ce1c3c2f689fb033609b40fe81fb010606a617a82e51db9066e0f489450105059e1dc88d710660e7402c82d301ca337c5c8415d8222028402c80c302ba059c072c74f01c9059e45c91f7282905760618c6118960e7407b8c668223028467a81110e9e314a088c3b911ae20cc39a824b18a645f40f480c3199a043e59f8cf881cb0ee446b805927d1036eac081ac8143036c05080e50f2a15fc14f801520de4a8439a833b154103963ca857f002a41bc950968a81b702841a680db0afe264206dcdc9007e041c54f40a181b603940888015007e0adc0418c1d021e32245b49277209217f40f981ed11ae23544708c5b108620f442d80a0822300fc00a866702da3fcc68640e5a6060d3c06d94a7002a248c04180e51906305c67e82e702da547c54192a5271103962b480150106248c86282df11ae23844198843014a216c17a8a6914c2295c8508a6e81b70ee401f801501b6020c07284550222059c0ae8c8882cf0ee42b48c8302bb08f40d64111aa8a2d92072c0db007e18c206dc0bd0772235c01f870501ca2e3445f80db2a11039605e80bb01b73724981837701b502ee1dc88d710660e7406181e90175036e2d1879513f64ff485840bd802a04d205dc26d19bd02b65cb8b81216e2e42050d6032142202485b409996d2316c60e90a1191101de03b824a8113305c5b290a118a501de93b8c1680e707a44f140298d06398a010c1ad271e004694f8fea800f001c0e186c91d820042007c97101423b546fc4007800e003c0108029158e01dc1b888b7002a321c6938073000208540d64077811200543cb83b51ade01dc395815d03c6394a044c015069201de10080bc8053003c00386808043003c00386810736375c367800f0672461419686d10d9e003c19c91850336464c1d383ab000e0084100947d15f237a43588275006a014c13d4021801e0ce48c2819b075600840e194a4801f1c840038797001e0cc4654400f801e382c367800712e652940e4802907361d1c8188519013214dc20040298e42001c3cb8ca8801f1c84003879712fa0e6c65440078f2e1c3c0038721001e384471d897d22a24f741cb807701d9003e0038e0b001d001e01484d30bda1ab400a87971a4e2ac43438daf0c3e2dbc6c88007037a003e0e19090800f001c007402993f6072400840158052022435a80ad01b602ec00a40db8cce2b4458d4015811200a42f6821906921ad4387826127021de410b801527cd030646b8833007502b67088371193e00a4044879713f61b4406d4089818238443688029015a1cd40448da128ae46141b889fb0bda1acc395870f0d0e5be408d8f7f0a4e0f02060c029018202b49c040c1805202b458d80bb83d242a401d409d8bd60274959861e8113098401480c3126a439494d4075a362087201dc73500e900a63cb8375005100ae0bc8a0f02f900a6014803b06961cd43cb802b0b0a49ec7538339035100ae5708029805600a203dc78d09761e2a014c2610f2e1ac403d802901822aa48e486cf0d8e1e2c0f5878e80f700ec39a833903861ac41a58797076a0b5415482ab267a161403d80ca805700ec01581c328622134008407d956a020a015c797005202ec015807b816e0a7ca5286ef0de20222015c02b011e025401480bb04c21d9c03d807c81131e24259808880fb0814072402b84c2) (q (ReplayFast.packedGroup 6 0x36bc0f48211017a03046358bd905d245f441c8893004e1c9c06c8cfd12b20494068857901460f845dc40d192b204943938bd90f262a4ca6f80d103f1036635685ed0236253c6d795d104bd0346a6f85652541009e6d781e918d62f648be883122b2325c61690430492587435c8027289a34a2060c673035902f61088b1b049e06b2056c7270e9100f6356820d007902a611f901681471ab42f693ad142a1eba050c21109a64acc95b409fa306238442d88d5209a235c42195a51f9e33447b2919d00da063415380dd094e1f0a04dd0e5010317b4356821d286a06cc3e7400d8d4e1d2c30682c5001901ee38e835f16a2232c3ba8977060d01ae1f4821080cb17f409a404f93f649cc2f684e70b0228746ba4043842201940d6403daca65b12012c1ad007a00943878042804b0094387803d0e1a354411f86891acd010e386824504761a246ad403d804a1c3c3b2870d0ec200f43408ac728ce359c021804f1a9e0a3c1208ab2809f009438787650ec2075c05040438e1e096c10080251ace353c12e8d5c807b1c34387804f008600f4344807a809f01ac021803d0e1e192c32b8d7d1b0206b41208d6f1a9e4bdc0278391224602a46bb8d371ae63514231818f039d01eeb76821080d7009401e80431ace192c6b180251aca019e2168210808700f401287630e1e1d943b0809f1aca019c0eb804f072208046b084911a6a010c6594067804a027c6a582430359013e02987d88087594c231839d008500f604d8211015a013c01287630e1e1d943ac870d0e221d8405186891ace353c6a4824101b200f403580811aee1084213807b121602f40998067027e07bc6b791b91a8902f631484ab004a359c3dd87bd223a1f24b70880d1ab634dc15e865701ce5b8c6c080cb1af60a840bf937280f712ac6a480251ace1464211840b0a4235fc0198d7b1a8a397cac7849f027e07546ad406b804a359c120870f0e22100423e807b08aa01ac69b40adadca35bc01287650eb21c348db80a38e1a1c442ed853c809f028c02740a9804a1c3c3b2876103ae0c54b2980a199660802027c2112dca020405096e5004a1c3c3b287610956026c6b380d904022be412d84230c5214642908d7f1a8a064402786571ab608ec054849f1af65b8c34b829281530a740d292c102c9013e0c880251ace03643b186f10dde1d943ac87611b02197415084a7009e069c0f79095027a240a051c053004a1c3c3b287110ec2080457c9353081211f413a40a18e1e1c3405086891add02860128d5f013f09140d6408182d610bc07d404f809e1f6203dc7630eca1d643b08d49028204fc0f780e31a89010e3868ce6804b02043778043004a1bc4b7285210cc1010e040807b0086009437786f506560e64b664081adca01ec17e8043070e02041cc83ab062a026c6b98d491a8a061409f812f226e2004005409b8e1a1c3c7a940818e1e1c347be407b8e1e1c343448f530be9010e386870f0d123d4c05040258e1e1c34340870f0e1a2b1c0518d6f075635241cc8d73030a1c3404d8d270de21d643b080a904b60b5403d80c72d52177c9bf87ef1b02519c012809f1ab634dc6a78633008603446bc83d301021aec6954081855a031c8ef81af08aa22ac229853f0b5e396c6bf407b8146026c05482d51ade0eac1cc80810ec61bc437787650eb21d848e4807b26fe4d0c012802a81531c3c386863881471c3c3868ac701430cf46b7409b81365b3c0508d2d0de21c4400287630eb21c3473088d7111e092c67e8a4f19ca08440ef950d1a19028604d870f1a41026e387870d158e1bc438880050ec2566c9bf809b0d2e3604a338d5b0c66102c6bc409f8e1e395a04dc70f0e22001404d87170de21d84acd87ef1af61a6c2498c8d097235f46bc83c5013e1cdc43388d710ea223c22189fd12b233e204fcd792dda589a04dc6f10e2200143b0959b26fe026c388870d21e2235c334824b0cb6027c5b2409b8cd21c5c76886690e22001476786690ec21bc438880052b364dfc04d809f84de353c38682910495026e33486f10e2e1c4400287630eb21c34125865b16ba077c5b48ff914ad0206378876100fe02043504099818e1402045ccd103560d5441640898326001203cc687017101de1a68b16808b06440ca403b80fe020497d400581120d3405180a1008a00142bc803b013e01dc5f583671a8101de05186b1000a027c2bc823500ee0284022801500761cac86288d71066026405496bf01361b4403c81e9052a022c3a84079808a016403c409b8d6255bc3c8869d26e21bf404d85b3281902a6358956f0af21a5c12982550f221fec1bd819f0332103204cc6b10af208d400a855f13d2054437e841b0d361a84a528249015a09f404c90ba813f16b4002409983d2044c5954089807602f203bc6c5000900ee00287350bda1ab401d80770896450ca208da080ef001405185ed0d5a1cac01d80c32882113c00a870f00ee5a8c8444077a6de23240ff82f300961c0c2a98559076202a201dc5ed07c2086406181fb0b5a16a2002c0a101460164002803b00ee0f840618205045a07a40e9808901821cf486292991d861b741ef889481131cd46298c15133e092a03bc03b0142028c02280590e0a316404c866700ee239c47692ab112e224c38c8beb159e306c04f913e80ef02840518045002a324c05080a3008a) (ReplayFast.packedGroup 6 0x5ac4ad1839d0772235c419884300ca001456b8b3f19ea034464181b328d21c1445f8bbb2d620d342b2808b1611041e059810681b3036483f41b386420e740d981e9010608441dc88d7129a0fa4419917d00ca006c62941b38366167403241b380ca065419081578e6a055a0d8c34b02cf16140af412182ce0492032c12100ca02fc1dc88d7106607d45a3917d010506be2ad81248243048403241a9803a007c12c821c834f1c1445f8edb1729069617e8be11821067e002812507722364382908d043615ac5d385692dee2bd20cdcf1b04763cb20ccc095069a1adc13a82970c0e37a459041958d6e15f405e40a5877202920c9c63f0c9200e20c8d00b200e151479740cb81964654a834051a2fa427c0f48050804b00947b3418d804a0dfa0c4c02507590616012829e83070094327417f804a0932085c025021505ee0128a5082ef0094869416d804a2d82074c02501d105ae0128a9482cf00940e24165804a53d20afc02524f50576012957082ab00949e84151804a0e4a0a7c02512cd05260128edc827b0094328413b804a1e9a09ac025166104ce01291d0825f0094b3c411f804a5aea088c0252c5d043e0128f10821b00941424105804a55ea080c0252ab903f6012894681f70094a4a40f1804a4c7a076c025284d03ae01291ae81cb009408240db804a411a06cc0250f5102f6012909a80f30094871403f804a52ca01ec0250ed900e60128702806327eca3e402f814a1cd401581e90a7a1cd412592bd12c242e460b811714c100ae012803f0056029439a8211002600bc55e84d30072186c01881d903b60ce497a961d256e102c7a8932c80730094015803f005e2af426985ed0b06029439a821109fe0ce408f88c31662076c179402f804a004c01f85ed0056160c05281e90e6a084419d853509a600bc94c873d11ae230c4198b310446092a017c4d306761ab42f6821107ee0ffc30d8031005e07640ed92f52c3a08746d892b7096a4262018c3ff03fd00ae01f873500f20ce401f80a50a6a0fe48348eff00620f8469e858304224dbc0c4803921ca049405e88c31d12494c4af802b069600f205ec02520d2426427381b6807b0b6c01f803d014a07a410888c31f92418425e84db12be060c65580b502aa2f3493b8b36814b02f4092803f0ef20f7c2f6814b252e120c60b80a5007e4a5c2f6814b04221de41ef80bd024a120c06088df1162235482688d71132210c419873501b233d412580e51b29036638a80c30bda052c3bc8585252e2af46418ff706ae390c35c93890b0e587471d81ab049211a423a85e12d2a02ac089891b1715029601f92970bda052c3bc83df017a049424180a4818300148c1877f0e6d02f601f85ed029600140618daf0412112c1f0941903ca13bc012836918da2ab2052c0051a01016e2bb8124807f01ec0f082110cea016c39a80a506421004060918311ae223c01f83e91db2543406c8124807f084403d86750182460c46a904d11ae210c45a8321014a00fc06d80bd180e1ac4b4481cb17c5036e39a821100f619d4060918311aa20f446b8833014a0c84200805b0676001401f81e10b760d5c06d814f06fa3ff206dc3570e2a44ec48d81f7275e1ecc52493888183029403d8321000a00fc10886750e7a235c470884310b6030460c8bbf199e5ae4b748b6703d21ac41a6910918ad0306419881d181e29fc8018bb0817b00145bf8c1926022cd201fc07b03c214d4108807b00b6320c1f481e1017a00fc06086750e6a0c842008ed118fa036601f833b06fa2f847fe40c18e2a1c645ff40bd842201ec33a805b024a02940028c832a1a224c46f918313f22ffa052c07b0a6a078203dc0a500f6004c5b840a580b6057a03dc05b0106001407688d5107a235c419807b0e2a02f412d80c1014a304c9548c82818303b4470885b11aa20f482688d71066297c6768a6d1c8644eca049549053a08dc0f340bd800a01ec38a874b01da235c41988e110b6235482680bd14be33b45408a5514da390c89d838b29b63bbc0c38267059a0b1c253825103b902f638a800501da238442d88d5107a235c41980a51906304c9d789dd0276246a052c00501da235c419899b20062fa203dc0050149016e10880c101b2016c05f801500f602966158a91134233ea03dc025017e005407688d7111e0d2c3a5871500f62a0452a8fe314f216149f792ab00b21e7493d407b8e2a01ec0928ff9017901ee05f801501da235c46a883d209a210c29f80a50b76036c60982e700f6314206dc11701b5029600a80bf01da235c02c80a501ed016e29a8735117a084405f80c101b2016c09280db002a03b446f88b111aa413446b889901d63494072c58b1d660392075c8332276210c68b8b6b18c25a544658eb304c6150455a40e58ace162caf191e119564efc32c836506c6592426281b1034e21ec3fb925d0a961524272843e80b702fc060801501da235c419805b213e38fc5f4405b802a02fc29a80ed11ae210c46c88d50aea0364060811321b2016c1a59477028603946179259156a31a2072c0bf002a2a8c39a870501ca03c42a18c0b183e15bc07540f198924abc07540eda7365c4202dc535002a524402d40e5854a232c5a240db8e6a38fc45e40d981a21cd4009853c81a30094aac40c1817e2f4a05ec0bf19f1028e108867b0359009e333894f07be)))) (q (q (ReplayFast.packedGroup 6 0x47ca00fc01b0bda1ab439a801f00364e04002803518ca1ab42f6822513f61cd48d191b12c3a4fb416080e0806b001400d93810136001400d93810f9e17b401a89fb08a203aa01bc0052852020c0308ce2806b1ab439a801b0bda007e343811a802b001400d8735002a007c01585ed02964d1401a8080802b0054015c037010500564fd85ed017e052a002c735002a0014044802b0e5a00e402486ad0bda052c03e90e523622e7410e40398112005439a804900560224002807d268a06d2015c02b000900de10080a511ae20cc0d6801316e2560463340258036009201ac6871d8900960518e60803b0b2c5fe401b803a004c03d8025294e007401b8023003a009401a8f81006e0bc417283b911ae210c41985f30072022c00d88b905ea0bdc0f48113055615fc1a6806521de0924129808f068e468c0a180990075006e00d819e80773e0408386b10be628645ef93748073007401280351f021ac417882ef05ca1c041dc88d7106615cc05e80a7030a0e0c10f834d05ea0bdc0f48113053500de01a8701073a00742f98013006e2aac6924037806a009401b81950afa0bc43808731003a02541a6859d01d243ba01bc01d004a1abc0504025806a0bc417782e50772235482688d7113220cc00e85f3035a1cd4012803b0d5e055c15a941900920d842258015024a00dc4fa80d7010603dc2c083fb203900de0098b7526b62f5a012c01d00460ee446b8833003a004c01282ab03d20b440534025806a007400983b911ae009401b8aa3069a1ac41728843106617cc39a870518ce1e7c45f932b02ca22e4092917d03d20194124834117f213840274037806a00941dc88d7003a004c7c086b105e20bbc1728701000a5afc6c48249069a319c2c1884310661c143a78347117e050c45c8b0f213e46d46524025806a0bc417782e50e020ee446b8843003a17cc00987350aca016466992af00ba03bc01286b1069a4cac032879f049250fc1a38143161d00d601a804b01260d3435785f301da0494577800502021cc401c84df0772235c4478833003a004c03a8585012a43bc0898037127609c467d40938be600ec05a80c504a62a1203ac03500960d342f98731032a1abc01d8aef000a040400e873500ea567c114814901261a2404e91ad210641fc8f780650be604d4a6b409d8e6a04dca6e40758be606542be834d0d5e00ec07d8aef0702471403a82550292024c14680d880eb0d342f9873100720194659926707220272025c0350be6007457780ed0e6200e426f804b00ea1abc00e80a18e6a053c02440758772235c41982b480971abc2f98125000a0ee400e8013009500d601280350be603b45778731007217cc358801d024a137c0cf804f800a0ee40098cdb009709c469240358be603b457781010e6200e401286b11f020d344ab820504a605242bf80d1020e023c17085e5052d009600e80238e6a2b84024401d8be627ec356802f0e6249cc00e80c300462bbc07d803901da39749d6821d299646c405d81a8804700bc00e82e50772235c41980c303d20e7a00ec02f009e1ab41dc88d7106617cc39a8035003a0ff410c8227009607a487683a9004a008c2be87310d5a27ec2f98039014205fc0608221119e01d4b6640c18d5a457205dc5f30d9a08ac7ef40a189a21cc409b852917be457201ac735005e013c012857d0d5a27ec93985f3026602843bc812716b605ac04e80348143009493989fb0be6186c05082ef23460cbc94e40a18d5a27ec2be802524e604cc39885f30072055404ec15d119e310c03ac1510679009639886ad13f617cc6d7894f02360092027c6ad13f600bc93987310be6013c6d7894f023636dc03a802587822d6c114802480eb1cc405080f1061a0272027c02f009e030c03a81fd0182492c00280590772235c41980c303d209b41ce80bb034d030602780c300ea07f400f801d0d5a00bc39885f32996087415d915c80eb013c06186ad005e17cc0ab8129018201d2099c64504522302027c02f009e361a094d0e5024d013e3568277009d0376534917d14b90306309948f21ca03aa05fd36f21ca496a028d18311ae210c419806100a239da05cd58116e1022e0098c6680fb00142c1873520d202e410186b316f21a1c87284e7143a04ca039c01b005501b6361812480cb1ac414781290529017607782aa80270174009806480bb553c02e806d00ca078405f80050366096c95e8c0d19d231ec39b835711ae235447088c72936210c41e885b094e312c69896032b16410c8ce818103750176036805d0ae22b0c532405d80fa01b405f800517ee553c03680bf1906001438280c111ae235447088d91086413442d90df071604941618d0100ca1ac438a81cb1eca01742c3807280fb314c35383eb0ae21b64561806d873a022c7cf806d0366312a036c0650d6201b406e83b911ae20cc0d985fd00fa39dc17d407d877201f446b40dd8aca02f402c406d8e9e022c1dc88d7106600140d9870500da116445f8571176245f40f88afe80db022c1ce8f9f011606cc06e8569024a31ec03283b911c2216c46a904d1eca562c8ce806d0b0e06ac16186b91d2e081a06ec74f0772238442d88d5209a235c41981b300ca096c2fe870518f63d94ac5919d00da22fc25380dd030e0a840c5891f1171022e0d98ccd036651a400283b911ae1c1456b88bf1776) (q (ReplayFast.packedGroup 6 0x1454030807d2011018683187d50206035202cc00500224084025851908161c943a4875d00fa0184804812301210046002800300961d0c01b9009035a01d4a7e806900b2032405b87d705c20042034c005008619f4012810f1461016621180752045012e80980830c6e00de83187d5000a1d0430880e4805f02440394025800605847234007800a00943a3802b01123d6a001c0050a7200148a9806900862a2c001802f151d000e021807500b206b405e8003106220e4449800714ae512c0f68384800f0014003833114c201d45418747017a1e6c95086b50096025c065874d09c22a4c1ef80a52355000e00280bd000e0cc40218a6100ea2a0c03481ad0f364c3452b92a10d6a012c04b8a930006223405140038e3e06b410a84e10e9a1ad405e82e7107a03048d580370612045408c85e70bd2063c001402f800a06b4003874700ea134c017807f003610048194069800a01d402c834b035a001c19880bd0f3633346068a7d022e034406b893b2692012c07086a50caa338440d806916b9035e00280bd000e0cc46068a7d00ea333408b8ef081a31d4c37286e3292e02f204bc005000e0cc403a8096818300140038747017a40148ba91aa80d7001439081c129fd018e7ca80891f2500a6014800480bb577431b400b80ba02ea003c0050016018c8a9800680c7010c002806300d6002c0e381ab22a629f403a8a8300b202f4385938f01be23c42e286a5115a223c065406b953631c400581c700ea01646808005017a0ba43a7870b0f36045ca37909f024242d4af84063800a01d400581c700b20d2c05e879b19ea31841748063151a045c8ea8cbb00d6205468b40638016071c5458005017a01d467a80590e161e6c08b8063213e048485a86a5145902fea418ccc80c702f403a80091a7233d2028c07709e63d52005c00506961e6c1de8051017e0b8c03184d3000a02fc1a5879b077a0144171800b00c70d2c03a82ec801706b4002834b0f360ef402880bf05c60edc1598075070e03047af80d300c63924adc89e718de012c31b8a310a3214843708f5713b2407c7738e052036000453d8187093e002c10982468183014406e40bf800a01441a5879b076e01d406b80d109a6392405f84011992429c30886170f5609941588001035a39449c78e2b034605ec09c40bf800a035c068879b1c920d2c1de805109a60edc1598637017e03043eb81ad0002134c72880dd81a64e3a05fc00509a618dc290879b1c9238ac05f938f035a099435a964b26a9035e002805101ae0d2c3cd83bd266e001403a84010c6e14e428c80dd0842034c51840d7800a1e6c1a583b7077a014487c807501ae429c3d58e4c81af001406b89d900a20d2c3cd83bd266e485c1db90f900ea03a4312876702fa408c18040e9800a0d2c3cd83bd242e014499b86ff02fe18da06bc0050c46275a05fc4d3017e38ac2908636817f134c03a938f14624022028c0050f36036472486670696035c1db83bd05660d3c05e921705ba47a49ed918d00a220540a181130faa521c31b8a690a42542c09680be81c300143cd812081bb08047c98f5b2012133c80540d98a72001206bc0050f36043a065c0050f36256409040c380ce39ea060c07529f902fe0028851196e1d1c09f8f08817b010c52e400980122f3205dd39109a502e67c882411fc902be041901681533c0c0338f08814f00040548f071d5a020a027c05b009d02962f196568147037c4ac40a185b605840ad8a68813f064c18c811e80a302dc05a80af06960144971409d8122022e03390151e62151480840838106022a049c0931cf1026e2f689fb02d902668048089202501d629b8004802743940094051837a20da027c04900ea013c0288e6e8123024480d4093811239ea048d01f0a8a3cd2045c0672041018602481ae80bb1b3c030805d0ba50226214821080c7018c1084083885e0842040c673042101fe33c821080fb10d4108407b87c6084203bc53f20a101d62ae812480e7157c09240718ac60492032c44b02490186227812480bb16c409240518b560492027c5af0249012e2bc8124809313bc09240458b0a01da01dc4a3008900e603f80ca806f1c7c861403585e2042a017c3e7042100ae3a38f5c804b05a41084023840208443ea8e2b00be3e5a00fc5ad0249006e2618210802b4d9c1084005800a01c2009c6b307ea03d2002c083000a01cc00a4005800a007c00d801500260f8406181e900c2314a00fc01b24e90016009801507c2030c0f4800518e245f441d88e1000a009200dc02f0772235c419839d09f2004c00a83e1018607a401b808323ee0372009c01f002a001400d80130e6a2b1c6928c6700a2092a00fc023024a00ac00f80350036004c39a8ac718ce324c1aa8f4c803f15fc00f4035802a096c00d81ad0026344c6308c8b179a19c43db8fcf00c2307c0e8809e8057004c0028d24804715e400fc013002a0d34002801b0e6a2b1c6928c670496324c730835519a21a8c46b401580561cd4002801b1636398446b8833270207a400a81ad049645f416f935b168d005600f80230d5e0014009801f154600541dc88d7106606b439a87050092053c02c88bf010602e4a17401f802a001400d89fb0d5a17b49c082250f9e00d42c28c651152111c9b7801f069606c4a0990ef012202348d991a301fe4fb406290510c02) (ReplayFast.packedGroup 6 0x86039805e803b06b400180990652573c05695350eb61d743af80e100ea107c8ee811b23220084079806b003a01ca010c05f011e0d6200dc01b004200040018005095e026426d84d31d1204842f980e70b0a057c3578035015605e4831807700ca123a010c0010042000a00dc0010006006c010c75f069a02b4078807304021914144401b800a000400180990042006c1928327285a035c28e82ef0a42024431b80812746413c8da401b8002191400d40218002000c0028099004206840ce83250652195c69740218002000c00280990042012c03d863b0c8a190c07e8325285a18dc03b851d274601d40d7803d08e60052010c005000200840018099195d0086000801b8cae0f1a002c0250006000400280ad078e1d743af801b004214848c382f11bbe0454093807529ed008618c813c8037001428a83c6800b0044000800300f600ac08a80050036192c18f86371c560a1c011938f069a549200dc0030a2e233a002c01100560454000807b0006026404f8075003638ac29080c30282001200dc011271e006c010402b800201ec3ea86370a2a01ec3ea86370c96012c0088003013204bc0a2810f00d613ea012c3531d12020a004c00909a6011c0088117017d00860d693a701e6042c03980110bee4e3a000c02b035a00040108521009e41c2010c1ad005600040698011271e04b4058900d0096015a000c01100ce01d431b83c70f0a00947ca813f047201cc0108000805706b400183531d1203cc01f807500060264290851702ee00049d3802b0476009402e405788164dac0b3404f8006032409480ee807f020c0774003800601d404b80d90a421474acb807f00b2012c01f863701c63414a4e8401027203140598197184a013c04e805702e500fe03f80030a2e036404b8e8906a603cc09c803f1bd20a2202cc0030a42036402c8e89078d0166001809700b21d7c3ae80d92b2e441c06f407f800603640448e89220e565c04b807f00b21d743af80d080ff000c06c80891d1204e4084851701aa03cc269804b021e01fa044c0030a42025c1e38637009601ec30d8611022205740848139018a031c61286d7019e06b203fc68326de01fa040c09d00e101fe09980030146044414440078c6e0434003405b814a0f0a00ac4d30029002e269805b014a1abc032800a808f134caaf80108007000c06c81ad00ea01fc2c2808101e60d4c0868089008e1adc414408980f604cc70b8f06810301fc040807b07c200cc0398f068103006c00e804680ff134c035c0dd0021011e03980d300bd00ce09983e11dbe45ba00ec0f5029a39541e6936c80372e7c1004013808601f2001c0d90006134c008801b000203ec45b8dfb1b7206b405c80eb01d9000e00981ad0b0a036403f8003208237ec1198db9046227c405a80c9017200cc26d842301d2039431b8081001e1214057804b008e00f40b881631c560282001c5850006043c04a83e10d6e012c750802b15f25bf2001c00100fe01cc9128f07274e03a40728683003a439430d82152bba000c02ecfe901123f9a009c58501b202f401480fb01fe00740398013035a4e9c9b7861b00ba1614744806b24a6136c05d808d00ca01dc03a87128037006c0d68ce5042a303200dc01b05f206b2067c07f019d017e100805f023e3e1a0a3c4d3271e0042067c001298e033c074413f85b23fa2075c01b01d50246048807b29c903ae09f80eb181d00160338004828b01cc14440a781820c2c06d401d8d661a0a001c003003900ae00180a6800b00ac00240a18006028201cc0390009050e16b8004827f000c0d240ad815a0012013c003004d04de0018a88826304c40024133828a0012094c003107d049e0018d82824b000ca3f412380060b3c0024121800605ba08fc00302c104760a380048233122c0024115800656aa086c00319fd042e0018d10820f000c921410380060a0a07fcbbd000903ee656800481ef2f3c00240f580064bf2079c0031d5903c62db800481df290c00240ed80062f9a075c00317c103a60018b4081cb000c59740e180063e3206fc0032ca1005e001801681af3dac00240d180064e5a065d151000903068188004817b398c00240b792fa0012052c7930009028e3a0800481331c9c00240978e4a0012048c7230009020e001838080ff000c1be407d800629ba03dc67d000901ce00182da80d3000c19940618e8e001202cc749000901360018b4c80971d0c002402f869a043c0be803d011e4f8a012c61b250900861a6800320ba054a008c00500060044021804b009a00bc33e80d9004a3bec6888e550be208bc010402f800a012c02687432012004403a8043146201a404c8585081614640178488809b402403e90208097000c00881ad00964084122823f1fd6463c000404b800a000c03a80110e8601641a6810f0802279c30b8fb30416344414b4047890a0432017c159005d0046002804700ea004402580ab1c9206b402c810f0802279c664867d1ca235ac000404b8022011c03a8043009a012c1e392b31ff60092025c00500ea00443a1804b00b20d340878401199219f430b81ad05624d5202cc0430049012e4f3861b1ff6527486b4047800a01d47af80111cfe010c8048047013201f4290851920423b9c80f874301e624743f388750fbe047406f807b00d2102c326901a80230044810804b00b2))) (q (q (ReplayFast.packedGroup 5 0x39c07984d302460184052807505fa0c4c00e818d0402096c6f681ac803b0004030800301b203cc16440038006006600080a50a323ad409a830b01810056000801f0092029a008c00100320054008807500c2029404c82fd129e046401885ed0d5a49cc6c8811d0276418c013801d039a56f40828fa71992510403680510372115403793c5019a02a451380211e5a373c4998f26804303e48f387e70f92021c6fe8de31c3200ec710401d80020464030811d0bda009c4a7927320c6004409d801500a602946c893fd0d5a00c400c80d905fa07fc04d91ef0782096ca9092d109a6007c8d9803900ee03340d68de51cca066c02080850f9644dc8f380a88033000400a807500c201cc0929437020607f4ade894f0bda1a841e08a14802b00040308dae802302940ba400f8002036405283111eee01cc085802e801303640858143020e05ca003c0010622060c05b400580d20002001c00100c20f5a000c005000202f40018007002a2d5c05280f1001203dc66494670c22003c008846925f5003e0008005014a00540788d910006026400480bd01ee01e40038b5701b2144c30882ef03120de402480511992519c30b861b011611d465f8073001e0062004c001000a029400a80f11b2202f4001800716ae036400e84d3002200dc9c78009018500760018001000a02f400380150c2202645ad815d065500665b68a5716ca013427e8b28802b000405280030052369403a8005293a100408782590fb5002e0988076800f001400c802d000e01d42034007800e03642c2946c800f00b400c800500ea100a002c07501b200140898015000e18dc0d5800b0002036400d84db01ce3a2400180990a26012402881728017000c00080d9000a044c00a863709a6006c6fa84db01ce4b9c005801d063202f404c80790326563a00ec001017a000c04c80c1016e147428982bf065201e402a82f11f0a0d82005c0d900062c6400a8637000e06ac00281130002036400d84db01ce3a240b98077001500560028113000202940018eb517e2145428c80150202030401683d319360efc0388191025a004409180e702e5001600080d9014a000c00280931cf23ad428c8015025a040474080c107a6004473e83bf09a638e40364005800203640529023002a18dc00284d3031a1de200ac001017a016c321851901950016a7e800101b2029400a8007021e42fc0028062803716d425780ca800b036409b8020800303640028001003600740018023063a17cc0c480028047000c04c812b0a42199200ec01b000a00040018325003a0484085801100864e3c019819900410076021801d009601ec010810f028d) (ReplayFast.packedGroup 3 0x29740018a9b053201f4002811f000f1b545344005808629740018a9b00fa0114534400380060012000c0610001000e00080190012000c18880070a260302004c0010a3a0c4c06040038132006400785330002018403a80030022341400f800b250a12fc00482c8801f0004001807500224a1425f840100c2145c1078585001e06b2001c00100ea036405280030036048c26984db01ce008408080150016008c28980c1062200740c68172804703640018021002a040400580190246004400d84db01ce036c00382ef003a4d940b940218032026437e86ff000e00848b180c08043000400c80070006004406c801b09b6)) (q (ReplayFast.packedGroup 1 0x7b40034005800a010c0018a9b002629746d781e914d226741248016800b01d4001804314ba2a6c5418a8f0532001453e8a310ae20032002c043151e) (ReplayFast.packedGroup 0 0x10026000c0218a5d1536001452b81ad023e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43281 : (runProg 6 (evenMask 217) (s43281,get4 s43281 0) p43281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h76 h78 h84 h90 h93 h100 h107 h108 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s43281 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3471,(R Z7736 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4551,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1759 u100 100),(R Z5448 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2563,(R Z6993 u28 28),Z2563,Z2563⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3689,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R Z4862 u76 76),Z1114,Z1114⟩,⟨Z1966,Z5611,Z1966,Z1966⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7134 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3903 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R Z5149 u84 84),Z1358,Z1358⟩,⟨Z2161,(R (R Z5787 u56 56) u120 120),Z2161,Z2161⟩,⟨(R u121 Z2963 121),Z7275,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4251,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1603 u93 93),(R Z5321 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u126 Z2391 126),Z6710,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3247,Z7501,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3524,(R Z7761 u28 28),(R u65 Z24 65)⟩,⟨(R Z942 u3 3),Z4651,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u107 Z1808 107),(R (R Z5491 u56 56) u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2608,Z7034,Z2608,Z2608⟩⟩,⟨⟨(R u7 Z308 7),Z3750,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),(R Z5058 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R Z5655 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7165,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4006 u76 76),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1385,(R Z5195 u90 90),Z1385,Z1385⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R Z5854 u56 56) u120 120),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u121 Z3045 121),Z7337,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4340,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1641,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z1641,Z1641⟩,⟨Z2431,Z6900,Z2431,Z2431⟩,⟨Z3317,Z7539,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u4 Z982 4),(R (R Z4751 u76 76) u84 84),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1895 u53 53),(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2644,Z7068,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z328 71),Z3820,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2035,(R (R (R Z5699 u56 56) u100 100) u120 120),Z2035,Z2035⟩,⟨(R (R Z2848 u53 53) u56 56),Z7204,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4126 u84 84) u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1469 u30 30),(R Z5222 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2299,Z6202,Z2299,Z2299⟩,⟨(R u108 Z3105 108),Z7383,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z794,(R (R (R Z4412 u56 56) u93 93) u120 120),Z794,Z794⟩,⟨(R u1 Z1663 1),(R Z5390 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6922 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3355,(R Z7595 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3635,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨Z1082,(R (R (R Z4810 u56 56) u76 76) u120 120),Z1082,Z1082⟩,⟨Z1936,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1936,Z1936⟩,⟨Z2663,Z7092,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z344 7),Z3864,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5109 u84 84) u93 93),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),(R (R Z5740 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2942 57),Z7246,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u78 Z684 78),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1569,Z5270,Z1569,Z1569⟩,⟨(R Z2346 u125 125),Z6502,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3204 126),(R Z7450 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4494 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1713,(R Z5420 u93 93),Z1713,Z1713⟩,⟨Z2504,Z6957,Z2504,Z2504⟩,⟨Z3415,Z7660,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R Z7743 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4567,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1763,Z5457,Z1763,Z1763⟩,⟨Z2582,(R Z6998 u28 28),Z2582,Z2582⟩⟩,⟨⟨Z270,Z3694,Z270,Z270⟩,⟨Z1119,(R Z4884 u76 76),Z1119,Z1119⟩,⟨Z1972,(R (R Z5629 u56 56) u120 120),Z1972,Z1972⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7145,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3978 u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R Z5156 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2171,Z5821,Z2171,Z2171⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7285,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4267 u90 90) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,(R (R Z5329 u90 90) u93 93),Z1614,Z1614⟩,⟨Z2403,Z6887,Z2403,Z2403⟩,⟨(R Z3258 u125 125),Z7513,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,Z7769,(R u65 Z28 65)⟩,⟨Z958,Z4671,Z958,Z958⟩,⟨(R u4 Z1822 4),Z5497,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2613,Z7042,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z315 7),Z3756,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z5062 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z5662 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2790 62),Z7181,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z499,(R Z4018 u76 76),Z499,Z499⟩,⟨Z1390,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1390,Z1390⟩,⟨(R u107 Z2230 107),(R (R Z5867 u56 56) u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 Z3055 121),(R Z7343 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z754,Z4350,Z754,Z754⟩,⟨Z1646,(R Z5366 u90 90),Z1646,Z1646⟩,⟨Z2437,Z6905,Z2437,Z2437⟩,⟨Z3321,Z7559,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R (R Z4757 u76 76) u84 84),Z1023,Z1023⟩,⟨(R u117 Z1903 117),(R Z5536 u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2648,Z7073,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z332 71),Z3825,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1187,(R (R Z5087 u84 84) u90 90),Z1187,Z1187⟩,⟨(R Z2053 u56 56),Z5710,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2862 117),Z7216,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4138 u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u126 Z1541 126),(R Z5234 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2318,Z6342,Z2318,Z2318⟩,⟨Z3119,Z7412,Z3119,Z3119⟩⟩,⟨⟨Z804,Z4443,Z804,Z804⟩,⟨(R u1 Z1675 1),(R Z5397 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u108 Z2485 108),Z6926,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3373,Z7607,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3645,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R Z1097 u30 30),(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1951,(R Z5576 u93 93),Z1951,Z1951⟩,⟨Z2668,Z7100,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z368 71),Z3874,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),(R (R Z5751 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2946 57),(R Z7254 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4187 u84 84),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1578,(R (R Z5289 u56 56) u120 120),Z1578,Z1578⟩,⟨(R u62 Z2354 62),(R Z6538 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3208 126),Z7461,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z864,(R Z4506 u100 100),Z864,Z864⟩,⟨Z1726,(R Z5425 u93 93),Z1726,Z1726⟩,⟨(R u57 Z2522 57),Z6964,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3425,(R Z7690 u28 28),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3501,(R Z7748 u28 28),(R u1 Z16 1)⟩,⟨Z922,Z4587,Z922,Z922⟩,⟨Z1771,Z5466,Z1771,Z1771⟩,⟨Z2589,Z7009,Z2589,Z2589⟩⟩,⟨⟨(R u78 Z291 78),Z3710,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1125,(R Z4893 u76 76),Z1125,Z1125⟩,⟨Z1976,Z5637,Z1976,Z1976⟩,⟨(R u117 Z2755 117),Z7152,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z436,(R (R Z3986 u76 76) u90 90),Z436,Z436⟩,⟨Z1372,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1372,Z1372⟩,⟨Z2187,(R (R Z5836 u56 56) u120 120),Z2187,Z2187⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7309,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4284 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5334 u90 90) u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2411,(R Z6891 u28 28),Z2411,Z2411⟩,⟨(R Z3263 u125 125),(R Z7522 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,Z7801,(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R (R Z4698 u56 56) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1830,(R (R Z5506 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2629,Z7048,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z319 71),Z3762,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z5067 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7191,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z4027 u76 76),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1427,Z5209,Z1427,Z1427⟩,⟨(R u107 Z2235 107),Z6030,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u121 Z3059 121),(R Z7355 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z777,(R (R Z4374 u93 93) u100 100),Z777,Z777⟩,⟨Z1652,(R Z5372 u90 90),Z1652,Z1652⟩,⟨Z2441,Z6910,Z2441,Z2441⟩,⟨Z3328,Z7583,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3611,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1049 u53 53),(R (R Z4768 u76 76) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1914 117),(R Z5545 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2655,Z7079,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z336 7),Z3840,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1205 u56 56),(R Z5097 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2071,Z5725,Z2071,Z2071⟩,⟨(R u117 Z2866 117),Z7222,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4146 u84 84),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1554,(R Z5247 u100 100),Z1554,Z1554⟩,⟨Z2330,Z6406,Z2330,Z2330⟩,⟨(R u62 Z3181 62),Z7421,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4470 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R Z5402 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2489,Z6931,Z2489,Z2489⟩,⟨Z3380,Z7616,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z194,Z3656,Z194,Z194⟩,⟨Z1104,(R (R Z4842 u76 76) u100 100),Z1104,Z1104⟩,⟨Z1955,(R (R (R Z5585 u56 56) u93 93) u120 120),Z1955,Z1955⟩,⟨Z2675,Z7121,Z2675,Z2675⟩⟩,⟨⟨Z387,Z3878,Z387,Z387⟩,⟨(R u121 Z1277 121),(R (R Z5132 u84 84) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5766,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2951 121),Z7262,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4208 u100 100),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1586,(R (R Z5300 u56 56) u120 120),Z1586,Z1586⟩,⟨(R u62 Z2365 62),(R Z6563 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3231,Z7469,Z3231,Z3231⟩⟩,⟨⟨Z879,Z4516,Z879,Z879⟩,⟨Z1738,(R Z5430 u93 93),Z1738,Z1738⟩,⟨(R u121 Z2542 121),Z6973,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3441,Z7705,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3512,(R Z7753 u28 28),(R u65 Z20 65)⟩,⟨Z935,(R (R Z4638 u56 56) u120 120),Z935,Z935⟩,⟨(R (R Z1790 u3 3) u43 43),Z5472,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2599,Z7020,Z2599,Z2599⟩⟩,⟨⟨(R u7 Z302 7),Z3735,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1129,(R (R (R Z4901 u56 56) u76 76) u120 120),Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z5646,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2764 117),Z7158,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z460,(R (R Z3995 u76 76) u93 93),Z460,Z460⟩,⟨Z1378,(R Z5182 u84 84),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2220 107) 108),(R (R Z5844 u56 56) u120 120),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u57 Z3022 57),Z7326,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4311 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1637,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1637,Z1637⟩,⟨(R Z2427 u43 43),Z6895,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨(R u126 Z3302 126),(R Z7528 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3569,Z7826,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4723 u56 56) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1839 u44 44),(R Z5511 u93 93),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2638,(R Z7058 u28 28),Z2638,Z2638⟩⟩,⟨⟨(R u71 Z324 71),Z3780,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),(R (R (R Z5690 u56 56) u100 100) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2825,Z7197,Z2825,Z2825⟩⟩,⟨⟨(R Z540 u76 76),(R Z4042 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5216,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6142,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7365,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z782 u14 14),(R Z4384 u93 93),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1656,(R Z5377 u90 90),Z1656,Z1656⟩,⟨Z2451,Z6915,Z2451,Z2451⟩,⟨Z3341,(R Z7590 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3616,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1070 u93 93),(R (R (R Z4787 u76 76) u90 90) u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1927,(R Z5560 u93 93),Z1927,Z1927⟩,⟨Z2659,Z7086,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z3860,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z1229 u84 84),(R (R Z5102 u84 84) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2080 u120 120),Z5732,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2938 57),Z7240,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4162 u84 84),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1563,Z5261,Z1563,Z1563⟩,⟨Z2339,Z6422,Z2339,Z2339⟩,⟨(R u126 Z3200 126),(R Z7444 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4484 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2497 108),Z6940,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3386,Z7641,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3668,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R Z4853 u76 76),Z1108,Z1108⟩,⟨Z1961,Z5601,Z1961,Z1961⟩,⟨Z2682,(R Z7129 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u1 Z398 1),Z3882,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1312 u28 28),(R Z5141 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2136,(R (R Z5776 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u121 Z2956 121),Z7269,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z702 78),Z4226,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1598,(R (R Z5310 u56 56) u120 120),Z1598,Z1598⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6646,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨(R Z3235 u64 64),(R Z7491 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z887,Z4530,Z887,Z887⟩,⟨Z1755,Z5437,Z1755,Z1755⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6982 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3447,Z7716,Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3472,(R Z7739 u28 28),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),Z4559,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1760 u100 100),(R (R (R Z5451 u56 56) u100 100) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2566,(R Z6994 u28 28),Z2566,Z2566⟩⟩,⟨⟨Z247,Z3690,Z247,Z247⟩,⟨Z1115,(R (R (R Z4865 u56 56) u76 76) u120 120),Z1115,Z1115⟩,⟨Z1968,(R (R Z5614 u56 56) u120 120),Z1968,Z1968⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7138,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z3915,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1359,(R Z5150 u84 84),Z1359,Z1359⟩,⟨(R Z2162 u44 44),Z5788,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7276,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4256 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1604,(R (R (R Z5324 u56 56) u90 90) u120 120),Z1604,Z1604⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6884,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3254,(R Z7502 u28 28),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3525,(R Z7762 u28 28),(R u65 Z25 65)⟩,⟨(R Z943 u3 3),(R (R Z4663 u56 56) u120 120),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z1814 u100 100),Z5493,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2610,Z7038,Z2610,Z2610⟩⟩,⟨⟨(R u7 Z309 7),Z3752,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R (R Z5059 u84 84) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z5656 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7170,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4008 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1386,(R Z5197 u90 90),Z1386,Z1386⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R Z5860 u56 56) u120 120),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u121 Z3046 121),Z7338,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4342,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1642,(R (R Z5362 u90 90) u100 100),Z1642,Z1642⟩,⟨(R u107 Z2433 107),Z6901,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3318,Z7541,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u4 Z986 4),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1897 u53 53),(R (R Z5531 u93 93) u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2645,Z7069,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z329 71),Z3821,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R (R Z5083 u84 84) u90 90),Z1182,Z1182⟩,⟨Z2041,(R (R (R Z5705 u56 56) u100 100) u120 120),Z2041,Z2041⟩,⟨(R (R Z2849 u53 53) u56 56),Z7208,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨Z599,(R Z4130 u84 84),Z599,Z599⟩,⟨(R Z1470 u30 30),(R Z5224 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2308,Z6206,Z2308,Z2308⟩,⟨(R u108 Z3114 108),Z7386,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u78 Z798 78),(R Z4419 u93 93),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u1 Z1666 1),(R Z5391 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6923,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3357,(R Z7596 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3641,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1083,(R Z4811 u76 76),Z1083,Z1083⟩,⟨Z1937,(R Z5570 u93 93),Z1937,Z1937⟩,⟨Z2664,Z7093,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z362 71),Z3866,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2093 57),Z5742,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2943 57),(R Z7249 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1571,Z5271,Z1571,Z1571⟩,⟨(R Z2347 u125 125),Z6506,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u126 Z3205 126),(R Z7451 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4502 u56 56) u100 100) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1714,(R Z5421 u93 93),Z1714,Z1714⟩,⟨Z2507,Z6959,Z2507,Z2507⟩,⟨Z3417,Z7668,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3495,(R Z7745 u28 28),(R u1 Z13 1)⟩,⟨Z917,(R (R Z4578 u56 56) u120 120),Z917,Z917⟩,⟨(R Z1764 u100 100),Z5458,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2584,(R Z6999 u28 28),Z2584,Z2584⟩⟩,⟨⟨(R u78 Z287 78),Z3696,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1121,(R (R (R Z4886 u56 56) u76 76) u120 120),Z1121,Z1121⟩,⟨Z1973,Z5632,Z1973,Z1973⟩,⟨(R u117 Z2746 117),Z7147,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3980 u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1368,(R Z5165 u84 84),Z1368,Z1368⟩,⟨(R u108 Z2173 108),(R (R Z5825 u56 56) u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7290,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4271 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5330 u90 90) u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2404,Z6888,Z2404,Z2404⟩,⟨(R Z3259 u125 125),Z7515,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,Z7777,(R u65 Z29 65)⟩,⟨Z961,(R (R Z4683 u56 56) u120 120),Z961,Z961⟩,⟨Z1824,Z5498,Z1824,Z1824⟩,⟨Z2619,(R Z7043 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z316 7),Z3757,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5063 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),(R Z5664 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2792 62),Z7183,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z514 u3 3),(R Z4019 u76 76),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1391,(R Z5206 u90 90),Z1391,Z1391⟩,⟨(R u107 Z2232 107),(R (R Z5872 u56 56) u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7347,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z758,(R (R Z4358 u56 56) u120 120),Z758,Z758⟩,⟨Z1649,(R Z5367 u90 90),Z1649,Z1649⟩,⟨(R u107 Z2438 107),Z6906,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3322,(R Z7568 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3606,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,(R (R Z4762 u76 76) u84 84),Z1044,Z1044⟩,⟨(R u117 Z1905 117),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2649,Z7074,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z333 71),Z3830,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1193,(R (R Z5088 u84 84) u93 93),Z1193,Z1193⟩,⟨(R Z2054 u56 56),Z5711,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u117 Z2863 117),(R Z7217 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4139 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5241,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2319,Z6358,Z2319,Z2319⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7413 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z809 u76 76),Z4447,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1689 65),(R Z5398 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2486 108),Z6927,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3375,Z7612,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3647,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R Z1101 u30 30),(R (R Z4824 u76 76) u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1952,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1952,Z1952⟩,⟨Z2669,Z7102,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z369 71),Z3875,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1245 57),(R Z5126 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2117 121),Z5761,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),(R Z7255 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4191 u90 90),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1579,Z5292,Z1579,Z1579⟩,⟨(R u62 Z2356 62),(R Z6542 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3209 126),Z7463,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z866,(R Z4510 u100 100),Z866,Z866⟩,⟨Z1729,(R Z5426 u93 93),Z1729,Z1729⟩,⟨(R u121 Z2535 121),Z6965,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3427,(R Z7692 u28 28),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3503,(R Z7749 u28 28),(R u1 Z17 1)⟩,⟨Z924,Z4623,Z924,Z924⟩,⟨(R (R Z1787 u3 3) u43 43),Z5467,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2590,Z7011,Z2590,Z2590⟩⟩,⟨⟨Z292,Z3713,Z292,Z292⟩,⟨Z1126,(R (R (R Z4895 u56 56) u76 76) u120 120),Z1126,Z1126⟩,⟨Z1977,(R (R Z5640 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u117 Z2757 117),Z7153,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z440,(R Z3990 u76 76),Z440,Z440⟩,⟨Z1373,(R Z5177 u84 84),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5838,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3018,Z7314,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z725 7),(R Z4291 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1633,(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),Z1633,Z1633⟩,⟨(R Z2423 u43 43),Z6892,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨(R u126 Z3291 126),(R Z7523 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,Z7810,(R u65 Z33 65)⟩,⟨(R Z968 u84 84),(R (R Z4699 u56 56) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u4 Z1831 4),(R (R Z5507 u56 56) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2632,Z7050,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z320 71),Z3763,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R Z5681 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2815 126),(R Z7192 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z531,(R Z4030 u76 76),Z531,Z531⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5211,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2241 107),Z6031,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7356 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z778,(R Z4379 u93 93),Z778,Z778⟩,⟨Z1653,(R Z5374 u90 90),Z1653,Z1653⟩,⟨Z2443,Z6911,Z2443,Z2443⟩,⟨Z3333,Z7586,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1053 117),(R Z4771 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1919,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1919,Z1919⟩,⟨Z2656,Z7080,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z337 7),Z3854,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u56 56),(R (R (R Z5099 u56 56) u84 84) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2077 u100 100) u120 120),Z5726,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z2868,Z7224,Z2868,Z2868⟩⟩,⟨⟨(R u78 Z632 78),(R Z4150 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1555,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1555,Z1555⟩,⟨Z2332,(R Z6409 u28 28),Z2332,Z2332⟩,⟨(R u62 Z3182 62),Z7427,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4472 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2491 108),Z6934,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3382,Z7625,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3661,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),Z1105,Z1105⟩,⟨Z1956,(R Z5591 u100 100),Z1956,Z1956⟩,⟨Z2676,Z7122,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z389 1),Z3879,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5768,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2952 121),Z7265,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4212,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1588,Z5301,Z1588,Z1588⟩,⟨(R u126 Z2377 126),Z6594,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R Z3232 u64 64),Z7472,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z881,Z4523,Z881,Z881⟩,⟨Z1743,(R Z5431 u100 100),Z1743,Z1743⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6976,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3443,Z7707,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R Z7754 u28 28),(R u65 Z21 65)⟩,⟨(R Z938 u3 3),(R (R Z4639 u56 56) u120 120),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R (R Z1791 u3 3) u43 43),Z5482,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2602,Z7022,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z304 7),Z3737,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R (R Z5650 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7160,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z3996 u76 76) u93 93),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1379,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2221 107) 108),(R (R Z5850 u56 56) u120 120),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u57 Z3029 57),Z7330,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4316 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1638,(R (R Z5352 u90 90) u100 100),Z1638,Z1638⟩,⟨(R u107 Z2428 107),Z6896,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨(R u126 Z3303 126),(R Z7529 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3570,Z7830,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4724 u56 56) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,(R Z5515 u93 93),Z1871,Z1871⟩,⟨Z2640,Z7061,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z325 71),Z3782,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),(R Z5692 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2842,Z7199,Z2842,Z2842⟩⟩,⟨⟨Z547,(R Z4046 u76 76),Z547,Z547⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5219 u56 56) u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 Z2280 108),Z6149,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7370,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z783,(R Z4391 u93 93),Z783,Z783⟩,⟨Z1657,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1657,Z1657⟩,⟨Z2454,Z6917,Z2454,Z2454⟩,⟨Z3351,(R Z7591 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3619,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R (R Z4793 u76 76) u90 90),Z1076,Z1076⟩,⟨Z1928,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1928,Z1928⟩,⟨Z2660,Z7088,Z2660,Z2660⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z3861,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5104 u84 84) u93 93),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5735 u56 56) u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u57 Z2939 57),Z7241,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4163 u84 84),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1564,Z5262,Z1564,Z1564⟩,⟨(R Z2342 u125 125),Z6442,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3201 126),(R Z7445 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4486 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2498 108),Z6948,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3388,(R Z7644 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3670,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1109,(R Z4854 u76 76),Z1109,Z1109⟩,⟨Z1962,(R (R Z5605 u56 56) u120 120),Z1962,Z1962⟩,⟨Z2686,(R Z7130 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u1 Z401 1),Z3885,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5142 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2157 u44 44),Z5778,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z2957 121),Z7270,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z703 78),Z4227,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1600 u93 93),(R (R Z5311 u56 56) u120 120),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2386 126),Z6666,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3242,Z7494,Z3242,Z3242⟩⟩,⟨⟨Z897,Z4532,Z897,Z897⟩,⟨Z1756,Z5438,Z1756,Z1756⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6985,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3449,Z7725,Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3475,(R Z7741 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4560,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1761 u100 100),(R Z5453 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2572,(R Z6995 u28 28),Z2572,Z2572⟩⟩,⟨⟨(R Z268 u14 14),Z3691,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1116,(R Z4878 u76 76),Z1116,Z1116⟩,⟨Z1969,Z5615,Z1969,Z1969⟩,⟨(R (R Z2716 u84 84) u100 100),Z7142,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3927 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R Z5151 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2164 108),Z5817,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7278,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4263 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1605 u93 93),(R Z5325 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6885,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3255,Z7510,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3527,(R Z7766 u28 28),(R u65 Z26 65)⟩,⟨Z954,(R (R Z4664 u56 56) u120 120),Z954,Z954⟩,⟨Z1819,Z5494,Z1819,Z1819⟩,⟨Z2611,Z7039,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z310 7),Z3753,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1143 7),(R Z5060 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z5657 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2772,Z7176,Z2772,Z2772⟩⟩,⟨⟨Z493,(R Z4010 u76 76),Z493,Z493⟩,⟨Z1388,(R Z5198 u90 90),Z1388,Z1388⟩,⟨(R u107 Z2226 107),(R (R Z5861 u56 56) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7340,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4344,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1643,(R Z5363 u90 90),Z1643,Z1643⟩,⟨(R u107 Z2434 107),Z6902,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3319,Z7547,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u4 Z989 4),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1899,(R Z5532 u93 93),Z1899,Z1899⟩,⟨Z2646,Z7071,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z330 71),Z3823,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1183,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1183,Z1183⟩,⟨Z2048,(R (R (R Z5706 u56 56) u100 100) u120 120),Z2048,Z2048⟩,⟨(R Z2850 u56 56),Z7210,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z615,(R Z4131 u84 84),Z615,Z615⟩,⟨(R Z1471 u30 30),(R Z5229 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2310,Z6226,Z2310,Z2310⟩,⟨(R u108 Z3116 108),(R Z7401 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4422 u100 100),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u1 Z1672 1),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6924,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3359,Z7598,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3642,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1088,(R (R Z4815 u76 76) u93 93),Z1088,Z1088⟩,⟨Z1945,(R Z5571 u93 93),Z1945,Z1945⟩,⟨Z2665,Z7096,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z363 71),Z3868,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R (R Z5114 u84 84) u93 93),Z1235,Z1235⟩,⟨(R u57 Z2100 57),(R (R Z5744 u56 56) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2944 57),(R Z7250 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u78 Z687 78),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1572,(R (R Z5274 u56 56) u120 120),Z1572,Z1572⟩,⟨Z2348,Z6514,Z2348,Z2348⟩,⟨(R u126 Z3206 126),(R Z7452 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4503 u56 56) u100 100) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,(R Z5423 u93 93),Z1723,Z1723⟩,⟨(R u57 Z2509 57),Z6960,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3422,(R Z7688 u28 28),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3498,(R Z7746 u28 28),(R u1 Z14 1)⟩,⟨Z918,(R (R Z4579 u56 56) u120 120),Z918,Z918⟩,⟨Z1765,(R (R Z5461 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2585,(R Z7000 u28 28),Z2585,Z2585⟩⟩,⟨⟨(R u78 Z288 78),Z3707,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1123,(R Z4888 u76 76),Z1123,Z1123⟩,⟨Z1974,(R (R Z5635 u56 56) u120 120),Z1974,Z1974⟩,⟨(R u117 Z2748 117),Z7149,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3983 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1369,Z1369⟩,⟨(R u108 Z2175 108),(R (R Z5829 u56 56) u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7295,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4275 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5332 u90 90) u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2405,Z6889,Z2405,Z2405⟩,⟨(R Z3260 u125 125),Z7516,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,Z7780,(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R (R Z4684 u56 56) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u4 Z1825 4),(R (R Z5500 u56 56) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2620,Z7045,Z2620,Z2620⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3759,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1149 7),(R Z5065 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),(R Z5665 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7188,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R Z4020 u76 76),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1392,(R Z5207 u90 90),Z1392,Z1392⟩,⟨(R u107 Z2233 107),Z5947,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z3057 121),Z7351,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z764,(R (R Z4360 u56 56) u120 120),Z764,Z764⟩,⟨Z1650,(R Z5368 u90 90),Z1650,Z1650⟩,⟨(R u107 Z2439 107),(R Z6907 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3323,(R Z7578 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3609,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1046 u53 53),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1909 117),(R Z5541 u93 93),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2651,Z7075,Z2651,Z2651⟩⟩,⟨⟨Z334,Z3833,Z334,Z334⟩,⟨Z1196,(R (R Z5090 u84 84) u100 100),Z1196,Z1196⟩,⟨(R Z2055 u56 56),(R (R Z5714 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2864 117),Z7219,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z625,(R (R Z4142 u84 84) u100 100),Z625,Z625⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5244 u56 56) u120 120),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2320,Z6374,Z2320,Z2320⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7416,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z811,(R (R Z4459 u56 56) u120 120),Z811,Z811⟩,⟨(R u65 Z1692 65),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2487 108),Z6929,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3376,Z7613,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3649,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R Z1102 u30 30),(R Z4832 u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1953,(R Z5580 u93 93),Z1953,Z1953⟩,⟨Z2670,Z7104,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z370 71),Z3876,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R (R Z5127 u84 84) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),Z5762,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2948 57),Z7258,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4199 u93 93),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1584,(R (R Z5295 u56 56) u120 120),Z1584,Z1584⟩,⟨(R u62 Z2360 62),(R Z6549 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7466,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z875,(R Z4511 u100 100),Z875,Z875⟩,⟨Z1734,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6969,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3428,(R Z7695 u28 28),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3505,(R Z7751 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨Z926,Z4624,Z926,Z926⟩,⟨(R Z1788 u3 3),Z5468,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2596,Z7016,Z2596,Z2596⟩⟩,⟨⟨(R u78 Z293 78),Z3715,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1127,(R Z4896 u76 76),Z1127,Z1127⟩,⟨(R u7 Z1981 7),Z5642,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2758 117),Z7155,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z450,(R Z3992 u76 76),Z450,Z450⟩,⟨Z1375,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2217 107) 108),(R (R Z5840 u56 56) u120 120),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u57 Z3019 57),Z7320,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1634,(R (R Z5339 u90 90) u93 93),Z1634,Z1634⟩,⟨Z2425,Z6893,Z2425,Z2425⟩,⟨(R u126 Z3293 126),(R Z7524 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,Z7824,(R u65 Z34 65)⟩,⟨Z969,(R (R Z4700 u56 56) u120 120),Z969,Z969⟩,⟨(R u4 Z1834 4),(R (R Z5509 u93 93) u100 100),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2633,Z7051,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z321 71),Z3776,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5071 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),(R (R (R Z5684 u56 56) u100 100) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2816 126),Z7194,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u107 Z535 107),(R (R (R Z4038 u56 56) u76 76) u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5212,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6058,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3071,(R Z7357 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z779 u14 14),(R Z4380 u93 93),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1654,(R Z5375 u90 90),Z1654,Z1654⟩,⟨(R u107 Z2444 107),Z6912,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3337,(R Z7588 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3614,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u117 Z1056 117),(R Z4778 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,(R Z5549 u93 93),Z1924,Z1924⟩,⟨Z2657,Z7082,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z338 7),Z3858,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,(R Z5100 u84 84),Z1210,Z1210⟩,⟨(R Z2078 u100 100),(R (R Z5729 u56 56) u120 120),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2869,Z7225,Z2869,Z2869⟩⟩,⟨⟨(R Z651 u93 93),(R Z4152 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1557,(R Z5257 u100 100),Z1557,Z1557⟩,⟨Z2334,(R Z6410 u28 28),Z2334,Z2334⟩,⟨(R u62 Z3191 62),Z7437,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4474 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),(R Z5406 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2493 108),(R Z6936 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3384,Z7626,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3663,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1106,(R (R Z4847 u76 76) u100 100),Z1106,Z1106⟩,⟨Z1957,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1957,Z1957⟩,⟨Z2680,Z7123,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z392 1),Z3880,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5138 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2126 121),(R (R Z5771 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2953 121),Z7266,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4216,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1589,Z5302,Z1589,Z1589⟩,⟨(R u126 Z2380 126),Z6602,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R Z3233 u64 64),Z7481,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z882,Z4524,Z882,Z882⟩,⟨Z1744,Z5432,Z1744,Z1744⟩,⟨(R u121 Z2547 121),Z6980,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3445,Z7713,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R Z7757 u28 28),(R u65 Z22 65)⟩,⟨(R Z940 u3 3),(R (R Z4640 u56 56) u120 120),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u107 Z1802 107),(R (R Z5485 u56 56) u120 120),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2605,Z7024,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z305 7),Z3739,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R Z4903 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R (R Z5651 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7161,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R Z462 u14 14),(R Z3998 u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1381,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z5851 u56 56) u120 120),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u57 Z3031 57),Z7332,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4322 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1639,(R (R Z5356 u90 90) u100 100),Z1639,Z1639⟩,⟨Z2429,Z6898,Z2429,Z2429⟩,⟨(R u126 Z3306 126),(R Z7530 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3572,Z7834,(R u4 (R u1 Z38 1) 4)⟩,⟨Z977,(R (R Z4726 u56 56) u120 120),Z977,Z977⟩,⟨Z1893,(R Z5516 u93 93),Z1893,Z1893⟩,⟨Z2642,Z7063,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z326 71),Z3789,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R (R Z5077 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,(R (R (R Z5695 u56 56) u100 100) u120 120),Z2030,Z2030⟩,⟨Z2843,Z7200,Z2843,Z2843⟩⟩,⟨⟨(R u4 Z548 4),(R Z4047 u76 76),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5220,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6151,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7377,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u78 Z787 78),(R Z4399 u93 93),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1658,(R Z5380 u90 90),Z1658,Z1658⟩,⟨Z2458,Z6919,Z2458,Z2458⟩,⟨Z3352,(R Z7592 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3620,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1077,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z1077,Z1077⟩,⟨Z1931,(R Z5565 u93 93),Z1931,Z1931⟩,⟨Z2661,Z7089,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z342 7),Z3862,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5105 u84 84) u93 93),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2082 u100 100) u120 120),Z5736,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u57 Z2940 57),Z7243,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4170 u84 84),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1565,(R (R Z5265 u56 56) u120 120),Z1565,Z1565⟩,⟨(R Z2344 u125 125),Z6486,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3202 126),(R Z7446 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4488 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1706,Z1706⟩,⟨(R u108 Z2499 108),(R Z6949 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3390,(R Z7645 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3672,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1112,(R (R (R Z4856 u56 56) u76 76) u120 120),Z1112,Z1112⟩,⟨Z1963,Z5607,Z1963,Z1963⟩,⟨Z2694,(R Z7131 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u1 Z402 1),Z3886,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1341,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1341,Z1341⟩,⟨(R Z2159 u44 44),(R (R Z5780 u56 56) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z2961 121),Z7272,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4243 u56 56) u120 120),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1601 u93 93),(R (R Z5315 u90 90) u100 100),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u126 Z2388 126),Z6682,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3245,Z7496,Z3245,Z3245⟩⟩,⟨⟨Z909,(R (R Z4542 u56 56) u120 120),Z909,Z909⟩,⟨Z1757,(R (R Z5440 u56 56) u120 120),Z1757,Z1757⟩,⟨Z2560,Z6990,Z2560,Z2560⟩,⟨Z3469,(R Z7733 u28 28),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R Z7742 u28 28),(R u1 Z7 1)⟩,⟨(R Z915 u90 90),Z4564,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1762 u100 100),Z5454,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2581,(R Z6996 u28 28),Z2581,Z2581⟩⟩,⟨⟨(R Z269 u14 14),Z3692,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1118,(R (R (R Z4880 u56 56) u76 76) u120 120),Z1118,Z1118⟩,⟨Z1971,Z5616,Z1971,Z1971⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7143,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z424 65),Z3931,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2166 108),(R (R Z5820 u56 56) u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7284,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4266 u90 90) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,(R Z5326 u90 90),Z1606,Z1606⟩,⟨Z2401,Z6886,Z2401,Z2401⟩,⟨Z3257,(R Z7512 u28 28),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3528,(R Z7768 u28 28),(R u65 Z27 65)⟩,⟨Z956,Z4666,Z956,Z956⟩,⟨Z1821,(R (R Z5496 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2612,Z7040,Z2612,Z2612⟩⟩,⟨⟨(R u7 Z314 7),Z3754,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R (R Z5061 u84 84) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2789 62),Z7180,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z496,(R Z4012 u76 76),Z496,Z496⟩,⟨Z1389,(R Z5201 u90 90),Z1389,Z1389⟩,⟨(R u107 Z2228 107),(R (R Z5866 u56 56) u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 Z3048 121),Z7341,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4348,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1644,(R Z5365 u90 90),Z1644,Z1644⟩,⟨Z2435,Z6904,Z2435,Z2435⟩,⟨Z3320,Z7550,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z992 u28 28),(R (R (R Z4756 u76 76) u84 84) u100 100),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u117 Z1900 117),(R Z5535 u93 93),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2647,(R Z7072 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z331 71),Z3824,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1184,(R (R Z5086 u84 84) u90 90),Z1184,Z1184⟩,⟨Z2052,Z5709,Z2052,Z2052⟩,⟨(R Z2851 u53 53),Z7212,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z618,(R (R Z4136 u84 84) u93 93),Z618,Z618⟩,⟨(R Z1472 u30 30),(R (R (R Z5232 u56 56) u93 93) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2316,Z6322,Z2316,Z2316⟩,⟨(R u108 Z3117 108),Z7404,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u78 Z800 78),Z4442,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u1 Z1674 1),(R Z5396 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2482,Z6925,Z2482,Z2482⟩,⟨Z3372,Z7605,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3644,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1089,(R (R Z4821 u76 76) u93 93),Z1089,Z1089⟩,⟨Z1946,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1946,Z1946⟩,⟨Z2666,(R Z7097 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z364 71),Z3873,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),(R Z5121 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5750 u56 56) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2945 57),(R Z7252 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4182 u84 84),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1574,Z5276,Z1574,Z1574⟩,⟨(R u62 Z2351 62),Z6526,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3207 126),Z7454,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,(R Z5424 u93 93),Z1724,Z1724⟩,⟨(R u57 Z2521 57),(R Z6961 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3424,(R Z7689 u28 28),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3500,(R Z7747 u28 28),(R u1 Z15 1)⟩,⟨Z919,(R (R Z4580 u56 56) u120 120),Z919,Z919⟩,⟨Z1768,Z5463,Z1768,Z1768⟩,⟨Z2586,Z7003,Z2586,Z2586⟩⟩,⟨⟨(R u78 Z290 78),Z3708,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1124,(R (R (R Z4891 u56 56) u76 76) u120 120),Z1124,Z1124⟩,⟨Z1975,Z5636,Z1975,Z1975⟩,⟨(R u117 Z2749 117),Z7150,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3984 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1370,(R Z5172 u84 84),Z1370,Z1370⟩,⟨(R u108 Z2177 108),(R (R Z5835 u56 56) u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7301,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4283 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5333 u90 90) u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2409,Z6890,Z2409,Z2409⟩,⟨(R Z3261 u125 125),Z7520,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,Z7798,(R u65 Z31 65)⟩,⟨(R Z966 u84 84),Z4691,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u4 Z1828 4),Z5502,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2623,Z7046,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z318 71),Z3760,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z5066 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),(R Z5666 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7189,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R Z4022 u76 76),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨Z1393,(R Z5208 u93 93),Z1393,Z1393⟩,⟨(R u107 Z2234 107),Z6029,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7354 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z775,(R Z4371 u93 93),Z775,Z775⟩,⟨Z1651,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1651,Z1651⟩,⟨(R u107 Z2440 107),Z6909,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3326,Z7581,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3610,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1047 u53 53),(R (R Z4767 u76 76) u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1911 117),(R Z5544 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2652,Z7077,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z3835,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1203,(R Z5092 u84 84),Z1203,Z1203⟩,⟨Z2058,Z5716,Z2058,Z2058⟩,⟨(R u117 Z2865 117),Z7220,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4144 u84 84) u100 100),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1553,Z5246,Z1553,Z1553⟩,⟨Z2323,Z6394,Z2323,Z2323⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7418,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z814 1),Z4467,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5401 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2488,Z6930,Z2488,Z2488⟩,⟨Z3378,Z7615,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3651,(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨Z1103,(R (R (R Z4835 u56 56) u76 76) u120 120),Z1103,Z1103⟩,⟨Z1954,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1954,Z1954⟩,⟨Z2674,Z7105,Z2674,Z2674⟩⟩,⟨⟨(R Z386 u68 68),Z3877,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 Z1276 121),(R (R Z5128 u84 84) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5765 u56 56) u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2949 121),Z7260,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4203,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1585,Z5297,Z1585,Z1585⟩,⟨(R u62 Z2362 62),(R Z6562 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3211,Z7468,Z3211,Z3211⟩⟩,⟨⟨Z877,Z4515,Z877,Z877⟩,⟨Z1735,(R Z5429 u93 93),Z1735,Z1735⟩,⟨(R u121 Z2541 121),(R Z6972 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3430,Z7698,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R Z7752 u28 28),(R u65 Z19 65)⟩,⟨Z932,Z4627,Z932,Z932⟩,⟨(R (R Z1789 u3 3) u43 43),(R (R Z5470 u56 56) u120 120),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2598,Z7017,Z2598,Z2598⟩⟩,⟨⟨Z296,Z3733,Z296,Z296⟩,⟨Z1128,(R Z4897 u76 76),Z1128,Z1128⟩,⟨(R u7 Z1984 7),(R (R Z5644 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2761 117),Z7156,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z456,(R (R Z3994 u76 76) u93 93),Z456,Z456⟩,⟨Z1376,(R Z5181 u84 84),Z1376,Z1376⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5842,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u57 Z3020 57),(R Z7322 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1635,(R Z5346 u90 90),Z1635,Z1635⟩,⟨(R Z2426 u43 43),Z6894,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨(R u126 Z3294 126),(R Z7526 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨Z35,Z3568,Z7825,Z35⟩,⟨Z971,(R (R Z4722 u56 56) u120 120),Z971,Z971⟩,⟨(R u4 Z1837 4),(R Z5510 u93 93),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2635,Z7056,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z322 71),Z3778,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R Z5072 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),(R Z5687 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2818 126),Z7195,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4039 u56 56) u76 76) u120 120),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5215,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6094,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7364,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z780 u14 14),(R Z4383 u93 93),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1655,(R Z5376 u90 90),Z1655,Z1655⟩,⟨(R u107 Z2446 107),Z6914,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3339,(R Z7589 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3615,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1062 117),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1925,(R Z5550 u93 93),Z1925,Z1925⟩,⟨Z2658,Z7084,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z3859,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1222,(R Z5101 u84 84),Z1222,Z1222⟩,⟨(R (R Z2079 u100 100) u120 120),Z5730,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R Z2876 u120 120),Z7231,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4160 u84 84),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1560,Z5258,Z1560,Z1560⟩,⟨Z2336,(R Z6411 u28 28),Z2336,Z2336⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7442,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4476 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),(R Z5407 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2495,Z6939,Z2495,Z2495⟩,⟨Z3385,(R Z7633 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3665,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,(R (R Z4848 u76 76) u100 100),Z1107,Z1107⟩,⟨Z1960,(R Z5597 u100 100),Z1960,Z1960⟩,⟨Z2681,Z7126,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z395 1),Z3881,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5140 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),Z5772,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),Z7267,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z701 78),Z4224,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1597,(R (R Z5304 u56 56) u120 120),Z1597,Z1597⟩,⟨(R u126 Z2382 126),Z6622,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R Z3234 u64 64),Z7490,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z884,Z4528,Z884,Z884⟩,⟨Z1746,Z5433,Z1746,Z1746⟩,⟨(R u121 Z2548 121),Z6981,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3446,Z7715,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R Z7760 u28 28),(R u65 Z23 65)⟩,⟨(R Z941 u3 3),Z4647,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u107 Z1805 107),Z5488,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2607,Z7026,Z2607,Z2607⟩⟩,⟨⟨(R u7 Z306 7),Z3741,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R (R Z5057 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R Z5653 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7164,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4002 u76 76) u100 100),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1384,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5852,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u57 Z3033 57),(R Z7333 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4332,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1640,(R (R Z5357 u90 90) u100 100),Z1640,Z1640⟩,⟨Z2430,Z6899,Z2430,Z2430⟩,⟨(R Z3315 u120 120),Z7532,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3579,Z7848,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4727 u56 56) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1894 u53 53),(R (R (R Z5518 u56 56) u93 93) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2643,Z7065,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z327 71),Z3818,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R (R Z5078 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2031,(R Z5697 u100 100),Z2031,Z2031⟩,⟨(R (R Z2847 u53 53) u56 56),Z7202,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4124 u84 84),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1461,Z5221,Z1461,Z1461⟩,⟨Z2295,Z6162,Z2295,Z2295⟩,⟨(R u108 Z3103 108),Z7378,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u78 Z788 78),(R (R (R Z4411 u56 56) u93 93) u120 120),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1659,(R Z5381 u90 90),Z1659,Z1659⟩,⟨Z2463,Z6920,Z2463,Z2463⟩,⟨Z3353,(R Z7594 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3633,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1079,(R Z4807 u76 76),Z1079,Z1079⟩,⟨Z1935,(R Z5566 u93 93),Z1935,Z1935⟩,⟨Z2662,Z7090,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z343 7),Z3863,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1232 u120 120),(R (R Z5108 u84 84) u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2083,Z5737,Z2083,Z2083⟩,⟨(R u57 Z2941 57),Z7245,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4172 u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1566,Z5267,Z1566,Z1566⟩,⟨(R Z2345 u125 125),(R Z6494 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3203 126),(R Z7448 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4490 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R (R Z5419 u93 93) u100 100),Z1712,Z1712⟩,⟨Z2500,Z6952,Z2500,Z2500⟩,⟨Z3413,(R Z7650 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3675,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1113,(R Z4858 u76 76),Z1113,Z1113⟩,⟨Z1965,Z5610,Z1965,Z1965⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7132 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3895 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1352,(R Z5147 u84 84),Z1352,Z1352⟩,⟨(R Z2160 u44 44),(R (R Z5786 u56 56) u120 120),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u121 Z2962 121),Z7273,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z705,(R (R Z4244 u56 56) u120 120),Z705,Z705⟩,⟨(R Z1602 u93 93),(R Z5317 u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6702,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3246,Z7499,Z3246,Z3246⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4543 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1758,Z5442,Z1758,Z1758⟩,⟨Z2561,(R Z6992 u28 28),Z2561,Z2561⟩,⟨Z3470,(R Z7734 u28 28),Z3470,Z3470⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43281 ok43281)
