import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s31790 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12886040640) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 116560715481146) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 9150593983432754987092) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726093) (lf 828750301493461000) (lf 15906726093) (lf 15906726093))) (node (node (lf 1155085) (lf 116558433779736) (lf 1155085) (lf 1155085)) (node (lf 401455) (lf 819749698637578284) (lf 401455) (lf 401455)) (node (lf 6376005711) (lf 1130500272888872972) (lf 6376005711) (lf 6376005711)) (node (lf 9445854497302812360888) (lf 828753600833699860) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 29139004465171) (lf 837764092583575580) (lf 29139004465171) (lf 29139004465171)) (node (lf 1531963) (lf 7822257256844736544822) (lf 1531963) (lf 1531963)) (node (lf 66526426865689) (lf 134700912541728) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244321) (lf 828759099599880230) (lf 3244321) (lf 3244321))) (node (node (lf 10477894764999764770828) (lf 1053954470104891420) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4765294659) (lf 1026922978078392378) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 1103496269726875696) (lf 1876069) (lf 1876069)) (lf 3342675))) (node (node (node (lf 1597579) (lf 837764092583575559) (lf 1597579) (lf 1597579)) (node (lf 126456052375714) (lf 125357748158536) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912455598217) (lf 136347898544218) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523702351) (lf 101164197281800) (lf 8523702351) (lf 8523702351))) (node (node (lf 647215) (lf 1116976278525083672) (lf 647215) (lf 647215)) (node (lf 4362477613) (lf 8265096202707324796972) (lf 4362477613) (lf 4362477613)) (node (lf 5436448841) (lf 1103473178103300116) (lf 5436448841) (lf 5436448841)) (node (lf 8523604031) (lf 909808494495481876) (lf 8523604031) (lf 8523604031))) (node (node (lf 12282175635) (lf 6040223772) (lf 12282175635) (lf 12282175635)) (node (lf 1564735) (lf 8412616117599299239990) (lf 1564735) (lf 1564735)) (node (lf 745549) (lf 1103496268921569316) (lf 745549) (lf 745549)) (node (lf 3391789) (lf 8191210146121038413866) (lf 3391789) (lf 3391789))) (node (node (lf 1826975) (lf 1026943867054456860) (lf 1826975) (lf 1826975)) (node (lf 55531042086981) (lf 1035933474257322048) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041038983332) (lf 134705074077790) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309935))) (node (node (node (lf 9463472261) (lf 112159514902604) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 126458065109076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291233317385788735498) (lf 1103473177297993736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007251) (lf 8191020978444014092300) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 7822320290746845429784) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 102263037575220) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 1130531059751780372) (lf 6107586627) (lf 6107586627)) (node (lf 3514795) (lf 855768597501820954) (lf 3514795) (lf 3514795))) (node (node (lf 12416393365) (lf 864793387331960860) (lf 12416393365) (lf 12416393365)) (node (lf 106115691372719) (lf 8634103147273783115830) (lf 106115691372719) (lf 106115691372719)) (node (lf 123160269275294) (lf 1130512369261789222) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391803) (lf 936857586492899398) (lf 3391803) (lf 3391803))) (node (node (lf 123708011454623) (lf 109962706092076) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747289221) (lf 8634031099575349706824) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076843046387410583718) (lf 134703328460868) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3416479))) (node (node (node (lf 9740205138888510980100) (lf 128652189614186) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511141) (lf 15301853284) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 1130517864806744072) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523817079) (lf 855785093665898508) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027071633) (lf 426012) (lf 14027071633) (lf 14027071633)) (node (lf 12819308727) (lf 1008922871206674484) (lf 12819308727) (lf 12819308727)) (node (lf 134154714497172) (lf 1103472079396962336) (lf 134154714497172) (lf 134154714497172)) (node (lf 3260687) (lf 891800693055733792) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 1116998268757737500) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389089) (lf 8486403096093294919738) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214564843680) (lf 1103490771766001706) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3162439)) (node (node (lf 15235063971) (lf 15301640244) (lf 15235063971) (lf 15235063971)) (node (lf 127007083520195) (lf 954875277229064268) (lf 127007083520195) (lf 127007083520195)) (node (lf 136355080093924) (lf 1130525565817438282) (lf 136355080093924) (lf 136355080093924)) (lf 100064886702108)))) (node (node (node (node (lf 286731) (lf 737291) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 12483280954) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 8634112170965712289876) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906480301) (lf 828753600028393480) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017446539126980612) (lf 136349643374616) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 8633913990591875072044) (lf 4228243495) (lf 4228243495)) (node (lf 647243) (lf 1103490769752735756) (lf 647243) (lf 647243)) (node (lf 2056427) (lf 828759098391920660) (lf 2056427) (lf 2056427))) (node (node (lf 46732801155093) (lf 954857684640038940) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414162721943142426) (lf 8633913996089433210934) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426767385) (lf 1103473179177041956) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309861) (lf 8560081975002093977638) (lf 3309861) (lf 3309861))) (node (node (lf 6375612447) (lf 1008922871206674460) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 1116994970625966138) (lf 13356277955) (lf 13356277955)) (node (lf 13134550210374361710628) (lf 1130525564072607792) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3227993))) (node (node (node (lf 873787397950750852) (lf 116557561364532) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 58827831877675) (lf 13422805064) (lf 58827831877675) (lf 58827831877675)) (node (lf 936859236700815496) (lf 1053968765098475622) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 860209) (lf 5903624713299868942348) (lf 860209) (lf 860209))) (node (node (lf 1433745) (lf 7527091320773662916632) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 94566456442924) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085573321) (lf 134702523645972) (lf 123709085573321) (lf 123709085573321)) (node (lf 17248821441) (lf 7010483408616565243930) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282224787) (lf 136347495333916) (lf 12282224787) (lf 12282224787)) (node (lf 35738356211743) (lf 8412634131997808754742) (lf 35738356211743) (lf 35738356211743)) (node (lf 794653) (lf 1103509463061299236) (lf 794653) (lf 794653)) (node (lf 3260721) (lf 101166881636400) (lf 3260721) (lf 3260721))) (node (node (lf 35736342749213) (lf 1053967664244621340) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926681115943860034904068) (lf 1008911878103760960) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273252903) (lf 1103490773108179006) (lf 57731273252903) (lf 57731273252903)) (lf 3359091))) (node (node (node (lf 10000375941) (lf 123154631229530) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 15033172058) (lf 1417261) (lf 1417261)) (node (lf 927853687049044106) (lf 1130500272620437512) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023635) (lf 7010456379322219577356) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 918817892907712536) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 105561572507700) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 1130496975293464602) (lf 14295916691) (lf 14295916691)) (node (lf 3211529) (lf 6493992592248802672672) (lf 3211529) (lf 3211529))) (node (node (lf 88520954912905) (lf 102260621656092) (lf 88520954912905) (lf 88520954912905)) (node (lf 864796144299327646) (lf 1053942376819408950) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332690018385) (lf 1130517866820010022) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277119) (lf 999913478834339920) (lf 3277119) (lf 3277119))) (node (node (lf 123708011454609) (lf 123156845821996) (lf 123708011454609) (lf 123708011454609)) (node (lf 7822338331541218279556) (lf 1035937872303833160) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274597) (lf 1130514570432561222) (lf 7047274597) (lf 7047274597)) (lf 3441023))) (node (node (node (lf 900803498022609028) (lf 837753097467166744) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130304007577741) (lf 15704506474) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 1130525561388253192) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712130791) (lf 828747003763834900) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 13422362652) (lf 5570207763) (lf 5570207763)) (node (lf 12282388647) (lf 1117009263874179124) (lf 12282388647) (lf 12282388647)) (node (lf 1827027) (lf 1130496975696117792) (lf 1827027) (lf 1827027)) (node (lf 3195157) (lf 7010528450110397169700) (lf 3195157) (lf 3195157))) (node (node (lf 86871821664394) (lf 109957203165212) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115557171377) (lf 8633995063081749282874) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181475939) (lf 138000118513706) (lf 7181475939) (lf 7181475939)) (lf 3293511)) (node (node (lf 12013887651) (lf 1032244) (lf 12013887651) (lf 12013887651)) (node (lf 15503843527) (lf 954875279644983372) (lf 15503843527) (lf 15503843527)) (node (lf 136355080077512) (lf 1130525566220091472) (lf 136355080077512) (lf 136355080077512)) (lf 116553869918215)))) (node (node (node (node (lf 548899) (lf 15301640199) (lf 548899) (lf 548899)) (node (lf 10847144912192639614982) (lf 123158187999296) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745161) (lf 1026943867054456922) (lf 57730333745161) (lf 57730333745161)) (node (lf 876591) (lf 7231916385199915925512) (lf 876591) (lf 876591))) (node (node (lf 774698310208405636) (lf 9150359763266782461976) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702695) (lf 9150449846254446313516) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 1103496267310956556) (lf 14027448523) (lf 14027448523)) (node (lf 2056381) (lf 909828289731313684) (lf 2056381) (lf 2056381))) (node (node (lf 117108257235091) (lf 1116987273641295900) (lf 117108257235091) (lf 117108257235091)) (node (lf 9224227824150620029082) (lf 864791190053584950) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103972048137830297449857048) (lf 1130500274499485732) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3260711) (lf 909828290939273254) (lf 3260711) (lf 3260711))) (node (node (lf 10805829787) (lf 1117009263874179100) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 918839883140268096) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 134703329247300) (lf 125909316706469) (lf 125909316706469)) (lf 3277151))) (node (node (node (lf 2483101701) (lf 102263910252602) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 125358016593996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 1130480481410842632) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 6493920523659648335884) (lf 974947) (lf 974947))) (node (node (lf 1695883) (lf 819738703521300504) (lf 1695883) (lf 1695883)) (node (lf 105564995960976) (lf 100061598367796) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085524113) (lf 1130511268542185492) (lf 123709085524113) (lf 123709085524113)) (node (lf 3252619) (lf 7010528444612839030810) (lf 3252619) (lf 3252619))) (node (node (lf 1253401) (lf 900819985864507420) (lf 1253401) (lf 1253401)) (node (lf 69823216705567) (lf 9150539923744552026166) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826911) (lf 1130500274633703462) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 8191210149419573297200) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293661) (lf 126452293746716) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289283) (lf 1053947874377547840) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805324288199) (lf 134702925807678) (lf 135805324288199) (lf 135805324288199)) (lf 3408249))) (node (node (node (lf 13221666949) (lf 136348770959450) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 16643981402) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053955576127045770) (lf 1130507969201946632) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2056371) (lf 7010483400919983849484) (lf 2056371) (lf 2056371))) (node (node (lf 9731940489) (lf 8486457120597125791768) (lf 9731940489) (lf 9731940489)) (node (lf 169328347742228) (lf 1026930672914726964) (lf 169328347742228) (lf 169328347742228)) (node (lf 5704933445) (lf 1130507970409906202) (lf 5704933445) (lf 5704933445)) (node (lf 3326217) (lf 792721501253402656) (lf 3326217) (lf 3326217))) (node (node (lf 828750302635262088) (lf 102263037575196) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1581121) (lf 7822284280641524072506) (lf 1581121) (lf 1581121)) (node (lf 6510223393) (lf 1103509463195516966) (lf 6510223393) (lf 6510223393)) (node (lf 3440961) (lf 891817185730150462) (lf 3440961) (lf 3440961))) (node (node (lf 8265006124671624741008) (lf 136350985551916) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8412670172896167501956) (lf 8634085142770878251080) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8121032805) (lf 138001997561926) (lf 8121032805) (lf 8121032805)) (lf 10200743947))) (node (node (node (lf 106507) (lf 83568923738136) (lf 106507) (lf 106507)) (node (lf 8707655931444491223180) (lf 918828887084269612) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963875027697860) (lf 1130484879725854732) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16577781943) (lf 828750302298767380) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 15033171996) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 126450683035700) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023647) (lf 138001058627616) (lf 2023647) (lf 2023647)) (node (lf 3490073) (lf 7305703376888051138596) (lf 3490073) (lf 3490073))) (node (node (lf 18143888236557) (lf 1053952271081603100) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197630113) (lf 8486457139288823463994) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772459235) (lf 138001058758704) (lf 15772459235) (lf 15772459235)) (lf 3244363)) (node (node (lf 55528894275619) (lf 116560447045686) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166964805) (lf 9150621000632472748108) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307900137643) (lf 134705744511064) (lf 130307900137643) (lf 130307900137643)) (lf 123154631229468)))) (node (node (node (node (lf 1335429) (lf 15704612970) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 112163608428616) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107132035271) (lf 125352782102618) (lf 128107132035271) (lf 128107132035271)) (node (lf 1040431) (lf 8560081958509419560968) (lf 1040431) (lf 1040431))) (node (node (lf 253969) (lf 954846689523826712) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 8265042159511796252716) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 1130488178797658132) (lf 14966972619) (lf 14966972619)) (node (lf 2007277) (lf 855765298966937620) (lf 2007277) (lf 2007277))) (node (node (lf 116558434312338) (lf 105557411659804) (lf 116558434312338) (lf 116558434312338)) (node (lf 12953559227) (lf 9150449851752004452406) (lf 12953559227) (lf 12953559227)) (node (lf 6107521051) (lf 1103490771363348516) (lf 6107521051) (lf 6107521051)) (node (lf 3195179) (lf 1044936279760633894) (lf 3195179) (lf 3195179))) (node (node (lf 1302683) (lf 126450683035676) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 9150539929242110165056) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 134704134553680) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3539301))) (node (node (node (lf 4630618117) (lf 105562445135936) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 13691240524) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829979639883) (lf 1103469878763061256) (lf 58829979639883) (lf 58829979639883)) (node (lf 1666396739890462770) (lf 7305577262904345001996) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 927837191354318986) (lf 9150422813661565763608) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3959857203) (lf 954865381221548084) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322190992) (lf 1130517865612050452) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326211) (lf 855785094605422618) (lf 3326211) (lf 3326211))) (node (node (lf 48930482233353) (lf 1026920777309929500) (lf 48930482233353) (lf 48930482233353)) (node (lf 96114251522628260181950494) (lf 1053942375477100598) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12913288357932668928030) (lf 1130507971215212582) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3408183) (lf 936853188446388286) (lf 3408183) (lf 3408183))) (node (node (lf 87046200935750735069642768) (lf 11543150636) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377215173) (lf 8633995070778330677320) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805189808295) (lf 1130531062570352702) (lf 135805189808295) (lf 135805189808295)) (lf 3506553))) (node (node (node (lf 581639) (lf 1035951068926492768) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 136354475212896) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 1130512367248523272) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224480056518695862450) (lf 7010528436916257636364) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715081) (lf 83571340165144) (lf 10805715081) (lf 10805715081)) (node (lf 1396180759362289702) (lf 954875276826345524) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 5704818709) (lf 1130517866014703642) (lf 5704818709) (lf 5704818709)) (node (lf 3326221) (lf 7674701306558673305632) (lf 3326221) (lf 3326221))) (node (node (lf 32437539397651) (lf 105559156588572) (lf 32437539397651) (lf 32437539397651)) (node (lf 175926222913568) (lf 8633941019886220738618) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345375905) (lf 138001058709546) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195205) (lf 999903577189843006) (lf 3195205) (lf 3195205))) (node (node (lf 2886000675) (lf 12885426228) (lf 2886000675) (lf 2886000675)) (node (lf 12027736542807803314182) (lf 8634112164368642523208) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108608659657) (lf 1130531063107223622) (lf 128108608659657) (lf 128108608659657)) (lf 229387))) (node (node (node (lf 1155211) (lf 1116976278524887064) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 7084369473998944649260) (lf 1433647) (lf 1433647)) (node (lf 1062963875027648652) (lf 1130493675819008012) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 206716307161192) (lf 6493992585651732906004) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013756563) (lf 16643981340) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 1035953265466703924) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769429) (lf 1130512368859136032) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 855785095276511268) (lf 3277083) (lf 3277083))) (node (node (lf 1946378253) (lf 112156226453532) (lf 1946378253) (lf 1946378253)) (node (lf 9445602264933595480224) (lf 1035930175722438714) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007363) (lf 1103490772168654896) (lf 15504007363) (lf 15504007363)) (lf 3211601)) (node (node (lf 125905692565667) (lf 128655075131446) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 1053958868151517268) (lf 44535120453641) (lf 44535120453641)) (node (lf 1126029664986939562) (lf 6493920521460625080328) (lf 1126029664986939562) (lf 1126029664986939562)) (lf 11543863340))))) (node (node (node (node (node (lf 286725) (lf 13422911560) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 12482986042) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120437257) (lf 1008922873220038740) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726061) (lf 720650713075810312) (lf 15906726061) (lf 15906726061))) (node (node (lf 42334217805837) (lf 10201284632) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 7084387488397454164012) (lf 3154468903) (lf 3154468903)) (node (lf 663631) (lf 134702523580428) (lf 663631) (lf 663631)) (node (lf 1153058410315284664) (lf 6494019607249497178132) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46731190509587) (lf 864785690750451740) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638576050203) (lf 837769592289312822) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769417) (lf 1103503965234642976) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277089) (lf 7231916401692590342182) (lf 3277089) (lf 3277089))) (node (node (lf 1302559) (lf 1117004865827602460) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 8634112156672061128762) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 1130517867491098672) (lf 57731139018789) (lf 57731139018789)) (lf 3391829))) (node (node (node (lf 1335443) (lf 1026915279751708679) (lf 1335443) (lf 1335443)) (node (lf 126456052433063) (lf 126457259802696) (lf 126456052433063) (lf 126456052433063)) (node (lf 128106595131529) (lf 9150621013826612281444) (lf 128106595131529) (lf 128106595131529)) (node (lf 8523669583) (lf 999900281473581064) (lf 8523669583) (lf 8523669583))) (node (node (lf 81605370723245044590002182) (lf 83571339853848) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 8486457131592242069548) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553310987325458780586000) (lf 1130496974890811412) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1720444884563509310) (lf 936830092259754004) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1253523) (lf 123151745187868) (lf 1253523) (lf 1253523)) (node (lf 35738356244535) (lf 8633977046484216512566) (lf 35738356244535) (lf 35738356244535)) (node (lf 745501) (lf 1130517866685792292) (lf 745501) (lf 745501)) (node (lf 3178801) (lf 882806693846089776) (lf 3178801) (lf 3178801))) (node (node (lf 14966841503) (lf 1035951066443415580) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 1053947873035239488) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 138003608961118) (lf 1892455) (lf 1892455)) (lf 3408241))) (node (node (node (lf 10000343173) (lf 1117004867103031372) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695816810634) (lf 128657088397396) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 113813212455107) (lf 1130494775062216712) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007219) (lf 8559955859918876213260) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 8265042148516679974936) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 105559156588596) (lf 12282388643) (lf 12282388643)) (node (lf 12470404363979179180050) (lf 1130491477735243802) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3547567) (lf 8191210137324945391642) (lf 3547567) (lf 3547567))) (node (node (lf 10805780617) (lf 900822184887795740) (lf 10805780617) (lf 10805780617)) (node (lf 105015911309487) (lf 1026920779055136822) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 1103492970520854566) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 108863999901766) (lf 3440955) (lf 3440955))) (node (node (lf 106113677861009) (lf 112161729380396) (lf 106113677861009) (lf 106113677861009)) (node (lf 125907840311429) (lf 9150539933640156676168) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108013067185733798) (lf 138001863344196) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3359103))) (node (node (node (lf 9740205143286557491204) (lf 10200776728) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390243469) (lf 128658296356966) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 134699301928968) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147495) (lf 101164465717260) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 12214255644) (lf 14027202705) (lf 14027202705)) (node (lf 12416639143) (lf 1026937269984591924) (lf 12416639143) (lf 12416639143)) (node (lf 1098995421161226388) (lf 1130493677161185312) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293455) (lf 909815091565248544) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 105561572507676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691323553) (lf 900822188511789114) (lf 106115691323553) (lf 106115691323553)) (node (lf 140752589553824) (lf 1130512369530224682) (lf 140752589553824) (lf 140752589553824)) (lf 3211591)) (node (node (lf 11476983971) (lf 15435874356) (lf 11476983971) (lf 11476983971)) (node (lf 13893181639) (lf 8265096220299510841420) (lf 13893181639) (lf 13893181639)) (node (lf 128108541542600) (lf 1103509465611436106) (lf 128108541542600) (lf 128108541542600)) (lf 105557411463175)))) (node (node (node (node (lf 548875) (lf 1138778) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 112163071557696) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333810761) (lf 1035944470984310868) (lf 57730333810761) (lf 57730333810761)) (node (lf 876647) (lf 765686709349597192) (lf 876647) (lf 876647))) (node (node (lf 81000834017453136398098442) (lf 7379472332187444281368) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 385063) (lf 837764097147093036) (lf 385063) (lf 385063)) (node (lf 6375989319) (lf 1130512367516958732) (lf 6375989319) (lf 6375989319)) (node (lf 2056379) (lf 792714904183635988) (lf 2056379) (lf 2056379))) (node (node (lf 46732801187861) (lf 94564040146972) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276715) (lf 9150422830154240180278) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691792317210304249880) (lf 1103475378200330276) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3162407) (lf 855785095410728998) (lf 3162407) (lf 3162407))) (node (node (lf 4228112411) (lf 1026937269984591900) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 900825484630753344) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 1103509463866605616) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3277145))) (node (node (node (lf 1089541) (lf 9328869428) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 116561923440716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044945627757707400) (lf 1117019159881777254) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 663601) (lf 6051198665889813790732) (lf 663601) (lf 663601))) (node (node (lf 1695889) (lf 7822239225953552613400) (lf 1695889) (lf 1695889)) (node (lf 105564995961004) (lf 9150593961442522431532) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085556937) (lf 138001058529300) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303889002688) (lf 720660608680460314) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1499283) (lf 8456142876) (lf 1499283) (lf 1499283)) (node (lf 69823350956087) (lf 954863182601158710) (lf 69823350956087) (lf 69823350956087)) (node (lf 696397) (lf 1103475378334548006) (lf 696397) (lf 696397)) (node (lf 3309873) (lf 1044936280431722544) (lf 3309873) (lf 3309873))) (node (node (lf 35736342732825) (lf 125352782102556) (lf 35736342732825) (lf 35736342732825)) (node (lf 112713432342723) (lf 8634103152771341254720) (lf 112713432342723) (lf 112713432342723)) (node (lf 6912794663) (lf 1130512370872401982) (lf 6912794663) (lf 6912794663)) (lf 3391859))) (node (node (node (lf 11074117765) (lf 125353654517850) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 15301640282) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 134702523547656) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023603) (lf 693631314334793740) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 954846689926742040) (lf 3288604689) (lf 3288604689)) (node (lf 837769598262853778) (lf 918844280247222324) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728707) (lf 1130500273828397082) (lf 1728707) (lf 1728707)) (node (lf 3227913) (lf 738678305724858400) (lf 3227913) (lf 3227913))) (node (node (lf 101715631349909) (lf 1008908577555300380) (lf 101715631349909) (lf 101715631349909)) (node (lf 864796144299262110) (lf 1116992771602710582) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690018337) (lf 134701315194918) (lf 53332690018337) (lf 53332690018337)) (node (lf 3350935) (lf 122058139484248) (lf 3350935) (lf 3350935))) (node (node (lf 864779649745617040) (lf 125355869110316) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8412634141899923931268) (lf 1117002666804461640) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 1103496271203270726) (lf 66527500755045) (lf 66527500755045)) (lf 3539327))) (node (node (node (lf 109960827576452) (lf 864774695634042904) (lf 109960827576452) (lf 109960827576452)) (node (lf 103915460010125) (lf 819749693805723692) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 1103509461182251016) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040055) (lf 7010456383720266088468) (lf 2040055) (lf 2040055))) (node (node (lf 1220755) (lf 13690830876) (lf 1220755) (lf 1220755)) (node (lf 12819292327) (lf 116556688949300) (lf 12819292327) (lf 12819292327)) (node (lf 1728711) (lf 1103478676466827296) (lf 1728711) (lf 1728711)) (node (lf 3227925) (lf 828759099465662500) (lf 3227925) (lf 3227925))) (node (node (lf 102264984453258) (lf 1008916274136809500) (lf 102264984453258) (lf 102264984453258)) (node (lf 106115557105825) (lf 918836587021303866) (lf 106115557105825) (lf 106115557105825)) (node (lf 6778806339) (lf 1130525563669954602) (lf 6778806339) (lf 6778806339)) (lf 3342663)) (node (node (lf 15235113123) (lf 102266795671606) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177416278210) (lf 1117004865827717196) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1925227) (lf 1103509466014089296) (lf 1925227) (lf 1925227)) (lf 116553869918219)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301959780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 125357211287616) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455614661) (lf 1053965465221333082) (lf 114912455614661) (lf 114912455614661)) (node (lf 1040487) (lf 7305703361494888349704) (lf 1040487) (lf 1040487))) (node (node (lf 918813498284261508) (lf 819738698689445912) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819243183) (lf 864785694911365164) (lf 12819243183) (lf 12819243183)) (node (lf 14027448519) (lf 1130517865075179532) (lf 14027448519) (lf 14027448519)) (node (lf 2105589) (lf 936849887495585812) (lf 2105589) (lf 2105589))) (node (node (lf 117108257235077) (lf 94566456066076) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224227824150619963546) (lf 8265006136212335362102) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376087579) (lf 134702523777060) (lf 6376087579) (lf 6376087579)) (node (lf 3309863) (lf 936849888703545382) (lf 3309863) (lf 3309863))) (node (node (lf 1319071) (lf 116556688949276) (lf 1319071) (lf 1319071)) (node (lf 14161600707) (lf 954868680159297600) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132933) (lf 134703463465030) (lf 130307766132933) (lf 130307766132933)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 1053944576715079738) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 126457528238156) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033081294923) (lf 1103463281693196296) (lf 50033081294923) (lf 50033081294923)) (node (lf 974899) (lf 828743704692031500) (lf 974899) (lf 974899))) (node (node (lf 1433759) (lf 7084387477402337886232) (lf 1433759) (lf 1433759)) (node (lf 105564995944592) (lf 100064014286900) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322191048) (lf 1130512368053829652) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3260675) (lf 765696604954247194) (lf 3260675) (lf 3260675))) (node (node (lf 18143619751945) (lf 918834384642424860) (lf 18143619751945) (lf 18143619751945)) (node (lf 96111964126363120197550110) (lf 954863185017077814) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701915) (lf 134702523793446) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473717) (lf 8560145030894435418160) (lf 3473717) (lf 3473717))) (node (node (lf 35736342700049) (lf 1117021358502264860) (lf 35736342700049) (lf 35736342700049)) (node (lf 125908377182403) (lf 1116998269160849472) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805324288167) (lf 138001460691006) (lf 135805324288167) (lf 135805324288167)) (lf 3424633))) (node (node (node (lf 13221798021) (lf 8456454151) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458404) (lf 1032282) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1679437) (lf 1103489669972656136) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 720652912099065868) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 8634031073187070640152) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 1035937872303685684) (lf 1499191) (lf 1499191)) (node (lf 5973385285) (lf 1130511268944838682) (lf 5973385285) (lf 5973385285)) (node (lf 3178765) (lf 8560081971703559094304) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 900825483422728220) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 864793389076840506) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 1130531060959739942) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522881) (lf 909831584239665214) (lf 3522881) (lf 3522881))) (node (node (lf 1335331) (lf 11543756844) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 9150593976835685220424) (lf 1630279) (lf 1630279)) (node (lf 7047258185) (lf 1103503967784779846) (lf 7047258185) (lf 7047258185)) (lf 83572212269080))) (node (node (node (lf 221195) (lf 1026904284635299864) (lf 221195) (lf 221195)) (node (lf 8707709976289488486540) (lf 94564040212524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 936861435992506508) (lf 1130488178260787212) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023607) (lf 7010483405318030360596) (lf 2023607) (lf 2023607))) (node (node (lf 1269907) (lf 15301640220) (lf 1269907) (lf 1269907)) (node (lf 136901614297241) (lf 136347495645236) (lf 136901614297241) (lf 136901614297241)) (node (lf 2023623) (lf 1130507970812559392) (lf 2023623) (lf 2023623)) (node (lf 3162395) (lf 7674638258362913259556) (lf 3162395) (lf 3162395))) (node (node (lf 2214830107) (lf 1117002666804314140) (lf 2214830107) (lf 2214830107)) (node (lf 7121298999747529801888) (lf 8634031091878768312378) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15369789635) (lf 1130507971886301232) (lf 15369789635) (lf 15369789635)) (lf 3293515)) (node (node (lf 29140078338053) (lf 12214550582) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259987013) (lf 1008922871206723668) (lf 57729259987013) (lf 57729259987013)) (node (lf 129207851638955) (lf 1103509466953613406) (lf 129207851638955) (lf 129207851638955)) (lf 128652189450268)))) (node (node (node (node (lf 1597573) (lf 16644137080) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 116561655005256) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614601) (lf 1053968763756265562) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523702375) (lf 855785093397463048) (lf 8523702375) (lf 8523702375))) (node (node (lf 647185) (lf 83568923934744) (lf 647185) (lf 647185)) (node (lf 855780697969082534) (lf 8633977040986658373676) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14966972615) (lf 1130491477332590612) (lf 14966972615) (lf 14966972615)) (node (lf 2007229) (lf 882786896731209748) (lf 2007229) (lf 2007229))) (node (node (lf 954846693886673028) (lf 109955995041820) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685107373) (lf 864791192469504054) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 1130512369127571492) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 7010555475006696325162) (lf 3244331) (lf 3244331))) (node (node (lf 12819095707) (lf 128649974726684) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 954868682575216704) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041039229092) (lf 138002669437008) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391851))) (node (node (node (lf 2483200005) (lf 105561572507655) (lf 2483200005) (lf 2483200005)) (node (lf 129205167038635) (lf 14227816532) (lf 129205167038635) (lf 129205167038635)) (node (lf 99739700883462732043010058) (lf 1130491476527284232) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023669) (lf 7453151215494289850380) (lf 2023669) (lf 2023669))) (node (node (lf 1187857) (lf 837753102030815256) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 102260621656116) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229322158224) (lf 137998642118676) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3350935) (lf 936849887898239002) (lf 3350935) (lf 3350935))) (node (node (lf 1261056276323049492) (lf 1053942375476805660) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 106115691405495) (lf 1116992771199811638) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913288357382577569822) (lf 1103489671985922086) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3424567) (lf 104465953390654) (lf 3424567) (lf 3424567))) (node (node (lf 87046201075363972919820304) (lf 100067101294636) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111478853765) (lf 954873078205808712) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108013067185963206) (lf 1103490773510832196) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3539321))) (node (node (node (lf 1122313) (lf 1053965467436007520) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 15033417824) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 1103492968507588616) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040053) (lf 7453250294686092181516) (lf 2040053) (lf 2040053))) (node (node (lf 11879456905) (lf 9150593950447406153752) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957927) (lf 112156226453556) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544182333624451366932) (lf 137999044771866) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3162383) (lf 855771896036704288) (lf 3162383) (lf 3162383))) (node (node (lf 50029725442067) (lf 1026926274868150300) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691421873) (lf 9150449853951027707962) (lf 106115691421873) (lf 106115691421873)) (node (lf 140752589668560) (lf 1130507971483648042) (lf 140752589668560) (lf 140752589668560)) (lf 3227973)) (node (node (lf 11208532131) (lf 13690830900) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106405347334) (lf 9150620998433449492552) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136904835915977) (lf 1103496271471706186) (lf 136904835915977) (lf 136904835915977)) (lf 1138716))) (node (node (node (lf 1269899) (lf 83571339657240) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 7822239236948668891180) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 1130494775330652172) (lf 1695823) (lf 1695823)) (node (lf 206716307161176) (lf 828752501322055700) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161240211) (lf 1032220) (lf 14161240211) (lf 14161240211)) (node (lf 136351858475160) (lf 125352782102580) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332287332377) (lf 1130514567882424352) (lf 53332287332377) (lf 53332287332377)) (node (lf 3391773) (lf 101166076330020) (lf 3391773) (lf 3391773))) (node (node (lf 18143888187405) (lf 1008918473160097820) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933327044768) (lf 1053944574500356154) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007331) (lf 1130512369932877872) (lf 15504007331) (lf 15504007331)) (lf 3244369)) (node (node (lf 125905692565637) (lf 12214845494) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745223) (lf 1117009263874228308) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224435015574619766954) (lf 828743704423596040) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 1138740))))) (node (node (node (node (node (lf 548869) (lf 13691347020) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 126456320278586) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745221) (lf 8486529211176512684116) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676941) (lf 6493992579054663139336) (lf 15906676941) (lf 15906676941))) (node (node (lf 80999653353768227677749252) (lf 125354526933016) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 7527109346167288709164) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 1130507969470382092) (lf 5302214727) (lf 5302214727)) (node (lf 1121531563521933496) (lf 828755799856988180) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 29139004497941) (lf 900814488306286620) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414164371814629418) (lf 8264979114614571089974) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287234073) (lf 1130525562998865952) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195173) (lf 7305703377987562766374) (lf 3195173) (lf 3195173))) (node (node (lf 2214846491) (lf 112158642372636) (lf 2214846491) (lf 2214846491)) (node (lf 5570601027) (lf 1035930177333149754) (lf 5570601027) (lf 5570601027)) (node (lf 1603338648727339076) (lf 134701986283568) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3178841))) (node (node (node (lf 1597587) (lf 1026915279751708683) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652258) (lf 128656283091016) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107132035209) (lf 1053967665586847844) (lf 128107132035209) (lf 128107132035209)) (node (lf 13503584173789402480686) (lf 855758701897170952) (lf 13503584173789402480686) (lf 13503584173789402480686))) (node (node (lf 1187979) (lf 6863008534118911098904) (lf 1187979) (lf 1187979)) (node (lf 106114751783085) (lf 9150539918246993887276) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912858317001) (lf 1103478675661520916) (lf 114912858317001) (lf 114912858317001)) (node (lf 17249018081) (lf 6272613645666841002010) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302681) (lf 125351036878876) (lf 1302681) (lf 1302681)) (node (lf 35738356244511) (lf 900819989488533558) (lf 35738356244511) (lf 35738356244511)) (node (lf 794709) (lf 134701180977188) (lf 794709) (lf 794709)) (node (lf 3211569) (lf 891813893100847152) (lf 3211569) (lf 3211569))) (node (node (lf 1318945) (lf 1117015860944044060) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 1116998268757950528) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 134705745166440) (lf 7047274567) (lf 7047274567)) (lf 3457393))) (node (node (node (lf 11074084997) (lf 116557561413716) (lf 11074084997) (lf 11074084997)) (node (lf 8633913990596238000266) (lf 136353669906516) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129206375243971) (lf 1130496974085505032) (lf 129206375243971) (lf 129206375243971)) (node (lf 2056439) (lf 6272586616372495335436) (lf 2056439) (lf 2056439))) (node (node (lf 2214731785) (lf 8486403077401597247512) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 1026926274868150324) (lf 12282388627) (lf 12282388627)) (node (lf 1745107) (lf 1130493676758532122) (lf 1745107) (lf 1745107)) (node (lf 3383707) (lf 891797394520850458) (lf 3383707) (lf 3383707))) (node (node (lf 12416458905) (lf 918836583665713180) (lf 12416458905) (lf 12416458905)) (node (lf 7084410014100092207262) (lf 8634112154473037873206) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510338137) (lf 1130514568285077542) (lf 6510338137) (lf 6510338137)) (node (lf 3162431) (lf 936859785516154954) (lf 3162431) (lf 3162431))) (node (node (lf 123705863905425) (lf 116559775957036) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377182341) (lf 1008916274136957000) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108012517094375590) (lf 1130525565414785092) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3383707))) (node (node (node (lf 9740205143287027277830) (lf 83566373601304) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130304007577765) (lf 136354877866086) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 137997836812296) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 855760900920426508) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 12482723868) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 1035944469373550644) (lf 105015642841255) (lf 105015642841255)) (node (lf 134154714382484) (lf 1103473178908606496) (lf 134154714382484) (lf 134154714382484)) (node (lf 3326223) (lf 6494001601647080685604) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897477251082) (lf 918844280247222300) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197744817) (lf 918836584605384762) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859683) (lf 1130514568553513002) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 12013854883) (lf 15704342580) (lf 12013854883) (lf 12013854883)) (node (lf 15503794375) (lf 8412670172889455689804) (lf 15503794375) (lf 15503794375)) (node (lf 1117020816129425608) (lf 134704133767248) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 105562444922908)))) (node (node (node (node (lf 286739) (lf 15033171975) (lf 286739) (lf 286739)) (node (lf 10846928735012479320070) (lf 116561118134336) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852041) (lf 1053958869493825620) (lf 48933703852041) (lf 48933703852041)) (node (lf 1040491) (lf 828759097586614280) (lf 1040491) (lf 1040491))) (node (node (lf 112711552868493) (lf 7822194189957278826520) (lf 112711552868493) (lf 112711552868493)) (node (lf 516143) (lf 864785692495446060) (lf 516143) (lf 516143)) (node (lf 647239) (lf 1103492968776024076) (lf 647239) (lf 647239)) (node (lf 2105595) (lf 855785094202769428) (lf 2105595) (lf 2105595))) (node (node (lf 83418980732527781374738436) (lf 1008900880973791260) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015911211163) (lf 7379562420672666271798) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900403601361141784) (lf 1130496975964553252) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3211559) (lf 882806693175001126) (lf 3211559) (lf 3211559))) (node (node (lf 6375596059) (lf 1035944469373550620) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 8633977051981774651456) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727093284) (lf 134702926594110) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3342681))) (node (node (node (lf 872488965) (lf 837769595577647158) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 13690945612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249747592) (lf 1117021358905032810) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7047094321) (lf 6124985642184786214924) (lf 7047094321) (lf 7047094321))) (node (node (lf 1302667) (lf 8412535036313332006936) (lf 1302667) (lf 1302667)) (node (lf 97318457409680) (lf 837769590141796404) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912724066449) (lf 1130507970007253012) (lf 114912724066449) (lf 114912724066449)) (node (lf 3187075) (lf 738675007189975066) (lf 3187075) (lf 3187075))) (node (node (lf 1499295) (lf 837769590141796380) (lf 1499295) (lf 1499295)) (node (lf 69823216705591) (lf 8412670160794827784246) (lf 69823216705591) (lf 69823216705591)) (node (lf 696349) (lf 1130496976098770982) (lf 696349) (lf 696349)) (node (lf 3375413) (lf 7453340386469849055280) (lf 3375413) (lf 3375413))) (node (node (lf 53328528777241) (lf 1053968763756265500) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111478853827) (lf 1026926276613275712) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108608643271) (lf 1130514569895690302) (lf 128108608643271) (lf 128108608643271)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 126453166162010) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 15435874394) (lf 26941055131661) (lf 26941055131661)) (node (lf 1053955576194228362) (lf 138001058430984) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 2056419) (lf 6272613637970259607564) (lf 2056419) (lf 2056419))) (node (node (lf 5436088337) (lf 8265096191712208519192) (lf 5436088337) (lf 5436088337)) (node (lf 169328347856932) (lf 954873077803057204) (lf 169328347856932) (lf 169328347856932)) (node (lf 1728659) (lf 134702523695130) (lf 1728659) (lf 1728659)) (node (lf 3260681) (lf 828753601639006240) (lf 3260681) (lf 3260681))) (node (node (lf 101715094446217) (lf 1053944574500093980) (lf 101715094446217) (lf 101715094446217)) (node (lf 864796144030826654) (lf 7379562422871689527354) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332689952801) (lf 137999850078246) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375425) (lf 127555697705048) (lf 3375425) (lf 3375425))) (node (node (lf 1008894837821472912) (lf 126455380754476) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412670170696942895236) (lf 109959619231816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121032807) (lf 1130517868967493702) (lf 8121032807) (lf 8121032807)) (lf 9328361479))) (node (node (node (lf 109961364447364) (lf 918817891967795224) (lf 109961364447364) (lf 109961364447364)) (node (lf 6936768500368374268044) (lf 837764092583641132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 1130531058946473992) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712130743) (lf 693635712381304852) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 14227767324) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 123151745499188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577716423) (lf 1130500274231050272) (lf 16577716423) (lf 16577716423)) (node (lf 3277077) (lf 7010555471708161441828) (lf 3277077) (lf 3277077))) (node (node (lf 837756402512576650) (lf 1026930672914726940) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115288670369) (lf 954865381624414266) (lf 106115288670369) (lf 106115288670369)) (node (lf 6778806307) (lf 1103509463463952426) (lf 6778806307) (lf 6778806307)) (lf 3162443)) (node (node (lf 8338730055520019054755) (lf 105565330604086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 112158642487372) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 134705073340504) (lf 7181262891) (lf 7181262891)) (lf 116557561364508)))) (node (node (node (node (lf 1138821) (lf 15435874315) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 128655746220096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 123153758814298) (lf 128106595147973) (lf 128106595147973)) (node (lf 843823) (lf 7674638242969750470664) (lf 843823) (lf 843823))) (node (node (lf 7527046280383705464964) (lf 837753097467363352) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 7527172396562072010796) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 1130525561656688652) (lf 14966989007) (lf 14966989007)) (node (lf 2105581) (lf 101165002588180) (lf 2105581) (lf 2105581))) (node (node (lf 83572884127876) (lf 100059182432284) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224218816401005428890) (lf 8412580088802280210486) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6107586635) (lf 1130507971080994852) (lf 6107586635) (lf 6107586635)) (node (lf 3326247) (lf 101166210547750) (lf 3326247) (lf 3326247))) (node (node (lf 12819112095) (lf 123151745499164) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 8412670166292385923136) (lf 15235342531) (lf 15235342531)) (node (lf 128108474179749) (lf 138001998348358) (lf 128108474179749) (lf 128108474179749)) (lf 3391845))) (node (node (node (lf 1409392645) (lf 1116994971498381370) (lf 1409392645) (lf 1409392645)) (node (lf 129204361732267) (lf 128656551526476) (lf 129204361732267) (lf 129204361732267)) (node (lf 50032947060803) (lf 1103466580228128776) (lf 50032947060803) (lf 50032947060803)) (node (lf 811059) (lf 7010429357724455305228) (lf 811059) (lf 811059))) (node (node (lf 1695903) (lf 7822257240352062128152) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 864793387331960884) (lf 1466419) (lf 1466419)) (node (lf 8265082710607389065360) (lf 1130514567077117972) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293443) (lf 7010555466210603302938) (lf 3293443) (lf 3293443))) (node (node (lf 48930482233365) (lf 954863182198259740) (lf 48930482233365) (lf 48930482233365)) (node (lf 96114251527134608856825886) (lf 1008906378532306998) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12913153249393756454942) (lf 138001058676774) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522869) (lf 1044931877553242160) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293657) (lf 128651317035036) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747322053) (lf 7822338331533634011208) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608413863) (lf 1130525565012131902) (lf 128108608413863) (lf 128108608413863)) (lf 3449251))) (node (node (node (lf 73735) (lf 9329164378) (lf 73735) (lf 73735)) (node (lf 1351106279510458380) (lf 126458870415456) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921925) (lf 1130511267736879112) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 7010501415318493364236) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 9150539907251877609496) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 1117002666804314164) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973385237) (lf 1130512368456482842) (lf 5973385237) (lf 5973385237)) (node (lf 3195149) (lf 855785095008075808) (lf 3195149) (lf 3195149))) (node (node (lf 32437673631771) (lf 918839882200645660) (lf 32437673631771) (lf 32437673631771)) (node (lf 175926223028272) (lf 8265006138411358617658) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490641) (lf 1103478677137915946) (lf 141302345490641) (lf 141302345490641)) (node (lf 3547567) (lf 936853182003937342) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 12214255668) (lf 2617548835) (lf 2617548835)) (node (lf 12027628456416746422278) (lf 8486529204579442917448) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500738633) (lf 1130525565549002822) (lf 66527500738633) (lf 66527500738633)) (lf 954846693215076376))) (node (node (node (lf 352267) (lf 1035911484024258584) (lf 352267) (lf 352267)) (node (lf 8707709974640019669132) (lf 1116987273641361452) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697804) (lf 1130491476795719692) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2039929) (lf 720657310145576980) (lf 2039929) (lf 2039929))) (node (node (lf 1466515) (lf 15435874332) (lf 1466515) (lf 1466515)) (node (lf 136902151184537) (lf 8456454196) (lf 136902151184537) (lf 136902151184537)) (node (lf 135254830104774) (lf 1130511269347491872) (lf 135254830104774) (lf 135254830104774)) (node (lf 3195163) (lf 792723700276658212) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 109959619084316) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545776) (lf 954865384040333370) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789603) (lf 1103489672657010736) (lf 15369789603) (lf 15369789603)) (lf 3342667)) (node (node (lf 55528894341157) (lf 123157516910646) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 1026937269984641108) (lf 40136939708425) (lf 40136939708425)) (node (lf 1126029664987136202) (lf 5460866824533992112136) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 136348770959388)))) (node (node (node (node (lf 1204363) (lf 1032203) (lf 1204363) (lf 1204363)) (node (lf 100067236438178) (lf 13422510152) (lf 100067236438178) (lf 100067236438178)) (node (lf 128106595147913) (lf 1117019159478976602) (lf 128106595147913) (lf 128106595147913)) (node (lf 7181492303) (lf 891813890416492552) (lf 7181492303) (lf 7181492303))) (node (node (lf 385055) (lf 1026904284635496472) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 918828888023990316) (lf 1450033) (lf 1450033)) (node (lf 999913480378728646) (lf 1103472078591655956) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1941693) (lf 891794095985967124) (lf 1941693) (lf 1941693))) (node (node (lf 116558232961156) (lf 112155286732828) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953559213) (lf 7527172402059630149686) (lf 12953559213) (lf 12953559213)) (node (lf 794715) (lf 1103492970386636836) (lf 794715) (lf 794715)) (node (lf 3309867) (lf 101166478983210) (lf 3309867) (lf 3309867))) (node (node (lf 14966579355) (lf 136347495645212) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 1008911876090445888) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003056068993060733092) (lf 16443179096) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162479))) (node (node (node (lf 4630683653) (lf 105561572507659) (lf 4630683653) (lf 4630683653)) (node (lf 129205167055019) (lf 123159530176596) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291179273090748661770) (lf 1103472077786349576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056437) (lf 7674512144379207122956) (lf 2056437) (lf 2056437))) (node (node (lf 1140957193) (lf 7822284261949826400280) (lf 1140957193) (lf 1140957193)) (node (lf 3557187603) (lf 1026922976333217844) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229187940496) (lf 1130525562193559572) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3449251) (lf 101165405241370) (lf 3449251) (lf 3449251))) (node (node (lf 10805780629) (lf 1116992771199516700) (lf 10805780629) (lf 10805780629)) (node (lf 106115691405487) (lf 100064014581814) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321423) (lf 1130511269750145062) (lf 15101321423) (lf 15101321423)) (node (lf 3522871) (lf 1044939579503476798) (lf 3522871) (lf 3522871))) (node (node (lf 87046201075363972919787536) (lf 102266124582956) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907571875973) (lf 8265096218100487585864) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108013067185963174) (lf 1130512371275055172) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3187075))) (node (node (node (lf 9739988966106397196292) (lf 126452293746699) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95119232770189) (lf 126459138850916) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 1130514566271811592) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007269) (lf 828759097855049740) (lf 2007269) (lf 2007269))) (node (node (lf 14026940553) (lf 8634112137980363456536) (lf 14026940553) (lf 14026940553)) (node (lf 12416639155) (lf 112158642372660) (lf 12416639155) (lf 12416639155)) (node (lf 117112149942421) (lf 1130525562596212762) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211535) (lf 8191210140623480274976) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 1035933474257109020) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691421857) (lf 864793391492759610) (lf 106115691421857) (lf 106115691421857)) (node (lf 123709957996704) (lf 1103489672254357546) (lf 123709957996704) (lf 123709957996704)) (lf 3260741)) (node (node (lf 11476967587) (lf 14227767348) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 1035937873914544200) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835899593) (lf 1130517869235929162) (lf 136904835899593) (lf 136904835899593)) (lf 3489890311))) (node (node (node (lf 1400971) (lf 94568200896536) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 819749696221659180) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 1130496974353940492) (lf 5436465227) (lf 5436465227)) (node (lf 206716307046488) (lf 738671708655091732) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1220629) (lf 94561490010140) (lf 1220629) (lf 1220629)) (node (lf 1116998273120780440) (lf 7084387493895012302902) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66526426865737) (lf 1103496268653133856) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178785) (lf 1044936279626416164) (lf 3178785) (lf 3178785))) (node (node (lf 2214830101) (lf 1026932871938015260) (lf 2214830101) (lf 2214830101)) (node (lf 9445602263833815416992) (lf 102263037837370) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15772442819) (lf 1103492971191943216) (lf 15772442819) (lf 15772442819)) (lf 3342673)) (node (node (lf 94569074278532) (lf 105565599039546) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166964745) (lf 116556688998484) (lf 48933166964745) (lf 48933166964745)) (node (lf 1126029114627145898) (lf 7010429355525432049672) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 12214951990))))) (node (node (node (node (node (lf 155655) (lf 14227767303) (lf 155655) (lf 155655)) (node (lf 125355869642884) (lf 128655343566906) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166948361) (lf 1026937271729553492) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 6494001586253917896712) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000833945388945089052676) (lf 128653061865496) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 385067) (lf 837764094731173932) (lf 385067) (lf 385067)) (node (lf 6375989323) (lf 1130511268005314572) (lf 6375989323) (lf 6375989323)) (node (lf 1153058410180968632) (lf 765693306419363860) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 46731190542357) (lf 918828887084204060) (lf 46731190542357) (lf 46731190542357)) (node (lf 1414164371814629402) (lf 8412553067204515938358) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769369) (lf 1103509462792863776) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227941) (lf 7674638259462424887334) (lf 3227941) (lf 3227941))) (node (node (lf 4228128799) (lf 116554273030172) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 1053944575842664506) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727339044) (lf 138000521166896) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3211609))) (node (node (node (lf 1597603) (lf 1116987274916986924) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 136352864600136) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747652) (lf 9150639029324633423974) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 860241) (lf 5682263784414951669772) (lf 860241) (lf 860241))) (node (node (lf 1302673) (lf 7084369463003828371480) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 954857687458938924) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573325) (lf 1130500273425743892) (lf 123709085573325) (lf 123709085573325)) (node (lf 17249018049) (lf 828750302701420570) (lf 17249018049) (lf 17249018049))) (node (node (lf 1499289) (lf 126450682724380) (lf 1499289) (lf 1499289)) (node (lf 69823350956091) (lf 918834385582129206) (lf 69823350956091) (lf 69823350956091)) (node (lf 794701) (lf 1130525563267301412) (lf 794701) (lf 794701)) (node (lf 3244337) (lf 936849889374634032) (lf 3244337) (lf 3244337))) (node (node (lf 18144022470681) (lf 1035953265466703900) (lf 18144022470681) (lf 18144022470681)) (node (lf 97926681115941660810297348) (lf 105561572720704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 1130511271360757822) (lf 7047274535) (lf 7047274535)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 1053958870366240852) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 14228111444) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1053955576194228418) (lf 1103478674856214536) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 2023651) (lf 828747003226963980) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 9150485864056349065240) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 1116998268757737524) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 1130494776270176282) (lf 14295916739) (lf 14295916739)) (node (lf 3178761) (lf 909811793030365210) (lf 3178761) (lf 3178761))) (node (node (lf 12416393353) (lf 954865381221548060) (lf 12416393353) (lf 12416393353)) (node (lf 864796144299327662) (lf 1035927978309894198) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6510338081) (lf 1103496269055787046) (lf 6510338081) (lf 6510338081)) (node (lf 3244351) (lf 111063023157322) (lf 3244351) (lf 3244351))) (node (node (lf 123708011454617) (lf 11543461932) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670172896167502018) (lf 1026930672914874440) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 1103509465208782916) (lf 1908841) (lf 1908841)) (lf 3408255))) (node (node (node (lf 83572548509828) (lf 819738698689249304) (lf 83572548509828) (lf 83572548509828)) (node (lf 103915728511117) (lf 15436071014) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886871693) (lf 1103503963624030216) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523800631) (lf 6272586620770541846548) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 12885426204) (lf 1812111379) (lf 1812111379)) (node (lf 12819292339) (lf 1053958868151468084) (lf 12819292339) (lf 12819292339)) (node (lf 14967005383) (lf 1130494776672829472) (lf 14967005383) (lf 14967005383)) (node (lf 3178773) (lf 828753601907441700) (lf 3178773) (lf 3178773))) (node (node (lf 85232590957989897410068490) (lf 954873077803057180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197744801) (lf 8486421110491804434490) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040483) (lf 1130517867088445482) (lf 6913040483) (lf 6913040483)) (lf 3260743)) (node (node (lf 15235080355) (lf 16643981364) (lf 15235080355) (lf 15235080355)) (node (lf 15503777987) (lf 8634031101774372962380) (lf 15503777987) (lf 15503777987)) (node (lf 136355080093896) (lf 1103503968455868496) (lf 136355080093896) (lf 136355080093896)) (lf 109955994845195)))) (node (node (node (node (lf 548883) (lf 15033524320) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 12885639232) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 1117009264277127252) (lf 57729796874249) (lf 57729796874249)) (node (lf 876623) (lf 7010555456314998652936) (lf 876623) (lf 876623))) (node (node (lf 112711552835717) (lf 8264916047727113371672) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 8486367059599694495788) (lf 11879702699) (lf 11879702699)) (node (lf 778319) (lf 1130514566540247052) (lf 778319) (lf 778319)) (node (lf 2056429) (lf 882806691967041556) (lf 2056429) (lf 2056429))) (node (node (lf 83418980840614172431630340) (lf 1053936877918584860) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150620029098) (lf 7822284278442500816950) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691900407449987383320) (lf 1103478676735262756) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3227943) (lf 891813892429758502) (lf 3227943) (lf 3227943))) (node (node (lf 6375858207) (lf 1053958868151468060) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 900825487046672448) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425541) (lf 138001461477438) (lf 128108474425541) (lf 128108474425541)) (lf 3211615))) (node (node (node (lf 1409359877) (lf 100064886997046) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 123158993305676) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1044949476249731208) (lf 1103458883646619656) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 202317119488048) (lf 6272559594774731063308) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 1433739) (lf 8633895965198249279512) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 864791188308672564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556881) (lf 1103489670777962516) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195139) (lf 828753601236353050) (lf 3195139) (lf 3195139))) (node (node (lf 100066162573458) (lf 864791188308672540) (lf 100066162573458) (lf 100066162573458)) (node (lf 69823216705583) (lf 8634031089679745056822) (lf 69823216705583) (lf 69823216705583)) (node (lf 630813) (lf 1103478676869480486) (lf 630813) (lf 630813)) (node (lf 3391797) (lf 855780692129726512) (lf 3391797) (lf 3391797))) (node (node (lf 35736342732817) (lf 1117019159478976540) (lf 35736342732817) (lf 35736342732817)) (node (lf 125907571876035) (lf 8634112159970596012096) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608643239) (lf 1130517868430622782) (lf 128108608643239) (lf 128108608643239)) (lf 3375481))) (node (node (node (lf 11074183301) (lf 128652189450330) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 15704342618) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053954476615417994) (lf 1103486371437723656) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2056403) (lf 828750301761896460) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 8412670144302153367576) (lf 5436219409) (lf 5436219409)) (node (lf 169328347856916) (lf 1008916274136809524) (lf 169328347856916) (lf 169328347856916)) (node (lf 1744981) (lf 138001058578458) (lf 1744981) (lf 1744981)) (node (lf 3293449) (lf 765699903489130528) (lf 3293449) (lf 3293449))) (node (node (lf 101715631349897) (lf 1116994970222805020) (lf 101715631349897) (lf 101715631349897)) (node (lf 860289795624386718) (lf 7527136375461634375738) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510288929) (lf 1130525563401519142) (lf 6510288929) (lf 6510288929)) (node (lf 3408193) (lf 882809986475393086) (lf 3408193) (lf 3408193))) (node (node (lf 1008911880453079184) (lf 128654404042796) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 8486511190180933402696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274569) (lf 134703462678598) (lf 7047274569) (lf 7047274569)) (lf 83572212072472))) (node (node (node (lf 109961364504713) (lf 954846689523630104) (lf 109961364504713) (lf 109961364504713)) (node (lf 8707709976289488486564) (lf 900814488306352172) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 1103463281961631756) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023655) (lf 6272613642368306118676) (lf 2023655) (lf 2023655))) (node (node (lf 12013707411) (lf 737308) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719513) (lf 125351037190196) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827015) (lf 134702523744288) (lf 1827015) (lf 1827015)) (node (lf 3326229) (lf 7231916400593078714404) (lf 3326229) (lf 3326229))) (node (node (lf 18143888236565) (lf 1035937872303685660) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695665) (lf 8412670162993851039802) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504023779) (lf 134702523875376) (lf 15504023779) (lf 15504023779)) (lf 3195211)) (node (node (lf 1351717) (lf 112162400469046) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 8412724216084984234060) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630361895557480490) (lf 138003608223832) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 9328869404)))) (node (node (node (node (lf 1204357) (lf 15436177510) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 12885934144) (lf 127005338427555) (lf 127005338427555)) (node (lf 110514274869385) (lf 1035953265466703962) (lf 110514274869385) (lf 110514274869385)) (node (lf 1040463) (lf 792708307113869320) (lf 1040463) (lf 1040463))) (node (node (lf 918828891648401546) (lf 864774695634239512) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819226795) (lf 7822320301741961707564) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 1103509461450686476) (lf 13893198023) (lf 13893198023)) (node (lf 2105533) (lf 1044936278552674324) (lf 2105533) (lf 2105533))) (node (node (lf 954846693886673028) (lf 102258474123292) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227823600260169882) (lf 8633941017687197483062) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6107586587) (lf 1103489671851704356) (lf 6107586587) (lf 6107586587)) (node (lf 3162411) (lf 999900283486847014) (lf 3162411) (lf 3162411))) (node (node (lf 14966595743) (lf 125351037190172) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 8634031095177303195712) (lf 14161633475) (lf 14161633475)) (node (lf 130307497435301) (lf 138002266783818) (lf 130307497435301) (lf 130307497435301)) (lf 3457381))) (node (node (node (lf 2483134469) (lf 105559156588551) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 136353133035596) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979623499) (lf 1130488177992351752) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 7231790286609372577804) (lf 679987) (lf 679987))) (node (node (lf 1695919) (lf 837753099614896152) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 900822184887795764) (lf 3691421747) (lf 3691421747)) (node (lf 941365585509941392) (lf 1103496267847827476) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3318163) (lf 792718202718519322) (lf 3318163) (lf 3318163))) (node (node (lf 48929945329673) (lf 100061598367772) (lf 48929945329673) (lf 48929945329673)) (node (lf 96114251527134608588390430) (lf 1026920777310224438) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105785658228184424664121374) (lf 1103486373450989606) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359031) (lf 891817192172601406) (lf 3359031) (lf 3359031))) (node (node (lf 87045020344130017658339344) (lf 136347898544156) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907840344261) (lf 918844281186779208) (lf 125907840344261) (lf 125907840344261)) (node (lf 127008828350631) (lf 1103509464806129726) (lf 127008828350631) (lf 127008828350631)) (lf 3473785))) (node (node (node (lf 319495) (lf 1026943869671735392) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 128657893703776) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 1103490769484300296) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 828753600296828940) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 954846692342661144) (lf 14026940557) (lf 14026940557)) (node (lf 1396180759832092722) (lf 109959619084340) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 48933972254741) (lf 1130514567479771162) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244301) (lf 101165807894560) (lf 3244301) (lf 3244301))) (node (node (lf 50029859676187) (lf 954868679756480540) (lf 50029859676187) (lf 50029859676187)) (node (lf 175926223028256) (lf 8412580091001303466042) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025113761) (lf 1130500274902138922) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178821) (lf 8191291221909447508030) (lf 3178821) (lf 3178821))) (node (node (lf 2885984291) (lf 12482723892) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 9150611991234194735176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 1103509465343000646) (lf 8121032777) (lf 8121032777)) (lf 229383))) (node (node (node (lf 614411) (lf 1053925882802176024) (lf 614411) (lf 614411)) (node (lf 8707709976289488437388) (lf 6863008545114027376684) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062962225558880396) (lf 1103472078054785036) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1693419988264484952) (lf 6272631656766815633428) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1728659) (lf 15704342556) (lf 1728659) (lf 1728659)) (node (lf 105565532897432) (lf 1117015860944044084) (lf 105565532897432) (lf 105565532897432)) (node (lf 53332287332425) (lf 1103490771094913056) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244315) (lf 8560081973902582349860) (lf 3244315) (lf 3244315))) (node (node (lf 1946378261) (lf 954875276826345500) (lf 1946378261) (lf 1946378261)) (node (lf 9445602264933595545760) (lf 1008908577555562554) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15772475619) (lf 1130511270421233712) (lf 15772475619) (lf 15772475619)) (lf 3178833)) (node (node (lf 10773348923200854310916) (lf 125356540198966) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852103) (lf 1035944469373599828) (lf 48933703852103) (lf 48933703852103)) (node (lf 1126029664987136170) (lf 630578720528236552) (lf 1126029664987136170) (lf 1126029664987136170)) (lf 9329164316)))) (node (node (node (node (lf 1335435) (lf 1138814) (lf 1335435) (lf 1335435)) (node (lf 126455515504802) (lf 123158724870216) (lf 126455515504802) (lf 126455515504802)) (node (lf 128107132035269) (lf 126452293746778) (lf 128107132035269) (lf 128107132035269)) (node (lf 7181492271) (lf 936849886690279432) (lf 7181492271) (lf 7181492271))) (node (node (lf 647199) (lf 1035911484024455192) (lf 647199) (lf 647199)) (node (lf 35737416605713) (lf 954857685043019820) (lf 35737416605713) (lf 35737416605713)) (node (lf 1712209) (lf 1130493676355878932) (lf 1712209) (lf 1712209)) (node (lf 1153058959936815292) (lf 7674755343157132083220) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 116558434312324) (lf 116553870114844) (lf 116558434312324) (lf 116558434312324)) (node (lf 105565801365676) (lf 900819987072614454) (lf 105565801365676) (lf 105565801365676)) (node (lf 745557) (lf 1130514568150859812) (lf 745557) (lf 745557)) (node (lf 3326251) (lf 855777393594843178) (lf 3326251) (lf 3326251))) (node (node (lf 1564831) (lf 8456454172) (lf 1564831) (lf 1564831)) (node (lf 55531042054213) (lf 1026926274868363328) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 16845832280) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 954873077803057159) (lf 4630814725) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 125358553464916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291233317385855918090) (lf 1130493675550572552) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007267) (lf 666609716570521612) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 864774699795087384) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 1116994970222805044) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 1103509461987557396) (lf 1728595) (lf 1728595)) (node (lf 3482023) (lf 7453340374375221149722) (lf 3482023) (lf 3482023))) (node (node (lf 10268876937) (lf 100064014286876) (lf 10268876937) (lf 10268876937)) (node (lf 106115691405471) (lf 1008906380545622070) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321375) (lf 1103490771497566246) (lf 15101321375) (lf 15101321375)) (node (lf 3359035) (lf 107764488273988) (lf 3359035) (lf 3359035))) (node (node (lf 123705863954585) (lf 105564659515436) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377247941) (lf 8412670170690432434248) (lf 125908377247941) (lf 125908377247941)) (node (lf 1044962122311188646) (lf 1103496271069052996) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 1117021359777448042) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460059277) (lf 136354743648356) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323595) (lf 1103496267042521096) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007253) (lf 7010555458514021908492) (lf 2007253) (lf 2007253))) (node (node (lf 11879587985) (lf 11543085084) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091751) (lf 116554273030196) (lf 105015777091751) (lf 105015777091751)) (node (lf 134154714497220) (lf 1103509462390210586) (lf 134154714497220) (lf 134154714497220)) (node (lf 3244303) (lf 882793493800976416) (lf 3244303) (lf 3244303))) (node (node (lf 50031738740763) (lf 1053947873035026460) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389105) (lf 900822186095870010) (lf 106115691389105) (lf 106115691389105)) (node (lf 140752589668512) (lf 1130511270018580522) (lf 140752589668512) (lf 140752589668512)) (lf 3342661)) (node (node (lf 12013838499) (lf 737332) (lf 12013838499) (lf 12013838499)) (node (lf 13490512067) (lf 1053952272424058952) (lf 13490512067) (lf 13490512067)) (node (lf 1117020816129425608) (lf 138002265997386) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 9328558108))) (node (node (node (lf 1663115) (lf 10200973336) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 8486322023603420708908) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 1103478675124649996) (lf 5436465223) (lf 5436465223)) (node (lf 1153058410315284712) (lf 6494001592850987663380) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15944596496403) (lf 819749693805658140) (lf 15944596496403) (lf 15944596496403)) (node (lf 136352328261784) (lf 7379535399074901999670) (lf 136352328261784) (lf 136352328261784)) (node (lf 48933972287513) (lf 1130517866417356832) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211553) (lf 828755801064947750) (lf 3211553) (lf 3211553))) (node (node (lf 1946329101) (lf 1035940071326973980) (lf 1946329101) (lf 1946329101)) (node (lf 1597507) (lf 1008908579568877626) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 1130514568956166192) (lf 15772442787) (lf 15772442787)) (lf 3277139)) (node (node (lf 125355869642914) (lf 112162668904506) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729259986953) (lf 8412724220483030745172) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726117) (lf 666607517547266056) (lf 15906726117) (lf 15906726117)) (lf 12483387450))))))
set_option maxRecDepth 524288 in
private def p31790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x328c622816f0266218a311d005199204c40a38141188a328c31190a50e021ab63d686ca8c3b40143568cc3140e04c40a38141186e187464c90172149281e8028689025e005c01280eb00ce114464c8c3719ae04cc2f688868d5b1a2c3448cbb025e005c01280eb00ce114430e86ad0d8e1bf485f90bb140e32d285dd0bd217542fe345868919f6281e2f68a07149e057447b50bd826604d463250bba14a30ec0b781b6997704c40a381410c3a1ab436386fd0c4630ec8528c9a8c4706dc0de816f0a8632ec2a0854b1979187602b82810d121b6c38580a320ee18743118a68a1731a2462e8fbd18b1429602b90a4a16f18ac6a450b58d1212242468d451f7a3502859c0cf01451cfe3e2873e9bb3169c2d58dd8a09f031c060904f201e30c2858c68900fe3ef42268c8b08c23732857c0cb018e30ea856c689175e184c5d850ab9fbe19e2854c4ab03a1429e1258c789f4f010c7d350a5805e0172397c72f0599428e6a285ab1b91418e83180888dab1efc36a50a18d12331c66b85ab1f7a335284fcdcd09de37a284ecc8b09de325284dc07500ae076483b822d21331c3484bc7bf0e31416e82d870ea12b015c83b5093830a05c4051808721231b6c3de86d2a09701e4825508f8c1a26c2846c68b0d122e143068b82a11700b435b8061041e1b1c00886ad0ec20f5a807c491201d414e244848d1b911aee3b580a30d761b9235bc70b0e261ab435b86c70ed2414a844c6df0145421e3158d668d63028c36d86df0d5a1ac4363876520a7414c03050858702420e05183d70dbe42063d68764a0ff1c4c3c98768a0fb015c02c8d40a0f70a043158d491b9a41dc24687130d6e1da41ed50799a0a401c6d1507783b2083a83acd7b20e716ac839500f80f21a248075073870e0f72838c5ab07ad41be0118246a0db1a24244848d1afe3ef46bd506b8bda0e1c28d8440a0d33ef46ea505da0ba1a44346868b20d20df41758346a0d30a64345819520753e4e0228f92a0cf18ac6cd5065810a0a8c831c6d50e4b1efc39250618086019a82fc07f092202e282ec2990d160b7c7fc4a158d1228543068a16a0b71eb436f5059883616ea82bc62b18c11cae35b872aa0ab18ac66c5053800a0f5a828c07300ea3322827c0cf018e3182826c0791ff5412e0208090a09301747fec0a31ffa1b1a823c29905be087237cc79f0df1411634582291412186c50250438d160d7c16f8346a0830b4c1a88fb2a07f09f402b868b01463ffc36f83510d620d1c38782d3041940f614c903b85d60d3a81cd0170e1540de2ec82029f670a8c7d9820ca06b1ef438550338f7e1bd2818c6910d1e1a2c344827304ee01f414b902ca05f09dc816c1dd048d40ae3de8760a0531ac43b283d4a04f028c37a90258f7e1b72811c1950d160a4c1b1834aa0431bf40dc500da01a1b8a80fc0a31ffa1bf280ec04b0121406e075812ea033053403350178f7a1b1a80ac7bf0dd1404e034841b09e940463458689040f01f4103500f88c211327d0c07f1f414036106900b8d6e1c4a3cdc7c10f35402638980a30d6e1b8a103c297048507fe0ff8019040d401e34582e106c20d1a802c68b200301ec800500383b20832800c0f302d93ffe15180a30e463ff63de86da9ff701240484ff9833e0d3a7fbc68b1feb029c054834e9fe70a647f8c1db04391e960ed821e8d7f1afc3d24fef8d1e193431e8045008e167a7f6c01b004e07f27f5c0471ef53fa6068806a9fcf193c31e83b909bd3f96345834980f605b21a3c34901660d1a39ec65f076a137a361c6c30e793f8e32f86829fc307940f386588bb7196c2ed867e8d8b3f3c36287c28d4719843514fcb9f961cfa7efc7b11fbb1f0439746bd8f661af43a883548d8b1b143d7867a9fb70a741aa4fd981fa0b3a7ebc66d0cb61a9c17886829fab198433d4fd383c200a27e8c04b04013f3e33386a28e9b0d5c16b874d0e6f1f1439b47318e620d5c35e87509f9b1f0c3e2872c8de30adc16746c18d821bc27e5c7c50f5d3f2635e873b05ad3f1e3da87309f8b0a5c11f44bd8c0a0efc23844b3896602ac25e4fc38cce0cac16a4fc1802e00941e44fbf81b6019a7c0c3911f013ef603f8497072211427ddc13d1f7303ac08a4bf18b9217445f846878d4a1a1a7dbc1150046080a7dac6a50bd13ece38587bd0e450c56345831b06293ec634583149f5f19ac34247458f7a1d127d6c31d0d3d3eae05580b503993ea633783ea9f4f03640a480689f4b0fac2d8c5ad0b6219627d1c0b1005107860ef81e10cb13e8624c84509f3f19ac33f4f9d81b2064c0a181ca9f371a9c3434f9981b2064c0a181cc9f2f03640a780669f2b04f4075811695232a4418d8b5a9f2710940354f918aae125425d4f8f8166073a7c6c6890d162e1a7c5c5e90bc619a4341868d0cb13e2606d806a9f0f108c0354f8581be0db41584f8389461d843de87769f0301fc24b84488aab155434f4f7f98ba146c6344f7380fe0e2c7b94f7d8926104c1c483ea9ef70374210806a9ef3065c2ab84950a813dde249841b07d53dd606e842100d13dce22e849108913dc60f1823e9edf19e42c38f6d8f621e563e087949ed7193c3208f698c121a7a7b3c4a9096202e27b2c7c50f853d8e07d81689ec3199433d44c9898e13240144f5f854218ba7aec2bf06460c127adc1e3052a0892129c2a104a5) (ReplayFast.packedGroup 6 0x28c36f87ad0eca45848168ce71a72351469886a122dd40b6856868d0d22067c0c98379016602b4344868b03a6075458b8247205a1a846748d6522df0d4c28d8ba6a15b123c0c1805500e6028c370879f0f221b7c3d6870f0d1a1a440cf819306f2402410682d322e21a848b790ad19f6146c8a25171891e060c6d6851b0c2614ea8b7c6a1215a0d4c8b79144a15b01cc2478ba7215a45be28d8d7e907b1a34348819f03260de424790d9030602cc05686890d16331c6688cc3199633243508353048e20f40e990aca0e31a34348819f0326454c1bc848f21b2060c03a9071198e33446618ccb03b20d4c8565153891e459486c8183016a02b402a868922a63e34663916f20a2332486980a30bda3ef422886df214233541bf838b0f5a334c3b2914aa2df43640c180b5016602b402a86890d16091c899802703a631cc038802d0146402436d85a30b561ef466a915f8d8e457a8a9c48f22ca064c0cf818300aa01cc05186df0dc21eb43cf87650f2241c48b0915319e645b467d5153891e45940c1805500e6028c36f87ad0eca41c48b086e10f3e1e4436d87bd0da6067c05980ad0d121a2c8b886a122de146c6b28243226609248a98c8ea2e301cc05980ad0d121a2c6ad8243226609248a98c84a2df060c29d516d8d42146c29d516b9ab63594350851b183d458605a80b3015a0154344868b08621144013837f0716091c6af8d2d22d642fa838c48f22ca060c02a807301461b7c3d6870f0eca1b743df876f0dea1b6c3de86d30326067c05a80ad0c9a191434491611f7a113422885c508a60dfc838838b093e403c8b6917122de322c0b890baa2e301cc69e8c7b006605c4043516f80aa16ac83b516d80aa339c67c8cf522d716ac8a55071815a02d4344819f0326123c0c1805500e6028c36e87bf0dea1dbc8b0845106fe3ef436f87ad0eca45ac6738cff19f20fe4838516b8342064c34685610d1202b405a819f091e060c02a807301461b743df86f50ede1b843cf874922c211342298fbd0db61ef43bb86d30d1645ac3508303066a2e145bf81b10a9a42ec2d58d48a2d736bc6d5854d07f2128a8b0c073091e060c8b191691b5a146c2f69160a2d31a2c35083030a262df28b1c6890d16458c67951678bda2dea8b2c193033e068486c80b30d121a2c06280c7017a03246618cf31a0a33b463a8cff2266403c674916399f60c0c2f6851b16f54026804820ea2c31104007817302c5450e3448489091a450a856c28b00aa031c05186df0f5a1c3c107860b0b4642b28afc3eb07da01823d5c7c10f5618e24f5c32713d54576124822aa28b1a2c8a2832306562df28adc68b16222e9c1968b52a2b309247fd515580aa45528abc6ad0e4d2c5e05980ad0d121a2c0e981d9162d4556018805ca2a700b40b88084a2a30a1413d8d72a29f17b46f0514d81663fc28a5c3f507ad45262d1821ea28f0d44158505ba0b6084a8a2c68b167a0c9c581514399f63ef467c43378d420cda8a0c79f0e9144fe05380b3056144f61a8913b84920aa2584cb0916b1409600980a3204a1aba89cc6e304561c763c9871ca05b1a243458d111aae01f4816512783ba449a3adc7ad0eb544de0ee8272a26b03ac866476b8e961daa899c0790d121a2c12c8242a2634244051425d80960974897c1dd03f944b636e80a2a257355c1818d72a25301f488051278d121a2c03e82570489449616f8378a247015405e9122993f00b40178c9f18e240746535123810a017c890c6ad0dad447e181822aa23b01d4115511ba1ee028a397c7c10e5d44661938354a22f1a4434786890d1609dc13a9115851e091a880c6890d164402889c7c70e831f043a05111814e0ac2887c0df056144363be874b0db1442e14882b0a03b01e406a8263203944268118ccaa20f071c2b151058f661d42881c13719b544060f18295048d43fe1fa8cd2a1fb1e4c35a50fb8522087287cc6450c9e13d280fd01f037543de3cf86e0a1eb1a443468141027a0dda879c2911fe143c63308678a1df158c2a047b38f6a1eca876c6e3014543ae86c8cd08e731ce43e08741060d43a686c8cce8f071f043c150e785720b3a872c2b9060d3e363448a4f0a4623da58bc2471ab52c261a886890d162c5c5848f8ca1c73de482a4b178d122c5c191832d17612c5e3448b49064e2c5a584c32b1611438615c82cca1bf12246d650dd83360d3a86dc5cb1edd43660cc9004a1af0afc1968306a09b034c82647c38f8a1f0c35146e98dd21efc36450d58d1232ea869ccc90bda335a868c0d90286019a7bfcf7f186d433e068904a9ff7029c0568ffa9937326c8678c7102de31ca867c17b02e2326264dcc9b198605d463a50cd833e0b8409750cb830633a40c290051991429e11680a3204a1c6238bc7bd0e2d32d665a90a718f943260688066a18f18ac6ee50c58d123ef46ee80dd083601ba861c48d0912120c23d90b120a6323c6ee841b218301047f450bf8d1235947de8d62a17b16ac531860d14cd40fe03e82970d161a2412182470492074c81f50bb8d1211348588453005a021a80bc7ad0e1d401e06380c1186132ee4e9860d139d32d6128824d1a19281e3158cfe8c3b1a2c0cf82e1200e0d1c7fb834f06a202bc05b82970c3a032c06090af18ea1b2e0208623828e019a30ed00520a218746648ce90c4604bc00b80eb00ce)) (q (ReplayFast.packedGroup 6 0x357c142830321b241440c180550d12028c36e86e10f7e1e7c38c874920d637546828fbd02de05c46f08cbd192a17b47fd8249045d41ae6af828506061a24350833520d633e47de9162a0d71a3434581b10abe2dfa6afc6891b5636d47de851b1b5932c685f851b1ad5321e86c883d225241440c18055091a321c6648cb1050e028a686c2871ab5321e643848d21b220f48949051030601540cf915f1ab60a1c05186dd0f7e1dbc686906b1b59343686c883d22524144246818300aa321c6ad8287014602d405980ad0d1211448a4838b1b4d14ee350853a99c71a8419c4c87907a43648949051091a060c02a828d014632c40c98c869963123441e90d9016a02cc056868922fa11448a4838b19a5321e6af90d9107a44a4828848d0306015414680a30dc21e7c3c88c871ace33a465881a11ad61a842a68536990f321c86c883d22524144246818300aa0a3405186dd0f7e1c6437a8a15014e02cc1818161001a08ac65cc249055932c66af90d9107a44a4828848d0306015414680a30db61ef43bb80b5015a1a246b38ce907f206846b5851b0a9a35942518c9f88a61132643d0d9107a44a4828848d0306015414680a30dba1efc38c86f5142a029c05980ad193e321c64d8ca3060644f40b3800d01ce08ac6588249009a0242651cce902de328a643cc9f1abe436441e912920a212340c18055051a028c370879f0e921b743df87190dea285405380ad19720c0c8b8816719c6003c0068c8704560924048918107f2324a65ccd5f21b220f48949051091a060c02a828d01461b6c3de87770d8e285405380ad1ace33a41fc817118fa407402480931a1a114c01884a3035a017a64fd0d9107a44a4828848d0306015414680a30dc21e7c3a486dd0f7e1c6450a829d02ba45c46718cb9000600c464f8d0d18f245641154cb99abe1a3465c81a10ac132e60d08cb899eb075c8ae4ce382e233a467181d7049e08aa65cc48d21b220f489490510306015414680a31abe05740ad86dd0f7e1c6435780b5015a18f434786890c9e33d40b78171197203ac6439185230e137c1d88451005211d40e98ffb002609241c3822b1ac9461e075811c99731a2c65c8cbd0a9a1a845bf5185816a029c0568689089a024c647851b1929321e41e9129051a123450a90d920a2060c05380b300a2012463e913d190d33d641e9129051a0c842468a1521b241440c180b5014e02cc056868919d2341489e916319ea0e2c2285171907a0a340c180a70166076c8c34d5fa1b220f48949051091a060c02a828d01461b843cf87911abe45f48c28d65034245c28c2cd5f22fa436441e912920a212340c18055051a028c36e87bf0e320c0c8c4822b049246128c4cd5f22fa0c0c86c883d22524144246818300aa0a3405186e10f3e1d2450a80a70166074c1469187843a0b4c8a38332a30b2854053918381660ab28c0d0d9107a44a4828848d0306015414680a30dc21e7c3a486df0f5a1d9450a80a701660f5c2d1822305520b4c1a88332a27b015405186e10f3e1d2436f87ad0eca1b743df871907ea0e041eb85a3043e088c0e982d3045644f4199517f86a20aa28bec83d225243648bdd0d31f1945e62f68440a2ef1a8428d899ea2e345b46b54d5f891a436441e912920a2060c05a80b3015a0154344844d08a21174807845322e2357c1469149014545c624690d9107a44a482881830166015414280a32292334c643802d2126064c67a51498dbe1eb43b2837f004e01541fa914907ad45be8218da2a05b1ab43bd4a15942a40b40cf8d72a05b2854836902ca29b17b48b0502da1b220f48949051142a355c142818300aa028c370879f0e92436450a8ccb107a060c05a80b3015a40b40d08d88a05b44a46ab828506061a2434586a116fa0ce428d82d31afe1144013821c97630ffc358c0550d61285602a90d9107a285482e9129215a2ec48288183016a02b43448f8d22e217b48b780a30dbe1eb43b2902d229a335c7de845119aa43fe1bf838b21fe0f52816d16f016a02b402a86890d42186c816819719f63ef42288cf906fe0e2c1eb83f519e940b605a80ad00aa1a246f08fbd08a237541bf838b205945be3449143091e45ba8a6c303142a436441e912920a2060c02a80a30dc21e7c3a4833905a6064c8a651758a4605828a6d1290d221a3c345914d19c609bc8b9c24b151545c60c98ce8a2df12340cb9068a2cb3ef46f051618a322dea5d8c19319e5285641e9129016a02b4348868d0d1e1a240d2905d06f228545d883531ab6363c8b0802703b611441378dad0bda273a8b0c83d01660b8c10e4bb1907a41743468691034a0de450a9129215a436441e912920a2060c02a8fff0d12183c30b8bb0942b0a8450a515f834236d28a9c6db0145452e1a98303150542b68a8827f1ab541c68288cc903b2402241ec19f107a349e145828d1a7120f68b2819f03424364344883d1a9e36d466e8d271ad60c0c8388489091a41a68348de0a0e3349c6b581d921b233740398183016a02b402a868901461b7436f87bf0f5a1c643b282310bda37847de84511baa0dfc1c585ab205b452c6e24d27a1b233740398183016a02cc05680550d121a2c123802703a607742288d271bc200c424490090146168c2d586db1baa1ef48af483da2ca064c0cf818300aa1a44346848f22a60de4838883d00e6) (ReplayFast.packedGroup 6 0x1fc344845107160dfc22684531f7a1c8c142818b00e6015405186db0dbe1ef43d686d30eee1d948ba8dbd006642ec68d91811af64684858824d0111468620184a2a30301fc344845107161134347829122fe460405c50bba20201fc34486e3093211441c58fbd02ca1504226845306fe1c8c14280730316015405186db0f7a1ddc36f87ad0eca45d46de80330dba1efc35786d30a860764009815b2176374420684a2a2eb01541ea8dc387fa0fd46e151018dc644048ba91a1091244028cac3210d221a34344868b1b9a35ec7bc8cf906f2464e1a98b58a2eb0f4c82951018dc6468c391828500e6062c02a80a30dbe1eb43b286dd0f7e0c0c28c90bf20c60f5285fc3fd1bbd418e37a8073001e45d269ed0a321191d2602a91a48e47062c37180730d121a2c3a4807f1f7a1264226845108a6009c1c587231a7a091c122828f049212346bd8dbd090600cc8589063232934f6218848d217d1c8e24c807f0d1211441c5837f004e3ef419080550d16464c88082471a4e0a3c05186df0f5a1d9469e87231a8134f602a83d507ba0fd42d58d3ca327126403f868908a20dfc2188055217e469c3b287ad19471b7c14680a28e931b8c3a4828d03161b8c039805501461b7c3d68765232644a46b28ca322520e1c8d3c05507aa0ff46b451a587f20f528c9c6e32326468e28c91a189de372268dc4ef1a811c8e03e86df0f5a1c3c36d87bd0e461b1c146816500aa1a243458d7b232a0924122802303a607741068d1b05a645548cfc131025d465614682a306a618ac67c8f791b99464e14680730316015405186df0f5a1c3c3b283d322de3514851820f00220f728b7c07300aa028c36f87ad0eca0e1c63c83d507fa353263cc38700aa028c36f87ad0eca465221ac07d00e6015405186e302ca1a24345828f224e44cc12182470492074c63c9147086a37228a3c68d0936150405c80e320f3037c2b144358dba1efc35786db0f7a1b4c03980551a36322c018843498f301cc02a80a30dba1efc35786db0f7a1b4c63c8031193e351463d838720f1327e02a8c9e98f31b743df86af0db61ef4369807300aa347c63c8387005a41e68c98084994713bc6b14c8780aa41ca3a4c4ef20a51c2e13f82891a611b8e344851322de3ef46ea86e3190e1d246da870b030a41e2385c70b050e1234039805503b2327e2d590088e93321c039818b06061d22643c0bd0192328a3a4c2870d123ef46ea848d00fe015405186db0f7a1b4c3a48d890c5637a48078491193e32523a4c6891f7a467c6ea848d050e015405186df0f5a1d9464386e10f3e1d2436e87bf0e320594148917f1bd2451c87a85a3043e088c0e982d30462186c19c514785220a1c03f868906fe00442288231015618348a34c879baa123402a8d4f0b560f6a371c5130d1245bc7de8dd5091a01fc0398d6b2202353c14585ab190e1b8c6da818b2341321e2898d6b22de031c643828f1b1146868cf86891f7a1ac46ea519f8d123ef46ea83f507f237147b98de8a33b353c32686450d121a2c6ea919b8b8a46662d58b82a2670a3c899516f8a2614646f0470b9a9e45bc82e46e380e6059402a86890d1601f488082972022353c123834f0696092414581d305a60d4410687130e161e4c3de86e30e46028c15181851b12408c68251978f5a1d9483951958b560f7221ad15d010a10d48c9c15b0025327e1268c9ea323182c7fd4c9f993e45728c7d17f204633fa8c6cdab06960d7c6ca518b82ca1a2c8b8cd3922e20d2a8c4c2d3069d45fe03f917ea30b0e2c8c0c0d508f145fe248917d81c602e28b8c35f1a694596344860d0c2642348b1c15d1359451e14691470669321e03f81650176031c05e80c9190e02e42488d832266324a8aec02d0111456605582b0a29f1934322868b0b8a428c5c2514b8c5635fa8a4cddd0d1a1a2c2b08cfb0a9a2dfa89ec6ad0e352ec60638485176141ae23e8055070e41aa87ac05520d70fe41eb483d907a028a806c24d22953fee02a83f907b5343612590d499674034051483d8dbe1ab40304165a1b2059405e80c9107a31cc66c900f22f920f60c9883c994732548078de8990f35ac63e8d670a36403c6b2483d82ca031c062883d19da321c8218cf0990f059406280bd18ea032467f900f107a44a46749163034234120b2d0d90d12321c0b28cd51f7a45f20b2c1930342059250accf920a6120c0b890b082cb20f489481651a1a0a1c50a81ada08635620b2c83d142a321c89e8ffb21b244a4828818300aa028c0cf86e10f3e1e4436e87bf0ede1c6437a905103061a240d6816502c6003c0d883031b563ef48bc8dac83631b843cf87911ab633a46b586a10a6e152c6b441ad8306029c0568689035a06c46d58cf31f7a05bc0b88dad195a32142f68049087e114c04941b18d121a2c1818cb316fa2dec7de86a1229d06b66ad8ce9194635ac3508537036206b45d390f511b11b9637280a29ff7064c0d0906a9a1b0a1c894828d1ab533d61468d0c996733e40b781711966322c80e8ffb19ea346a835c83d190e44f48948cb121b241440c180550d12067c6af8303050a028c83586dd0f7e1bd438c8161001a08ac1188249229237547de914ea293436441e912920a2060c02a80a30dc21e7c3a48a15014e02cc350917f066944f6344848f1baa12248b2506b907a44a46438cb1033e))) (q (q (ReplayFast.packedGroup 6 0x35ac7de830322ce3782811c38722f137466b5849b1ac536f618186a116f936ce0c5818d1b6935ee2f68d5899ff416c0514c8b8506400a643c17122ed2dae3b1876f8f7e1dba5b3c07d051e02e25b0c07f08991d2602a80a30db61ef4363806100064022391c0df03991b8e3508a528c3b34b48998c7a888f32148998d5a82af0594371872302ae02ec06280c7017a032443090b122020a4c811807919fe06b624a80b882af055c0d68b6682af2d840ab86e30a62111c0d6909f1ef213bc6a08cf91af6061430e8d94835b111c5b081570dc605940d687230d1636f43a4829301c60d3c05c84ef024e01e467c8dd1191604e40b887ce96cf41742234b61893e055c3718165035a111c3a484ef20511d262a0868d2046158a223c1570dc61c8c2778daa82af1b8c391807300aa055c223874920ba12346b98db310c20a041fe81850272281605186db0dbe1ef43d686c70eca017c00283d48e93111c0ab83d3035a1b8c03980550c9a191434585c5091a410c3a487650f5a1b7c051818502be2d847bc8ce70b5628125b0c64507a619342e28d490b564232430cdaf1ef233ca223c1570e462dac1fc847f02ae1b8c0b281ad0a82150c03980550e9221840af80a316c2111a430c64507a619342e28b6682af0f4c3718165035a1504391807300aa1a2c0ab9181052221846de9053190e0a1c81d80a320f2432a81dc68b030a40ec6795079870e0a440b280550d1a1b7c3d6876507ba168c10f801f22ca038c2b14c87a2521a2c81d8d5a90c3055c1488165035a4604391868b219601540d686e302ca15042a1815707f211fc24f80730d1a1a24345838707aa1d843b287bd0f5a1ddc36f84a308ae10dc43080a302be20cc83c916490c344a434482870c3231f443080d522c9055e0d687230dc601cc0b28055091a321c83d90430eca1eb436f80a3030a055c6de8cfb19e60a4c8c74dbd9ef2408c6d74157835a12340398165190e41ec02a86e320861d943d686df0146055c0af81850ec21ef436986890d1610c485d8dbd005a021c21b894ca08712341e9805520860dfc1c3914b214642fc1ed514b8d1242f603f8450a0f709e4143828b1a5a352403e917ca087123402a83d507ba0ff42d58d4c990f1c8c0d6848d0dc605942a0854300e601541fc9043088e321c2d5907b1a720a1c81180a3030a339a643c055035a1b8c0b285410a861c8c1e983f92086111c24686450c9a17140398c87211941ee1e986890d16428c2d5807f08a234b40139114888f12341e986890db61b7c3de87ad0eee1d9425183d507b6114c1bf84472145410e1fc872307a606b424686450c9a171437181650a82150c0398055070e0f543b087650f7a1eb43bb86df094610dc38d8c8782be028c13c828b23151c6e344868b190d06b6371849b035a346c38d90298c5635ea38dc165016e1a2c39186e3093646340d6c7230dc6126c24a864d0c8a1a240d68daf0e3641746a485c521791c6e0b280b70d161c8c3718495035a36bc1a5835f1b3506b6391871b035a2dae82e862b1ae506b637184950e3606b414383f90932126c23d807300aa193432286890d1617145b585ed16c2028c0af8c87a11a184c5c34b6b80aa35fc851907a96c31b7c3d6876507f201545b5471b8e461b8c24c8b610e3636b48218d968e37321c5b081ad050e0fe423d80ab016e01cc02a83870bda452c10f81d3046240a438d514b8b4641ac3b182ad0f7e092438c822e990f2d843718499016e1c8c0b2868b190e432e81d8dac990f11ec03981ad050e01540af80a30dbe1eb43b283f916d70e1c1ea4b618e461b8c0d68499016e05943458b6116d636b41a5835f1b2d2dae3718645093619342e28723016e0594344868b0bda2e0c2d5917096c31c8c37181ad050e126423d80b700e6059402a868b02be028c36f87ad0eca1c3c8c581d90b5641ac10a91891b5906b639181ad16c244a482e8d5a96c31b8c0d68499093611ec32686450b8a2d840af8b67a11a16ac3158d3096c31d248b7914a8e930a041458d30886b421c6ab41ad8e4610d489481ad1ab510d639186e30932126c24a847b00e6015432686450b8a1d2469e8b61086a44cc6ad8d2d20460a2c64390cb0d7510d63918c85086a408c0c28c7496c31a3c040845708ea1a243458b6916d6186c5b347498e4611ec05b807302ca1a2c0af815d16c21d2421a91331ab60d2c1af8d58886b1b8c24c847b18fa10d463d4b618dc6126423d8d651a8a10d614584348e9300b41c38457010e1b5c3d687650e911c8e3718723018a03245b091751ef213bc67c51758a62427a68dc495093637325b0c6e30e46031405e80c9220201e406390b11b7a0c0c05d816500b6193432286890d160f4c68d916521761714807844d1a9211942d58dc308522d828b2c2910171346e37184991a3544066498f7918e942ee1e9864d0c8a1a2434585c5142a3de467d8ce70bda466250acddd0bda2852858cced1ef2360a6decdbd1ef233a48998c749b7b324c8998d669a371c8c06486e3092a14646ee4a1587a6193432286890d16466c6a447238dc60594348868f0d121a2c3918227060644047de84991a3636f450a91811af6120c858919501020934310827315152856371868909323ef432686450d1617142418dcd1ef228548b289509b7b123468dc6e302ca440424c85410a86) (ReplayFast.packedGroup 6 0x346e34685611a3636d46e8c5192051346e344851b1a3636f4679854d0bda304a6e1cdc31b5a378418186a1229d370e6e18db5060617b48ce4dc38a3636f42f68c1a9ad310942f18fef00d5337604e864d0c8a1a243458c4318a2317418185ed16f63dfc27785c52332316266dc36d05da3326097801721a111466ee80cd19f506c60b29051013a31146b28d2d00ae12240d881430ec2028c228809d188a050c06d8cc90d1a35ac42e806f083631e62ad8f988ec335942448d2d00ae1b7c37087ad0f3e1d943c8876118f235aa3b0cd6509121d8466444519ef211446b3485d8c9a19146b185c522f245aa0d8cd65091234b402b809d188a036c664816520a219343228ce910ba06c405180bf019a31f46b3807900823264212841b0b7a37648b58d6b0a8212ac0494cd5827e019a64cc0411f1106c62448d2d00ae1b7c3d68765036231e62778d63070e45e41ee41b1891235ac28d81b090bb33a46b284891a5a015c0b2864d0c8a217405180cd1ace40ec24a849322f235ac2e2916a90bb122469680570dbe1eb43b2885d1ad6374424a838722f2359c1eb83f71ad12176370879f0f2212243b0d16d1ab511460618c7d02db0104864416582ca0a141418d3882cb459c6ad41578a36368a04fc22b001a07640b38d450a36353a04ec68b02ca05b481e909118f201fc3b0885d013202740b6815702ca1a243458cc71996027c664829706960d3c123835105a6009c7d98450813f1d840ab8cc70d1231e47de8cd50862217404f8099013a05b47c680550c9a19142e290a1208a273483b90310d6e403c1fc8cd898f3424463c46ed8f3e1bb263cc76110ba026404e816d02ae059402a86890d16331c665906f00fa404414b824704920d2c1a781d3208121760b2900502ca05b463c8c99212221743b086891f7a05b40ab80550c9a19146638cd5199609f42e2848d0b5641c440a903e90bb0594802816d10ba059464cc68b05320d3c16f8157199d217642e8c79a122031c062816d02ae4424661485da1221d840ab8ccb19ae331c244815719ae01dc0b6903f20dd1d860b6815702ca1a2c149834b06be43a20b6c15702da4244668416d82da055c0b28c790ec244a4226885d030e451424c854121b2332c661855720a921763448fbd02ae45bc0ab805521b2332c82880c7091a028c36f87ad0eca217487f914a90bb055c665849120a91d863448c791f7a055c02a885d0132027c8a2849922960dfc1c590d919a633546e180330ec121763448c791f7a055c8b7816d18f24364385843102ae01546658cc721421234063885d22960e2c66983f50e921adc004820e90bb055c248849910ba336263cd08b1a4e05b463c909102ae41bc6658cd719aa331c03b8489193213bc8a24c99818e015405186db0dbe1b843de87ad0f3e1b1c3878791018e055c2778cdd0d42336c0758c992206429266dc07d02ae015466d915500ba3314015803303ba00a41c48cd299b7055c0b284ef19ba0154098812f05a6083429c8cdb000614140304c7998f2422e894909120dd327e6bf85ed1aad31e60b68d2721b20f4c82981571996335c6638c79030e45148718cc298f301dc0ab8ccb018e31e2226d151215a355a0b6c15721d605943478689193e05b48948291200a422c837849f00fe1134228918522c905b664f815702ca1a2434590d3228e01fc7de845119aa00940b65147a1a6349c0b2900502ae3e340b2805519aa331c66b906f00ee122403e912722660a3c8a38cc518e645140ea80bd0c164022869cd27193e055c0b280550d121a2c869843100fe1144013802506fe3f9466390a1091a0f743b487930e2644540ab805520ee3322869cd2721b20f4c829815700aa331c66b906f0b560e1c89383dd198a1da40ea87930e26083a837c15722f5327e8378c9f016e44a4845909182ca4012845c1571f1a059466c917f21a5327e0ab906f2116327c86c8cd909263352845c0b70162055c7c681650d121a2c24a849919b237740b685ed0046091c6b34c9fa0de02dc0ab8165193e45fc8b84c9f82ae45146938165200a11ec05b80b102ae3e34344868b198e335c86980772266091c63981d3017a327a837c157211641bc8a2828d212141be05b80b11f1a05948a3849920de17b46e45091a1b2032423d80b70162055c7c680550d121a2c66a8fbd21a6335c8939133048601dc6628c730492028c018845721220222845d0d9211545e62d58d2ca117032423d81571f1a0154146908b225241448698499228a028c36f87ad0eca4642845c157051a0fe4064847b1f1a331c2d5908b21a6126442e508b82ae0154899908b18e521760ab8cc70b560f4c322864d0b8a0a34064847b00aa451466e86a110ba45d605186df0f5a1d947fd5171a1b233628b7d0d919a9459e1448d2ca2b740ac363506f82ae0594344868b19aa358c837816ca28b063c86c8cdca203015403b86bb20d5306e69c864d0c8a1a242e28dab0b56306a865c35316a542fe1268a86a17745148ad50698d1241a20abc1570d12294c3068a4e9f6701547d950b18c360f7284fc2d3233d423622984b6a0f7198485550798d4216ac60f4fb3816e02c4344868b048e090c0e982491f651d8603086c70f7a1d841ea4d1b9a3640ec821905b9b7a40a2821cdaf092636aa6dec68b1b7940ee6b384931ac540a6344868b1baa)) (q (ReplayFast.packedGroup 6 0xcac1378a8a888f0c0c07086890d162d6421b8b4f028642a4034443981c23de434886450d1a193c1ba814f202510ce7bc8def0c7a1a24345864f090a10e42198dd516d2106c2358fa71b8a138c65e84d716e5027e03986f50e32111c04f48218606055c385818b00e61a4434786890d1609cc60f8b09049a030454388211512146c21c8d4f0146076489c4c1f813a1a2c7bf90bf186120c618180e11ef20274348868f0d16193c6248d890a362174418814f150a09bc6888a87049e32040208095209a01a47ba873d194e35dc6c384d716d9306e0208f96982b02746248041166a35c2609c18b00e61a246ab8c7d19d205c40608353173b06ec4af89590e0610e488d4b178dc2028a311c68d0d22055c1bc8623162e01045ce851b166a368a5cec04117392fb628d8b9d90ba2cd60a390c8962f1a44347868b04e62c5c1818b3516f2146c682900d19292de63458b53150e0d4c1268c74966b1a2c6768c811b1205c428d8948962f355c63e8ce91ad605c41a9851b12b1188e04e868b188a312461d8f7f0606432a115c22b1a9d158623e90b2819f015c385818b0ac2188c18181d9045637a423e80ce84571584020851b1f2e2172067c0d900e63624067822b0145188e0208d6b0a3621740a790c88ac31a44347868b04e611d42b083031612188c6c18de9049a146c5434b098d221a3c139868b1902325428d8a87196a2174542c0451f2d217634886510c8a1a3417683752175188e3458457150a2d94126851b1b111586348868f04e61944322868b1aae31f46b58d670a36115c54e8b6517da32d419680451f2e0bb4593422b8dba1efc38c822b088f092482541658d1a15846ab8ce91ad6359c1a9851b0a9a2e720abc6890d16059405680b30306055c6688cd7198e01dc02b828922f6449c8998243048e12246628c730492006401b8447170602fc0c98cc2888f027461b845908ae334c7bd8cd882af05940c180b3015a027432686450d121a2c03981570c46314469c8057162e349c86f885d1ab6111c12380271a9216f46dc8f770b4e36bc061900890bb188c0b28dad02ae17b405381930342304a311c85d013a31740ab8165016602b4344868b032606846f086a116120c0c6b282470c46365a584cde1013a31748a4849f1b2e051c86249b18bda2c2242ec15707a6059405980ad0d121a2c0c981a110ba26c420d8b79003201041238b3496f3029c0354b35966a0c0c82d86890d16146c6828c950bda05c44a64b3598fa33a46438d6a936302747bf8c69187636f4622913312ff321c618485d82ca06840c9815707a6029c05980ad0d221a34344868b12fe04b442e82470c460ddc158485d90ba37444d1c51b1b7925fe3468561013a3dfc6348c6118761a842a68c1490bb1a342b0868b1ace33a46588d6b0a9a2cd460a832d16ed055e0b281571b5a34e46d585ab0c8a19342e2819322be33cc28d8c1b0bda111c0b8899882af05940ab90a30c8a19342e281a11bc21a848a78c1f02ba26c20abc64502ca02cc05686910ca21a34344868b0326068468d8b790c3a091c31182ed06ee055c85d461d90ba35aa0b2c61d013a30dc34581650d1201f414782470c46333a30ec68b02ca1a2403e828f048e027430e8c5101b602e44bf83d31a92410c3138db892ff187469c8dab0b56191432685c5013a31440b28227088e36b4345868900fa0a3c123802322661944347862321f20bb469e812f08ea36bc09f814308ae326c4bf461d80e61a2c0b2868900fa0a3c12182492266449c0c5861d19b632644d14d4981b600646a0c41d00d5268e04e89a318b9336e0718493017132660b2807d0d161a2414782470c3a006406d80b907c601aa4d1c09d0912310c02b8c988c47036c311461d831601cc322864d0b8a414c83e868b02ca1a2403e828f048e008c12182492266449c11386510d1e43e469e847519b6036c31180b905da04bc09f81430a7a326c4d1861d1a9a3524673855312f6115c6cb49a39b2a33c46cd8d9f0b56154c4d14d3d81c606b268dc6450c9a171404e8c4318b23dfc83c8c6899b7027464c8c5c8c4700643114c99813a310c6308c3f18620a2401b845701862e0e898808882cb193432286890d1605948bd818b1b6636b469c8d5b09de17b42e28dab183616ac0af8b829827027462883d30d12357c609841b00d6010c0208c9b133531e60a781ca970f24b41958940836301040354165836245ec66e8c79036245ec0b28b8709de0f4c66e868919b636b46798d5f0bda304c20d8c99133605c46424c139b6a33cc34686890ac236bc2a68c1299b713bc1e9917b1f6645a48344b8799ba2e1c63ccf9d028619443228cda970f191432685c519ba1a243458b871fde36b25c3c6450c9a17141818d3d0606191432685c501b61a34344868b16f215042b18d690bda2e0c6ec8d410b4a354a5bcc3030d121a2c2f68b870d4246720b2c1b10d1a33740b28b790936124c63c4b7999ba370c29e8f9888a317b438d41658362337423d80ab02ca414432686450d16346c277849520fa17148028dad1a8a372422883030b56028c5bc86dd0dbe1efc3d690630eca0f5c1f68d97201f051c03750058c8a19340d88d1b09de1714344868b1f663fbe69c8dab0b5617b460d916317053ece344868b1bbb0c0c8a64d1b9b860f4c2498d1b1b5a378418186a12291) (ReplayFast.packedGroup 6 0xab41bb81570d9609d2115d129013a1a243458ddd188906ee05186e10f3e1e4429a4157808a3efc17790f2801b00340ab917b199e02740dd8c3682af0034663805719ae01dc0ab8cd10e16332c7c686890d16330c0c38353019645ec03e84891ffe0924305824503a64022006c157001a36b46b9822b034a14dc31588608a6f36d428d85371b1d18760238f748a6f02746288a85037635cc68a86910d1e356c137824b138d08ae00681571b5a01cc679818521be14dc6b98cf3019634e402b827d01461b743df8719013a314406780dd084a18740358d5b002a08aa30ec27d013a31440ec85ed045a0924126904b190914de6b984478c5236e2115c0dd0d221a3c344868b084a3e4c0358019008209dc12240cf9ae618ac6d7409f808a01aa006c157001a027c7bc80cf218e35fa067c157001a027c7bc822b019e419c0ab800d013e3de429b822a88673de422340cf819e35c2115c157001a027c11586510c8a10cc30e82ed1ab21886344868b060626c230ecf79032e111c06c8c7884571a347bc869106ea08ac29bc0cf088e053c0b68a85029e036403e86910d1e1a24345862084571c2c346869106ea3de411590b71ef2111c542814f09120d440c5807302da015c3158c930c3a348a223c09d20ad08ae14d8197013a193432286890d16312464f912b01b220cc05c871b0367126c2e2409f801a055c04e809f18ba378435081b30376365a0d9c09d18ba188c5428d96813f08ac0068157013a06cc04f844718d2368c0ddc0d900fa1a24345814f150a06ec033444789121c2c0c5851b0d4221740c981451f3a01cc22380d30395111e4298447200e02a405181d10dc2150c3cf87910a6d1b8e04e8c451efe36f463441b39b1206cc28d80cf10b908ae00681570e16062c039809d0d221a341a88375045631746a28d7f1bc22a1402b848f1a3e187460d8c8e8c47347c6bf86910d1e1a2c6b2826f060645ca115c68d02ae1a441ba800d013a027c3118c431a9e146c3508853183608aa311c0570456306c04e8f7f0dc631a2115c489019e01f4385818b00e61a4434786890d16111c054822b029e2a14310c277048a0064033461d84a203047ff422b813a3dfc634900701461b843cf87910a75033e03e809d0d121a2c62480d9029e2a1406781bb8032010488b8244819f02740338c48813f055c006809d036606ec0678c431a5a353c1158821013e36f20ddc1930019033e00684890376034c03c815705361a2434580b90c3a337418185ed019e027c5bd461d813a311430e8493019d06ee02b8157001a06cc385818b00e6208463e80c10ec2028a0d9c09d189234c46ab8831019d00360ab870b0d221a341bc800d036635146bf8cfb00ae0d4c06581bb034237820d9c00d03421a34348815706f2027431186f5189234c4676906d1b12015c0d942438d121a2c2f68b58801b1a34348815706f21c2c0c58073013a003462e8d451afe33ec02b835301961f8c03e81bb1bc2188404082430a82158c41b87030f3e1b8486180a2848711ec12146219afe33ec06580730d12323c2238171016e258c4af85410c42150c80f41bb99f6062c039868b091e1a840518ba716ba1b6c0ae87bd0dfa06ec2a58dde8fc735fc67d83530d1a1a441bc86890d1635942b0c30316b218345ae400d8d1a1a440ab8379001a158437a87e312fe33c404e8c3b00822cd24bfc07d0e16062c039809d0d1a0d4c065897f188642d450385410ac620dc381879f0dc2028c277907c940f125485b497f81960d4c03e818b00e61a3402b848901461b6c3de86fd12fe090c2a088370ac5090e02b807d0d121a2c05b824304923ffa4bfc18b00e6032c02b848901461b7c3d68765013a13bc8398c58906f150c0688041037a04c404984ab00d11f8e298870b031601cc22380b70a82150c3f18ce7228631d402b80c101461b7c3d684ef0eca41cc67c47e3831601cc1a980cb12fe31ec0b887e3106d25fe0c5807300ae20dc0b8848901461b7c8cb909c906f1a245ce46f58d1a1a440ab83790dea281c50a835312fe42d46a7851b106e06ca50ac04117da34124bfc0d10082062c03980cb00ae1c2c24480a30dbe1eb43b2868d0d220de40d98a15053e122402b897e942b122402b90731ba9281e04e8c3b1efe31a41a9883b8d422e9a37ac68d0d220de422380a90dea28541a98a0700ae20ec3508d4e942b1bd4682851b22ee217464d80432031281e1a984890366325428cc1710a3225624bfc68d0d220de450381b30c5637a237ac09d187625fc63445618d1a1a441bc870b013a31246988ced20da015c0d98d89182a015c0c58073190202fc05186df0f5a1d942779074888f01f4348868f0d121a2c817824283671c2c0c580730a361a8442e8ba7028e23640da81b30a6e028c87b8790801b1a34348815706f21c2c0c58073053610cc3118439088e01e406880b9092a126c83e9087060628542b086dd0f7e1bd438c8a89001a14640b34a898bda08c2223c1570d1a1a441bc8433088e0c0c34782730a322de250aca151b99111e3858d2d19d231f402b835302e2304c28e895888730274344868b188a30ec2f68303232510ce344868b193e44ac8b0429f883601aa04fc04110620c0c0708f790e16062c03986910d1e1a2c28d8d4f00ae027c3df86dd0e1a10cc0518439088e0a7c6d19003150a)))) (q (q (q (ReplayFast.packedGroup 6 0x62c0b04c73869a0b047d8433f867e02e2636c293034634f2634c4c50e7931962a984a298c30e041ea4c5d8372021c62cc6d50dfd3156169821298a315c42fd4c4da0fe0f6a624c6eb0dad311615c83049887116c04344b5892612d261fc145039530ee00283d4986f1d6422983a498631e448104c1f89ae043260dc6ed0d653056022806698270e041eb446d86c20bda138c46d012909b6138869d04d92fb61c4841507992ec63bb84a2973b0c041a8834497070e241e64b7ba27a01821c6c38f071a19625bcc7370e592dce06c814920c12a26060803704a22a225b4c41d013d2d660758b4f8282045259ac2490d952c2683f83d6951301c48324a8580e22e0a50ac0572011281e02b8cfe8f8b02fc84947c180ee2ec23dfc48522011ade02c86b68673015c19c47bd80ea447a3dac0c923411eb603b90228a77123c29d47a980e2448a3d3c65b1f5d1e860278fb68f3f11fc87a479d80e245723cbc2832135018602a806080bb015402e406380aa018a02fc05500bd019602a806482c301cc0b0420d80ae0832044c071011108b603a822c82c701cc0b1416780e6059a1ecc05907b10f5e02c83d6810b01c4042443d80ee10f21eac05907a90f7602c83dc87b701641ed421180ae084210ac0570429083e02b820e8427015c109443b80ee10ea21fc077087d021e0388086811701c4045423180ea08c2220c077088108be03a822e8f27196c7cf4439828a10e239dc7b50e751c863e087208df71f0437d47898f5a1e22383c7ad0e0d1bae3d686ea8f231ef48a9476d8f7a1e723aac7bd0ed91d4e3aa87528e6b1d5439a474b8f4e1e5a31cc7c50c71130e3a584c28f1b1d2c3c6477d8e961df23afc74b0ebd1e2e3c987a08e131e4c38446b98f3e1ae23c0c79f0f211dfe3cf878a8e071e7c38146af8f7e1aba3acc7bf0eb11c163df87048c731ea431c44c38f02130a35cc77f0985004e35c80128d6b1ad400946b38d66004a357c6af002526c602b8c8a8dbf061436f49a38cd63f8a4bfc07d1f891a1e32d8686929b196c7cd490f80a63e1a430c0e11f21112603f8448812b01e404a459b8cba166a225c07f0895113e03f844e8bef1a242fb424780fa091a11fc07d047d090603e824090bb01f47b843118d160c4233fc65b0cfd138632f84e08bf71a242fd409380f2024a048c0790121025e03c80968b3319742cc45a18cba16822cec65d0b39167e32e859e89cb197c27244df8cbe137a271c65f09c517e634485f88bfb1a242fe45f58d1217d2340c65b0d011a1632d86848d07196c34143178d160c5a189c68b06250c3e345830e90a701ec7b1416980f605a20b5c07b02d5033e21880ce813b027485c483b828244d241bc0451f1120c606e8f929043027463247e3813a31823bac09d18b91d9604e8c588ec3027462a4747813a3122392c09d18891c6e04e8c428e33027461f4713813a30ea387c09d18611c2e04e8c368deb027462846f3813a31b2371c193028a04ba370c193027a406a36fc07301ce05bc0b046dd8afa00a236dc60904dd1b2e13f80cb06a60a8a328c1930286332228cc7250e310dee354831d1ed10ce6144818b0606400c19c870f0f5a1d1a1b9c37b0d2e0dca067c00d05261a2c7fc853701b6146403e80cf0032049c03345198a323e32311c74b0ee9146628c8d7a8c4301147df45618086335229bc0a30a330034345829306be44441a544518f7a1bca223c0710182094401b80848867004c87e8712853f09d4122c0d50561055e01283ce819f1a24345911481470274626400da1b20034894917b019e363c067800d0146055c6b9809d18a203648948d5b1b5a1a44347814f150a019c68a826f00860104023824b195a321414f8da682af027462880d922521a443478157048a09d40208067029e363a067c0a308663e74051843301b2003406786910d1a0dd40a78067002e10e60c982e3025d10ce06780a3001a44a404e8c4908661b8a14fc47702ea116448340cf8146003489486910d1e033c0ab8245048609d2122c0df05220ab2067c0df0522033c158424380824342115c1930171059601383ce82af011486840cf813a0db462640a3801a44a404e86910d1e1a240ab80a318a236b46b98d5b0bda033c06e816500d6010c022804104de32d464d890e82cb35cc04e8c51084a111a067c0a302ae033a051c68d0d22055c1bc800d22521a2434580a31afe33ec6b283530ac1028e346869102ae0de4006822b02ca03740518303048a0a7c00681570d1a1a441bc822b02ca028c1818245048510d60ed820284870c0c06e864d0c8a01ac21285bb08a106c60ed820081470374346869106f244a42268d5719d20d4c051841b036233a428c8c7c814744a46ab8ce906a6090c6b58495019612240c590511ac6016405186db0f7a1bf421a8079106e06842a04435891241440c58d5719d2032c02c80a30dbe1eb43b2838706a61a2463e817112be42c44b142438a3620ea0b2c00d02ae1a343488379045644a421a8303048a0594121868d014e02ac8774243a2521a343488379086a019c093862082cb05944d183031b1234141a98242848b1a3c344868b008601040238c9b08ee25244a68437128908ae894809d087231220abc22b001a02740ab8c50845708ac04e8c5d02ae0032115c00d0456055e06d829122521a44346868f0562) (ReplayFast.packedGroup 6 0x8720b3c51b02cd338e0c7828d19c541460698090a0970a0c10a5045878a013c2cf4db59ece156a571c3191b6921ce571904510e604244c55045820a042c4674ae3913a24940838ae2a087087c00f80b8a0531ec43ca8584a0471a2c18c869ea03f131433986589f5b1aa47d64fc9808601b276ac5690b093b0e0ca8f689ccf15bc7334ebf8ae208d611a85f69d6319cc27a4ea9875e0ef40144157802e055a752c32b06ad39ce2b78e6b87ca1702340c6a70d01331e66380609ccf17642cc4e5f870e409272ac01f0439393625585629c9339c473481711c65216e16788398e6a1eec33d482f8cba181c34f474b80f201f4139826d0c0e2112399c74b0e6520a615b8105059d1fce127824b1cbd1fb672a824d1dd91f7e2b485868fab01f472487d502e205d473747d59c9201e403e8e2f02de39323e9c7df0fda1f4c08587d48fdb041c08288288fbf1f3c3ef81090fd91ce605780ad0e7220bc3f9834f10712156016805c90730074056812f10aa40bc3fa807900f620e475c86e11da9215617a8e670fe91fce41787390ffe0074056812f015e0d143f98e670fb51fde158826c8fe71fcc3fa852310a11fce05880ad014a01fc03e903b0d2a1a942a081cf0bf2216c42a87f70c1a1fca42ac15d10a9216e03f807d00f63ac475f8ec11d863aa42a585ed10b5215642a860d109d399e0a28141105520be3ff882f0a46410c3f04e4980f201f403d8e451d4a05ec733482f90aa0cb44174d1b84e602bc05282b096f3121468d4845802a007c101483980f201ec80f482b80f201ec3f7ce4920511ce605687ff015e20ac7e487ef0e720d3c056801d105e35cc0978b7900f220e472481c7108a394674c81751cc939268118e7302ea394241cc07900f63b047358e49108a05ec0e38ea88e731ffc3f7882f0cca0afc05780ad00f20d1441c8323207a0b5c81187389f9320ac6b985230a3e1fb23e4cfc90f9140a68148ea88d870b5c36187baa083007400a811c905703f43ff9041105e20ac5bc8848a08341043ff852301fa1f7c4249043865a1fda820c5230fc12de619688549093199415f82cf16f20b5a422c84509f2212281fcd8d0d3d40f633282bf06461d3281dc66b0d0540be33586a70d0540a6735817b1c91408e0b781711c6940860ba8e52a03f3ae473081751d193b5673081711da9406674a8ebd02ea398a809c29503c6087a50dc2910f490e7651f8a2b073a286a806c6930d1a07ae0f481eb0cb1402603a827b21d932c61c48cb0a00f12241c385ab07b940162d583daa00701dc24387909fff152429c4ff981aa096404a4fef81be065405c4fe386da0aaa7e2c0df1f7f065c05c4fb7851e0ab27d9c493096d08fe0ee823e982b036460a47c38f861eba7d7c5d10b1a3db67b686788b1715a42c54fa788ae115471b4f899f120bf27cfc6bf0f6d3e2633581951f113e6e1c3848507fa3e4e67983d49f2317f430084489f13074435282f70d053e1e07080d31c79344668883da9eff00b422b80868877146c21d4f7b809e046a7bac5ed08793dc68908084983f00f460f4f6980fa0a5c05c4f639f7a3e046f7c6010bed37a614c821c9bc3101c6efc4d70a151ba620384d70dd2017a6eec29306991ba6374810c9bb303e41a44dd58706374635786c89b9b014c2ca82029b93014c014451984f60a8c28c911c9b8b09ec0eb824b0459370e24685a507ad36f605b80ab043e00640354d89892e36224bfc30d12fd0ace06a809485570acc05482aa9b733f1c3a84db586760b0418746c5865a1b126d7c9e70ba227821e8c1c707a136b62b385869b571a9c34f411f81da0d2208cc11f002e04626d3c3b509c9368e35287929b3f137c6cdc6530b31365e14b834c9b2b035c25c4d8987220faa1e8c5630abe0df46368376878f0f1c00d83d09b0f035c04a4d83809a11941c583c884ab01c403a82549aff0ee42724d7b8d52156a6bbc2b706560b5a6b9c4c509c135c61df859e9ad708ec18a4d698ae217d26b3c5750051359614b834a9ac71ec433d4d5f8aea15cc0144d5b86361a7a6acd10506ad095615082549aaf0ee426f4d53847617da6a7c23b061d0c2615c83089a9b07741204d4980ee01d42f74d458f6619ea2f7c5690bdd34e614b830d21b934c602b87692102402c8448009041d34b603c80d30171349e02680929a472d8485e838b08f131e60708c789a3f1b543b14d1b870e0ffc68ac3d71a23456c03041ad832e03840d64d0582f60212199c27f06a60cca67fc65d040533ee2bb85f499f300cc1fa83d719e7456c02f4cf18082024a676c199200133a6304847698b3021462c81b899cf036c66ec0471f0d33660a0812e99af13841e74cd582a204ba669c0c30072116c0444c518bfe3142659c07300ae0a240c58cb286c7064c1b181d099a3038c1564ccf8062018236ec57f0db9332e05981ca99931dac1ea4cc7a072083a662c49307d509c626284de84d309a413842a98526037c1b182a8998707548aa8cbda0720832626cc4d042132d607182b0996310541f54cad89021e42653c19f0171327e2ab81d086d30da434f4c9b805a100c22d8c9980be32568908086987f064c61f4c93834204ba61fc36d187d323e30085fa991715c42cc4c87828e1882642c13d039532061b18c7d8526443a63dc287211131e62ab81ce86cb0d9434f4c758606)) (q (ReplayFast.packedGroup 6 0x47ae7b787b10c6a1cba851c633214547a608281ab2341479e0fa89d095db479c491852315d9479e28e8529124147960fa89c6a3c7147447751e189be0e647b651df8716477602883caa3b703f4378458ba3aa162a8ecc66f228946e61608343061d151e065907c8a8b0cac2a3854f0a8a0d5c84e8fce8a8f0cac7b091b90f5e151c7b28fce97df2fbc293852912f9475e29788f097df2fbc29789a097e707d451f498997e61474291898897e72fcc29489868d7b1af433c4f6d9eda3b524dfc1f5137d2656296851f0a4a26526b1c2b70f56358a451c1071145436e31d863f0b7531ce0b48c730625170e3d881050b85421e06d90869acf159c33190da878716842cd83c31acd3f6e1908fdaa3ab1ccc16851d38cde0f9427a51c98cc647228e8c1c70abd473e0fa8be3856e0b3219dc31905820cec1884977a39e2f8c4bb852713112f8e294852f17c5473e29585250a5a25ea8e6c04b0125472e14e826ea3430cac8d04fdf9fbe19da8e4c5cb0cf1471e1c88497089531ce0b48c72a38b19bc32c51c3815642f28e0d0e7059e0adc583519ba33619ea8dfd0bd092211e28dec0b5069935163a186611a8946ee18e8daaa3730cac8c751b7804a006c08d51b5895a02e28d9c109059d46c632d86a50d3d46be17f8d12a35b19bc27a51ab8cde17127e5c32721e23f2c622507ba0f6439a8d4c6530c8e13d28d3c3b71ccd46960cc91a381e605a28d0c7310de130263098c08a33b042c084887aa337170c3d85199899a19628cbc01b040536ae32d8daaa32b182c60547c38f8619ea8c9c4ab0ab5464639a82cea17342e47b0518f9ab23d828c6c3c3231707ec2cf5189832202e28c2c4f709f225ca8c0c39f1f5d45fe14782b0a2fb19bc2f3517b883217142f04ded8322073a681cded0a92154c68151798cc219945594ded9a0215346f650f589ee13e456a46c58cce1b1262cc0bf18b133560d08cd4821f00f408746bb89161aea814c5cb205141fe06590f48fe7032483f47ed8fe61fb282ac07120a93ffe2408ffe8f7f03243df511f8c06447a1b1c0df06c543a607390e886df00dc1b750878522421a0b3c18d02cd407e32f901ea00b12348024c438186310a7f7c0e31f6534161498fee993700d468247bd8186326a3d6c2850f791ea624287ac8a77063c29d42db805a1ea20f2c1e505b544ce0ce9132a2ef06740b450eb806a43aa75fc6031d7d36b62e48daca2e70cac7e74c79832e31e2134c0d704d130fe06f8c3e9a83036c6a0479d817a1e726b4c5ff1ad103ee0ce80faa23716bc88d51718d4a40ea42ec29510b945be2d590789d633ac4370516d8522088a087c4d7021d3e4e011801704052816502800100163e4a8b5c0eb002e00946b983cc85b70b6c110516983b608828b3c6550b81458e2b885ff0b353e467c885f6a2c318bc7cf867c9f130d847c4515f87020f628aec0d7012d43e612586caa0f342b483c504b83b2412a810c04f0239394628f852d0a5625e2611ce511d812f7687c90211d552f6e07180df0ab9174e2e98bda8b9f174c2e785d718452f665ec8bdd0c162f7a5ecc6130c1a2f628a9c6710ade16ea511c5cd1445454606d82b0a29f2b445df810b12d945365108bdb8bae297a50cc3a1073e28625ebc5c90ba617445ed4bd597ae17345ea5135805a44d207dc0fb06913fa602084251fd145260ea8289041933c60688cf0a28f010c075813f022d08060ee8200823f067408f51458cb20e348a1c57b005144f61a7834d06323ec289cc0dd084a01a289ac0bd1ee2017269cc2e11a7132160c980d3190944ce24c8540a26303cc86648df91be23cc0fa88e099b303ac16e8cd8a25719bc2dd5127833e0d32891c1db0449447e11d826ea237191c31f864d0ca63f84148821e8e0b1c1438651178802116c01c80c308fe0e04839876321021d643bd83a309f6128a35dc07300b2063435d9072a22b0e0423f8cd30dae42041ea5111808e108c0345109839a3eb40e550298cc6159c8148678a20716ac83750f582f643d2880c6d70e0e07da83ec1d520f943fe07e8d72a1fb1af433e5009a23a1c7480450f982f605bc72550f79ae60f2287ac251010943be1508358a1d705ec05f8086a1d300d40ba810ca1c7043486fc6eb0ded312601a80bf1891437632984e286df0944044436986de0da2869c1d50419432e33c8fdf059d3d062068f40a193076450a50c783ea0b44399858ca12b0a0c84a50c58f8643c2861d0ab0de142fe01c824d150934366868724907320e487350bb87da17a285cc7b11fba1bc285bc56f0b3542d62f485e70ade167a3e2c0730f89170e7ee82d08b7f170c32385be989305ec62450b3864e1a8a858c1f50b1931260438c49021942b600880031a2942a63ac86c8a14b1b1c81583d49a3f347c04346818cda0bc43404cf9870233e2851c733059942863ac83a29ab71a2c6ad509d8ea61f2a84dca15212700441ee509180660fd43d4508b8ade1702843c0670032087283fc6cd0ece0fe41ea800500bd0cce0c38332a0fb09f450a50798d6e083a3a6c18b0e9941de160907586360c42839c38107e20f52838c1d520df0a2c107506d89be046a050c3d70142083a834c04101a201a2833c75b0ee13e8e7d183eaa0cb15dc2fe50638b6a1e92830c29504b60ab282dc46520af0e2c22450558502030484450539fc2) (ReplayFast.packedGroup 6 0x9ec58b4a8986a609fc54452c9a2ae4552833c383087a419c1d2525180824942963d14b071600325a7c4c51ae62d3c26f52c58cc23db2960cd7300a2137a723c32d057e0c12532d2c114ca391a961c6050b41361e23080491b0d4b060bd8e46a2df12348b752bf817a018295ec187019a1b9284ed09d1d494aee2ad80e10abd4ae600d806aa56f38fc73681711ce9393e71b8e2d1c7212340ea838107e22c22723ce4f02de391a95ac3f107023a9e0ec848d161129960ba8ea694bb297452f85c914c94ace52f91e7a3ce279a7cfcf9f0c5d29762e885cd14b9440601b825122020dba72ace5501711ca63818728a563008c08a52af805a0212956c52112154aae91b8114a55309f41074b4f81d601445a752a781d6014408a52a58932415a8abd1570545436686c870aa5471b343bf850aa5430e1c24283d6a53f00b402f529d814e02d425b444b8922112a183c2bf060d14660eb824b0a314a6e7f58562a5031d7c36c51fd808a080c0fe86070b313b7676e91fca3d7078c14a821ca1473fc40228c658152019a555cd3107ae002e00580111429223e1fb8c64911b17fc940478f80ae0b62102c2050c62428a102d1eb0cf1059602981650409112624c844889f31e3c44784f911192a865528aab09f622423c7c5070a022a820b1c53502c640cc3c74ae19f422b826cac4611b293f3e352867e8f9347fc07980288ccf199c3e48fcea53306b424984f4a52f1824155483d80aa20f294ac07d00f209b43fc52938b6a32c2948c48b20e54a3e03e829501714a36242838707a94a2e073818502c53266203845919311ba6079917686cf00bc374435d86ce0d7434f528987020fc4943c4d707454a1606b849108c2024c941c01b08914a062b885f6a4e749cc3a7527f818e018293ec57720fd3f367e690e6a4f745cc93cd09d161549de19190e4a4eb12340ea8b08a4e71d04872527182161bc27cfcf9f0cf149be15c8638a2933f7415c84bf0c7137466e8806085ab0afc19182d49a9f0c6c6a7507f8c06354a219c1d5086645224cac03520fd1fce23f87f2931326544c4518d8c1246326b8c6051ae1447e18d911e86df03041b74fef88323fba64dc0bf19352ece3038bb2a42b19b435292148e9b06143a643d18d520f42936c03b07f60e042c1926b89ae0e9a584c5ab1612440a934c4030066017a933c7110d9a499602e8003041d498e15382a5017149860218068a4bf042c873525d80a20f226accd590cf1496e15c9259820a216a6dccdb91615495e023806ca4ab4354156525380f201fc23b42c585860b12928c0d1012915ce2b983b30b31493e81986c8a49b14c42af524b8c362b92452c3271149492633885c0976715d40fc859a96972d2c5d9520d8ce648328ecc4c523b140463a390110e1d343615c8d0ca3330ecc26384e29e3719bc8cc4ee980f601f47d84e598fda3c6c72c82511dd148fe03f923ea48f0cac1938a769a1b0c9c18347198e8e00346868718a48b0bb409382fea1ab0a3c2fb5011a02243541268724988700e4621524386760bea920c19901e604ba91fc38b0051113e22785730716167a14bc297048d343634482071a1948f62f6822ca297452c0064397872e1122398c73105993c7614c821e9df73adc1a98eaa9aef199c6bb4b4b97120c8c5a54b0b864e0d5a57fc67105861962463cb0b118d28261938afe93fb00bc02f49ed93f628241918a1693d727f44f589ec980302a4053834a96b73ca477d824b1e390b16339919885870b0c162802893fb0cac19689fc95ab2b54460850717792b5628084f91185231e5ad832d1631141656a88c70a0a300291dcea9099b19cc26682c50cb148e671091351cc522ee19188ba940b01645024b5180a2046a587cb51065a2c3a585c32b064e2c2a91bc0ef01e2196291ac0ab016a074219fc33d067d348e30186891f59110e23a8d2308863e828f0c4c523c1134e2698f6c911748d427e8501111548d654b8509111948ce33785bca463324c27a4add95ba148457a522f84a244d2916c0a9014e0d32915c53122e548a61f2842aa3db07d48f6522786560d52912c1f51389176e33486a50bb5129e25784a70171488e1d884dea147428c2c352218cde19648a1c57922851f0e33087c2a43f0d3414c85be97a717445e9521d8caa44aa804c27b2011358e3328d62a437171c3c95219a3ae28ba8d9c2b72365485e0fa89d2a42b0bcc3414db99b720b3a8dac4a52369484e1cc8270a423036403745058a0a2f0a907c2a1141d48362658658a4173aa42cc4d979f62365c1885209877a1672508c2a1142139ae3378e6aa40f0f9421652058ade167287ac019004e0f225e9c2a10d792b5656a88c695ef13e427e850111852b867de84f495ab13ec27f8bd291b70adc33282d489ef236c56a8af709ee2ba246dc8db21ea140c56648db959e13f457048c791b6231c27b88d4a4070b2418752018cc219943318b46a3ff0c44189807d05913d5e03d807d06253b768ff8f570aa63b728ffc54b0a923b628fecedb1eaa15347ac42c9858e0b240144cc38512330a8dfd1bf08ed112e1c5844aa3f7198442d51f98bae19f27eccc69097512fe25f86371fb1469e30291a69fb33f6427151458d1600a41639144a3ef07d42e891ed8cc247b28fac3bf09bd47ce1c5844ea3e319843328b48a3df0efc13851eda1e2))) (q (q (ReplayFast.packedGroup 6 0x200405780ad06020afc19183451cb207bc398885910551cc640081a50e621fea72cc0af0d0202b4180834510021ff419180a50562396494a485981fa1ff440080ad016202940578e550b8e1fec15b82cf0e5a1cdc40f8fc30b4e16fc40b46818b8e1a0439c80ad0162029405785c70d02395403e807b217644f432a885922f6206440f861b102d397e2428e5e82b34204946415582aa05648125167876e494a72cc07900fa396242cc64b22cd215e03c807d1c5e38ac1258e30909b38ac2c18e36909721342e488570a3a212a426c8590a3a21328c2c6a7243545ee03f807d0bf9455e0b881b8a267168c1ee50dda1020f5a85dc07d00f60c6418943c38c0a0f0a855c6050b3136861df90dd1ae11e6676a8f6d0f3218cc8c8495d92c6184c4ae4cfd863609641498fb1033602e2666c5290a4a262a5bbcb770a46147c4a34b77929214b45b6494b92962ddc29489489297148c28e894a986b01f403f8c50977b181c1e2918a95cf08ec18d911f147b09d406a8092940b15d40fc8d70857b0af408082ce93cf0c9c9398b0a8e5f1a4c2b1450798d6141c6f545e5a2421e722c4c3f908064c046eb450787f2375a27bc7950e5e18d42c443118192031c6c042d9a2ca16f20e2c1d50421070e16c850713ce05146d28a3d0a0e0b640a28143189600bc4f38da50262070c6cc80c900be1b1c366902b0efe07141cc84d70a1615246d0831109de10a2188c65d0cb6179427785a322be364a0e2c2d90a0e05140a18c4b026200bc0e18d990192017c363902b13ce28120e1c2d90a0e279c0a28da5038a070c26b84f7083e36420e1c50705b20c440e181450286312c01781310cba197c09392dd25322b9c0ff8d13177a2772573c27906a209241528d6f018e455c02f4a3d8cba196c85d4a059b4a197432d8a050bd10c4616c8507028a050c625802f13ce36940c981c50262197432d81cf0176034c0708c831b32103402f86c70d9240ac80a831109ae13dc502d2f31b2611fc1ed85a30bc10c4616c8507028a04c487491a51999071616c85070262279c32e865b0a86071c0df81c5028a050c6d28c4b005e049c18884d7080e142c3c2877f20561b3402f809b019241cc6cc89a51b25153e119830e896319948558be286234b746d286430d36364497383ed25e636d420f8d9304f2366423f91a3019228146668d9703160d1c6c642d989aa0b62166c63505990b6628382d9024e197c4f842d993ce12c451e863f0c76190c34d865b0cbe1a6432082d305b22ba427a86650a6219e43d78f650a9e2bac351832d15720c44187913323d617d48d5924b15cd153e32f865b15d20c848628aea85b30b6432d865f14890b6615b89e7096228f498186650cf21ebc39b854f05b12ef65de865f1389153e104863f0c76153c2e28bf38cba196c2f04bbd8cba197c5f9454f8a9e341a51ec4b113ce197c2778a3d0cba196c67e8bbd134a341a5deccfd0cba196c2a58df3134b10642f444b18d26157c2a1865d0cb613bc25885e9134a141c09889e71a0e31ac6eb802f018a0ff4951805e8963141c07e89a5024e4b7432d815105f21a4c2af84ef0ac612540d085430262279c1f684b125d2142c3bf86cd177a341c635802f018a017a5dec65d0c7e1a6c349865b0bc22ef41bc916523552ef632e863f0c76196c14c917a934b141c4f38c350a0e490c26b92e70846051c6c844f78cb6197c27b810b230a269427e8bbca487141c921814719dd490e92193030a0e279c2a981471b4a366421292e78cba196c2f452e3a0561e12921c6930ac6141c4f3865d0cb6490c2f48c34a487141c4f38425186b051c6d2450793ce1a6c349865b260e04d409b92e70a02141c61a8cef1a0e30e417f82fb05c20de406d806f260610942b14c35a60e279c97385010a0e4b8c34d8699186a05b460a80d900de490c98181931b6a072c05b930924c609da984c65d0cbe237c08289dca607197c51e524381b201bc9819308986b4c1c09b8c4b25ce14040c9865b05fe197c985891f15be468c9218c3502ba2ae2985c65f020a23b2984c067182a011c68b530382da305463b8d29084a107469091171a314b9e98192e6a60f197c26a8880a60b456c94644c388c2035c24884b680270e1426180129b6b1a4c6da80b8a607196c2808109020e24a2980cdc700a64baa6f3c1d52551340e36a90ea977b2ef4085896a99fb340c6f38cfca5ff40ac3ab52fd88fe4bee7c1928c9bcf152c2a98de6a5f311941e752e1885610b497092f788d6349a97ac4130832371a68fc0c3251a115c68f52f39b4a10546c852f1819249a2977c1bf0a7e157a6acc6651ab14a660c9863b0c824a6405c52ed808e2e0a975c65d0cbe2e0a6dac53d1b694ba6349855f0ac614fc7b352e78cb6197c57488d5020a2642972c991021224a2971c65f0fa54b76321869b1dd21ce24f3c9e725ba197432d92e3021636ba971c65d0ba223ca4f3c65b25ba279c08588f8a5c3035c068842ca5bf197432d8a5ca5bb197432d865f147e174452244b18d2612c40e28562a51300f49445233a46646ac96dc3e50bd14b6630192d78aee17da8e5c3231eba0d5411391caa5ab0a6482952d383ea0812172c6590b8a3f8414c82e504394b461f285baa59f07bc7b752cd81b20732162c2c500511c66348868f04de1c62547ca930c262a3a965c055018e) (ReplayFast.packedGroup 6 0x39047148073018a4c4498d8e3126524cac37e9326a65704a471680570306123c3c8532986a232d298dd311032638a406281a11c82060c1a9931b264f06f42a58e3ea637064c71480c50332389c03981291c5a0a2402b81830dfa4c6c3c8532584ae3342991c19f1c694c8603981991c4d4c7e1458000a63b117425b531b891e4c5a98cc48b262f06847204cb98196031c3d6ce29029e37d2174c0c722a904a60948df521924c5a094d3110252064c71480c50332389c0cf8e35014e02cc02e86c70d9e1c5c39590c9043a47ac0e981db1c5e38ac87c87ad197238c2094c0b3015a31c46378031006638ac71b81db043e087433882e902520e3298bc0b3043a029c00c812500cd2b5656a8066a627029c0cc8e27034239040c98e29033e38d414693131c861a8424781391bea04c42a5818300de019c0238e370a7238e420d91388a734a4429c93158f021d9a989c1391bea04c48888e3700de10742128e391c7a033435d53119c7e04e40c98e28a61f095c156530d822e02e414990d0a0cb0a3471a828720ca38ba985d0c923d54c262d18ffaa60f037c115530388fa0e0c21e5301883a390a97cc47f0ef64204839414f829e432432852b988364ae47bb51398c4e38f2868c6291c61188638a876b22bd053e8688e4301b244e4718814f0c4201bc0338e2b008e38fc3138e4f083638f289cce4921a344e48688e38a273107489c52f387da10241f583891c6d44e606c9138938309b412589c0a5d7061c974c2eb1c694b560eb8283041d4b460718e3d08fe1204964ccc71c7140e681c8060a56f31c4637847f090238e445d8e40973b09ec12592c9173a4472951c13900c943de02390f6a533107457b5295883a16d46de83eaa4e7005403f80a5022e38ec721806b084a38f420e8fa71c71492e06d80b8a48f061c13f8790a487389c1808348a43701d414290889b9305147194213a072084a1c6c38d1b913e9e89880cd00b211f403b8fa71c620a040ac9089238b06148d28e269f4f339c7d380cd08fa38fc44781590ef546be3158e30a3470d7c719519d9c5e38ac718826d0496272a8c8c62b1c79434606c814321a238f48c5c42500dd434606c81432222064c1e9862b1c6218848688e3f1c5600548bd80b7221e46161b68e32a2f7459472751678192018289cc06f029f053c719513187ee38fa864c2e31c6542ee24683daa13b3fc47155065a3d60b7c7194fe1882e1f3a7c4c07521913a9e4188e498c52390a69cc5ab091a420480b83d719e700448814a0987f245ba225c45d089500062d380011411331e2778e40801344c47194001800200246634c3f969638ca5d6c19f173204bc00b8e3f07ee0ff41fd8e3d1bea44e47214b999c662e060a38b579bea2d561fe8e3e96972d5471486e3028a03cc5a58e271c62062c71a8f890c563e1a5aac1850312061c7138e411c6a13a42788c7118de2d5496a8e2c96ab13bc69c8e2f1c7249040a38df51c7e0ff40988ea7200a00146794b4ba482389c0c28b15987e38a257bc06f15ab051c71948cd8b560e0424683dc8a0b141456a8af70a12140c4664b138a46258a532ca651c912c1e5a18bad06462e02545ca8b162a0cb45ab4a8b86560c9c58348bf917e29e4541832d152522fe9238a8106462a2a45dc4e709da3f82458c81b117622fa40dc81b1161231e4638b4a958f2c4c1968b54862b0c6c18a4aa1973225840858ac689f313e45505041901e235a7e1c4f30cb13a7e7e18e9f08b238f27e1c45b08aa38ea7d1c3811b8526364c68d9c9cdf197421a4e5b80360faa64ecd2503863272641c65b05fe320a72cc65b235d3916024811c960b013432e865f160936e63bc876f08792f7609882fe977f014408e4b0587164be254bcf7b137d28261458748937f196c17f8ca8931b070c65448a7838637c2452c63f0c764b42451cc63038630ca43ad013143609d242cc65b05fe312a42bc461238d212e32d82f91b4920b602692ea862b0c540cd830e837f06fc2af481f90ea2634084892690372294453480fa33a228c495480b864e0cac582480581ba4982400c4d707e223023f8c583177d1fbe1958a088fcb2ccc5ba832317351f6e4ec89bf14251f5654b852d12091f3e023806a8f27036c037474b898a4712398c4130b310d163028344886f08a403f807900fa01ec0418e5b1c8a10dc0ae88328cd32f7495b434d8772367a1a2c3bf24a5045e1a281170ba2175c40988030c0a459a1a2c80b0a422012189d09d22e5045e08b881a839f0ee41384117901e0c4c05780ad014a008400e801500fa007c2e381171f461e9c3c986970d4e073c6398669069a0bcc82083448cd3131426f83b910950d362e387930d4e1e9c1a682f6822f461433480af015a007403e85c7022e19fc342869705e606d66398738822f19a42e38117169e1a1208bd185014a02bc1589185101e005400e81170fa606d400f85c70e6207f43a586970f251cc603c807d04da1fe44158856836b02b405281cf00fa1f5473787cf0fca06d43f84345815e02b41a2807900f620043ed881f0e621fba415c24f049a39e2407c5c71b46206a3ffc07f00fa41923fec3190e711cc6193832b10591a0615c8db88627206c18985c7069b19b47e7880b0a3a203a189c681015e02b42e387310ffe0d3403e807b062e0c4c32586970cfd1cc634087db0ffa)) (q (ReplayFast.packedGroup 6 0x37d471684ef1c722d548b74167803a04a412380b902ce38a47c39307235d059e6dc80f31c4e061412081671c7600740948247017202ec6518e2d00ae01cc63e802521da1e2c1b186250bd642f2120c2411c72091c6518e2d01e6389c0398c7d004a168c2d383eb1c8613bc1f68cb10832107471f8e411c6e38f445d8df486c703cc71381850c26328c7168c7d003a04a412380b90176090471c81671c7603dc07a802518e231bc7c48e2f217a17cc7e14241803a04a412380b90176328c71680f31c4e01cc63e85ab091a090471481851a62426a120c0bb029e3e1c898916f1be9059e244801d0252091c05c80bb048238d46518e2d00ae03cc713807318fa03941b18e39025613bc1a78e4106020634813816686c7328c71685ab003a04a412380b90176090471a8ca31c5a03cc7138c7d090a0d8c0c28e29029e3e1c89890791be90d8e0398a0715560b4c5d6433185c238ca123cca31c5a0cc41238e2f048238d40798e2706c638e424d84971c8238ec0c6851b0bda1104527436386c638f46518e2d0662091c71781d908f603cc7138c7d220616ac38a8f890ed606342368e41070e126471d43638662091c717847b194638b40798e2718fa124c24a8e391c8216ac0c68f888663090471a8ca31c5a03cc71384051c7a124c24a84911c72390471d85ab0a3612846fa80c7018a38c47148e3f07fa0cc45e4812309520d8a250ce27080a38f42488e3b092a390428d8493094216cc2df44a19c5a101471e84931c7216ac5264247848238d41238e3305c22d2a123c47b194638b402b80f31c4e01cc63e90ed2112402c8408247092e124471c8e3d0b5633cc236c47b22620f5a123c0f31c4e01cc63e847b194638b402b8b170df2422484080ab048238d40728017004638ec22082470602059c720849b092a38e471e85ab070e41ac1eb8df507da2eb40908068888338ec23d807318fa015c372862321121ab484085eb1ad2110428d8e410936125471c8e3d0b560e1c1eb84a10879110623d8025002e110421f83870706114c71c8e3707960fb420b8df508da0192120c0f31c4e328c716801d0252090405d8405017238f42498495092238e47208e3b0a36401c98a853a848303cc713818b194638b402b807318fa09046dc8b1721121e0484081231eee38e446690051c6e0fb492b8b569eef03cc713818b004a007409484ef1c8238fc350853b1ffe146c71e8e3b198a46d47c042418cde168c0798e2703160c846518e2d01ee03d463e802318e231bc32c8577048238bc7c48db9891e12349644241848e41d41204ca3a192328a2dcc5b70b721962682cc6f18e212342d180730cde19642d78e4307fe30fc3584ca38046087263ecc7d04f2008c10e8c7d190f0a349744c7d851638b2236c1311c7e04e47198e2905c211b258ac18f16960b8471a4af78efa2bda3d6cd891bea152424084050c4e390c20a8e3724d21b443be88750f6900261f68549080a06340c4818f1c4e38a471a807b001249a4368877d0f5a125c68291ae801304c400448bb80aa152424084050f221ddc3da88750f59079e6388c6f117639040f38e3f0a92078c717802700322c541f5929307da38dc7b18483093e38ec74f87ad0bda0e0c6dc4b158156125c1f185fd162a01ac6fa4b15881a2f6235dc4831945186602b8e2f00ea1b1c3c88e330a7338d40c38b14861b0a3c99242e58a9a062471c847f05ca38fc309853885cb15340c48e3908fe101409486271c8638fc29c86190d420b9435d8e3500ea389c717830d2001318671b8e39070211fc02c807f07da1014094849918c238a463e80db249645945b382931c5a38bc71a85ab030e437490d4c7d893e10a2630c49f029e10a257bc4a310eb114c7c047ad880a127c71d8e9f08fa128a0cfce2d03aa38e488187150ed612342d583db033e44c471e45b3884a067a1e9c0c50272017a198ce2d0b4638cc7c28fe3051e092496c8e2f0f2e4ad42f68e37089638ea178c2f1031e062471a8e29234631f2178c3f9080a123402c828700ea1e4436382f1066216ac7168a1b10e90cc603a8287091a0164202917485e3016420286e50ed64c22172c40500b2053c6738e291c6e06241f7908481f70a441568249223611fc1e98c7118de12641788e3b20d61d8c3b490970ede1e2c3d685b315ee38bc14385ed0f521efc312822f06020cc40af8e351c4e03ec1724af7893238ec835876b0da20fe4202825710eb333c71547ada026087c37ece2f03a616a6143923c85e3168c2d58e2d052245b415882ad063a21d430385e105e238ca0cfc0dd15ed04a60cf8e3d0252120498b4129a646067c71e84052642064c71481291c5a015c0c18289162e1c0c0d08e410a9a1bf42d481bc8dfb029c059835106a60ac471845a9a62638fa202c0c9019a1eb21e1c3ef18c1067e7bb8e310dfa37d471983c32622390c0948e2d014e067c64381471c6a38ac033828903aa006c202820e87871c543b583c32622390c37e8df5025238b41f6841b084238e471b85a922bd3dde9888e430dfa37d40a78e29025238b40c1827d01960f0c1f6841b1c7216a498c8aaa880b168c2d48f771c710f0e37e8df5014e01ac00d8017013e4c447218feb109a38dc056929d078628842028e3ea6231bf46fa8425014e2bda37ed323025238b40c180b3051206640d081931c4e) (q (ReplayFast.packedGroup 6 0x16c2d1884d0b4e016a0cfc1c5006240e202dc1170b8e053c6fa81290666067c71685bf00b62d9c05c8e2f06c60a4c84a8e350e2240d48a086c70672053c1238df4833f0ccc08b85c7029e37d404c812922ca11ec1f48e39243a0ffc1a48e3d092212548328e3b1c820e1c0cf876b0da20cdc8798e2b0062467c0314337829e37d41c3819f0ece450403b83ff05220b4c52786b1018a38a41758337221d0d260a78df507fe045c04c8c7118de10141a48e2b21e6076c338838d1c6e2aac019876b0da2459a199c333109b08947164349829e37d41ff803108f63442199c117029e37d4094828b00b62d9c05c8e2f06c60a4c84a8e350e2240d48a086c7069238e424683328693053c6fa92f3029e37d419cc06502620ce202dc28b022e053c6fa8129016e11ec02d83331c72336c89c433387fe41e202dc14f1bea0264094834900b61da4098900b18aa04ba172c04700cd053e1728e43029e168c2d28e39066644e22d9c06b1b7a396a199c0dd2571053e19985b31c7a3fac71f814f109a393c715484d8b6638f41998e39091a0b947218feb1c6e0fcc1c083d70ed2402c0a78e2d01ba3a9c7188815212a38ba40ac28f261d053e56a8815066638e424682e51c8616cc71e8feb1c6e0fcc1c083d70ed6037402c814f1c52404c7178287162e4bac3728cb91c620a4450d821f109a2ecc1564b17a02638bc8b691691c6209b4715824b13992b5619982e51c86045c04c85bf15aa01140ed80290af244aa56ac2e5066616fc2d98e3d1fd64814985884c919b0a04844484d85ca390c2d98e3d1fd6213471583331c72123471b83f307020f5c3b1909701ba045c0948e2f233a075c8b28291092238ec15682490b510cce19984931c7a16ce17288cc86670b94721811702520ccc71685b31c62036c8b245b385ca3922199c2e51c8643441728e43022e04a406d8b67249638bc14990951c6a1c448a08e33028e0ce2172c2e50b6638f2172c14f1c5247140a78e2902520ccc7188ce701b649cc56a82e51c8212642778e3f18c245ec41b8e2a95ab053c7148e3b1f4e2c5c71c42e58a620ccc7188ce71c6e053c56a849f05ca107471f855d0802287a172c3331c62339c71b814f05ca38a258bc3331c62036c94c4333813204a46388c6f066638e4719841d028e403c097806d015613ac16e801b1f490cce1998e37008e108c719814700d92b560a78e290aa638fa199c38107de11fc14084051c6601640a78e29013204a40a3812f219a0b4c71a83d50ece42048a09089066601cc9214aab88fe0fbc6094a4f831e4ba2466c6271c8510e62038e3e844b43248b641e781521e9471586cf0e561b1c38b8099119a38d4171843903ce061c71441e7817602a40f382251eb64adc7178f8721f238a2466c0a90f4a38ac05d812905be08947ad81d3173a38ba462c031017601823a4c27d1972026409486ad202e019484f809e8df30ff42038e391c6e124c65845b98ae2167a29dc03119720184363871702520a046e2916f1c5e4a3c71644a19c66038c65a83690c120ab2236c2d305d632d419bce3506a20cda02dc0c51c52372408b8cb91c62101471e812900b60d8c66d8e3907fe169469e80c51c524c1c2e38099025e11b491a867309ea3d9c32985bb118911b665c8e31018a11068c28e2886c737d465c8e3105220a3c7168e2f0b4e425438a876b06c638e41ff900486c737d465c8e31052238b42d3828f1c5e42543889141052638d40628e291b920ce604c8129025e13bc1698e410d42338c19c9242869304a405d84051c7a045c65c8e3119b602e471c8491033e0e1c71d41e780aa3d6c8918e2f1c5601d41428031209103d638b8129053203d471785ed069238e42da90631c563714718821f003e079c66d8e3c81eb1224809902b0b4616d407a8e3886930a641c3902b0e2e12242f683491b8a38ac89987a4869312241c3902b1c6244cc175916c841b0d24713419f87fe370a0b3c189200503de2d19266801734c400583dc81eb0e1c1ee409fa4fe000c106409982ce027c718828f052238bc71680f70e1a02642d19094813303dc3868167013e38c41488e2d051e38bc0ec8099220638e204cc167013e38c41488e2d00ae02640798e2700e631f407b8db9225a101471e82931c6a0a3c717830301ea0c5c05b802507d613bc20c8e411c861a842d38b8481ef03cc7138167013e38c41498e35051e38bc18182911c5a076405b8c7d004a425c11885eb0bda42f471d409f81ee03d40118c7118de027c716819f1c7216e40958220833f027c7168cb9033e37d471980f31c4e03d407b8c7d00460b8c6828220833f059c054801715a9027e65c809902ce02dc0798e2700e600940cf8e41091e0d8c6fa84411c72027c2d185a726020faa04fc4411c7232e4054907d1c5618a4980809e888332e42d5907d1c5618ac7538e3c86c7026402b80f31c4e01cc63e9089210243b480583631c7216ac849910286c702640798e2700e631f40b380b701ee03d40128c7118de09041f68fa51c86091e2088e3e84831d2441e931f0b4600cc7218cb11c6d067e6dc82091972059c05b80f701ea00946388c6f048237d4314862b1c8638f441884251c563e940cf42418132015c0798e2700e631f484484ef1c722d5469c409982ce03cc7138c7d013206340c2818b1c8238a471a814f0532) (ReplayFast.packedGroup 6 0xc961868e3503ca38e41788009197203d4716827d09de3904350818f09d60e44249814f1bea01546388c6f1f4a0b7440e904885bb02640948131025e0b74719430d83ca38e4249814f1bea002407a8e2d02523da49868e2f1c8610646c485a307c6425471b903500661b1c21c927e85e3079471c84ef091e3902123c2d3013204a48cf41e5829e37d45aa800901ea38b413e814f1bea32e48b740f58012464400480f507da32e40a78df50c52390c20c841f1c7238dc24683810066429403040fb80ea0154018824b03ae018436386cf0e2e1cac6e2911d05460c94307879081eb002472480f5052a38bc0048c7118de091c71c85b5198a36241ca8e3b0bfa17b407d9169241a079471940fb9c5e0a7407d4247848e0bc47b98e3a85e303d414a8e2f0bda091c05b8009029e37d41788e2b06c614ea178c1db1b99091e0a78df51c6e0fd412380f5052a38bc004829d219245a44e08e2a848f03d42468295016e002465c814f1bea168c2d78217048e38ec1f18e3700660e041fa8d14848f38bc14e814f1bea10c42f685fd144a0fd471b8dcd01f738ac136824b139d03d6094805b1c7a417c71d80fb01ea38e207dc05b1c7a04a424980b90042045c72185b50832331207ac05b1c7a00240a78df5025203d47208495251e02e471785ed01f60fb429d8e2b0f4a1ffc40c40fb829e37d45aa880281eb053c6fa8b55090a01dc0048cb9029e37d407d8e43050203d4358883d0b4600c43d28e2a81eb053c6fa80990252293c0c78e3501ea04bc363813100c903ee0048cb9029e37d42d282810f822c54719405b80120a748d740099c62016c72180fb001238b42da82248013091c71e84051c6203ec00481291c660c345b382f108f6126c24b8e2b1c8238ec0ea807705162c5450a430d9c66091c71e84051c6203ec004805b1c86053c6fa8055025238bc03a8283212a405c8058333061a02e423d849b21da2c54720430d9c5e01fc40b830d1c750cce7178075080a053c6fa8055052638d429c86ba861b16b42fe85ed10310bc640a8e30848f38c4094805b1c8603ec24982f11c5a091c5b38e2f03b2106425d8fef00120aac94b8249061a1c3484b85a91c7636242d68f62861b0aac63892d5209638ac16982611c6646c417c42f1852216d4821424780b6390c07d8493083231bc638836902522d9c71782871fde114c00481d9055a0a4c1238e3508be11a471d8e37091217b41c1843d0ee21dcc80b871d0f16412c118832d0c4903ee004805b1c8631c46378e3901f60bc41868333096e0dec2508453091a053c6fa828f1c5e091c22f84691c7638dc2f683f5087a2dac1eb437b870e0e0471d83e31c6d0cce20f8e370702053c6fa841f1c6e00cc71f83ed091a0f5c3b586d106650da625b837b09750c361b4805b1c860bc407d8e39029e37d41ee8e3b07c638dc1fa8e3900b6390c07d82f107ba38ec1f18e3707020c321f1c41f26390f7671c848d00120e1c1b183d70ec6425c15882ab051e092471781d90b510c362468b0924ea0764715830d1c5d0d8e0a78b5685e303ec09482f116ce38ba178ce390012053c6fa8e3d05e238ec8358769201610141b18e2d0506412c3df82d3187d0d8e1b182271c7200240a78df51c7a0bc471d906b0ec61dbc07d805b1c8604a488d82911caa45942fe8ae300f60a1c2f687a91c4e1efc0af883286c70bc471d8e391c7a0d8c1b4d10b1c590d8e004814f1bea41ac3b1909703b20a0c3df8e330a7216a4149913a85e338f407d812900fe45947168e390516053c6fa8405141109968f590f304e9091e6388c6f04c903ee23d8e39029e37d400482471c7a10141fc86b7215a02dc6388c6f220638b407d8e3b093239041788e2f20c20ac4132c3691c6503ee23d8e390012053c6fa82471c7a0fe420290ad0d6e440c716805b1c8610c407d849c848f016c004847b016e02c4721814f1bea04a46388cb51a7a12441568e411c760c741238033006238dc715841f0b2a09946d585e8848f092465a83631c5a091c715830d1c5e17b43cb4247a0e21c141234363870e0f743b18767212e45041b190fb23d61bf21b1ca4f190e11b2123c387049231c483881d524ea1c340fb83ed212e16042f485a92376096c71741c587f2459a004c1c51c5a168c02d8e43048e16ac71c80091b120d8c71e8fef1efa33a41554363848e45fc02d8e43048e071471685ab1c72168c0048d891c76053c6fa8e2f06c638dc65880b705610d8e2f6849f091200cc2018e9f20ce16042f14009838a38b402d8e43051604a420c8e3d06c62d9c2778e2f1c8201d400443638936125c7208e3b00ee0022123c1c51c5a168c02d8e43029e37d412382ad016e09e4149828f0b5638e46588e3700660d8c2f18d8918a20f8c71e8fef0c0a11da1f1c14f1bea100c5ec436380b6390c0a78df507da106471e8e3f080a120c30c833387a61102123c1c51c5a016c72182a5066638f412383631c720f8c71780750506331c004c4151c6e38fc1f6814f1bea002445d43e382520f8c5b34363838a16ac716434980620ce69828060848f071471682a5048e16ac71c433783aa00c48b381f70e121b3a123c05b1c86168c2f181291b12091c24d8e411ad2468c71a86a10c1629a2123c24701710cce2d18e43025216ac71c849319b61064123c02107d507162d1822480b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c56296889895d314b457548a191424b94083810515d1228646a887902162282584c17d02ee279a583cab521ae2aba571c10520812b7e0b9835695ab42cc8898d0c95170c8c1834a89864e0c8c49f4a578a52295a52dc8fb0a52296a534ca430a5a23da47ac52d11e92776470852d13b9293e6a28d0c944b23cc2968a3e934326842968bfe8df31be47ea4a1f821622f250dca1b128e04244344a1b8216041445a4a19857e199a50acb4f13450a1614482851dfd28264628d72940f3f3485949f582de2c2a4e0c3270f85234629689aa919b2a2c58348c58222044c0144797830a1e5a3a5c65f0e951c663458718917701d496548b3832e327a458c4552605227e35491d0878711fc1e1484da0624042419c0bd253d207e01692be903b12446ca481b82de4a2a40cc5ff1915205e26292c0902b035c97b48038cbe47623ffc3ef22291f460638b788f83034c69347bf882612d23d6c0d301251ea60278fd28f2f02fc8ab414d829a20123c5c5630d2a11c23b9c24d255d0f2e026838b08ca0f2a1b2c49126390d6e1ad836487e70fcc7d145af8b5e268a3b8c5810bc11da62b78d708e930f9433784c509e91c463a992268e1318246ad4705824e1bf62fe8d728df3441458546bba0520e648e487b122921eba35bcc2102ba26da358c60d0c26309a324cc2b0c1630b230cc075214d17f6370855e83a3037c0e845cf81d648c22dcd1d51b590c0e77f83031e1516be2628d7309be01441e58025071e0e2c1c484f503420504866812f19b2003480f45ab8bfe16e229dc03907464a04043453983ea1e547ee82cd0b0d14662b285f685e70bcc81d44eb826a307a250c1050212255a24ec3b72585016e244805a873712741cd8a30873b02a4665439b873a12741cd8a20893b28641ce447b903e11ec083810b113d11ee468810515c9025e069809688db1aa481144418916152c1ea92e30a1510fe3b186c907aa026c02f443b86460cb45c7443981960d4c1818518880b160c03190a9074d0d9e073836687ff121c21d43e3892e362427586590aee42f21eec0771cbd0dee06983698092024a1b1c0b7051e3e42005c5cf00150cce022806c8663180c11d831b04e90c962b785d924110c3634b92ee85e3198452942dd8a5a25a214dc02500360452123c247130e041456f4247820e04244904241892211845b0422580fe12647df420f895611e20c8c1912599083615b92588417181c2cf41e78c92355a0f2c603047617ea0e2c0d70121057e32f869e829f12040c78790825303b40b440f78196233207ac81b11620cac19688b2813f05ec5444099819a32b202dc3831ee9002e5eb8bd48013035412c8fb6800b02a410e40018002053c6fa800501be38a400481391c7d002600581270002001406f8e2901c638f405d814f1bea015400487d10d5a0cc471a81870d75002e002800b1c5a0894337805a8017000400280df1c52026471c84ef01c638f471f8553029e37d42068bdb001629541f28a1e8017000400280df1c52038c71e80991c7238fc2a984ef17b6390400580bb029e37d402a85a30f5a38ec0b3820b13e90266005902b000200140718e3d029e37d41fc900480b7002c8158001000a038c71e80a9029e37d46388c6f044a168c82984eb1c724b447fd400b8d8e0026000800501be38a40718e3d0176053c6fa8e3f081a4a8a002ce3f1c620024716827d029e37d400080bb001610342088e3d1f0e390c0028e290df21c0c09c80f68017053c6fa8e31001238b43a48701232200160028e3909de390471f8e31029e37d400080bb01c238a409c81890a9606f4719835106a638d4170922c800b38c40048e2d04fa0014363902b206a0d8c2d5820f00220f62002c14f1bea000405d809902520014097813117320192002c14f1bea38c40048e2d000202ec052809918e231bc1698673000a39042748e3f07fa231403080651c5600cc16e81e1071a38da002c27d029e37d4000848b001606247148f872262071404f800519921c52005c001017616ac0054009813204a400490c9025d002600080a918e231bc09380091c7213ac27990528013049c0988001017602a40a78df500121b1c8aa909c8013049c0988e31000202ec054814f1bea40ac7198b811fe238ac8aa81e70b4642ea000c00100b638f2001c0330806459a000c1e51c72124c0a78df5001203d47168cb90252000c1868f691c5e057c2d18f7d1c6e00cc00087710d5a405c02e82471361000614d81e51c72124c0af85a307d60dfc0008e3b0252000c1868f691c5e17b4178908d0879057e0008e3b03ca38e424981290536000c1868f691c5e17b407a8e2d03b20bc4004827d0132425438690970ede08c418084b708a610fc0af820c8007000471d80770006002407a8e2d04fa32e40008e3b00ee053c6fa82f103ca38e42498241064a390c2d186f91c7d000e178800901ea38b413e814f1bea32e402a809902522854503800305a6467c82443258c520022186c3251c690a6e0f28e3900121064724400185e2079471c800901ea38b413e814f1bea32e41868e35053636241f684191c860004192c4ef031e390214dc1e51c720f9407a812903ca38e482f8009053a0c3414d8e35072201fc24982f11c5a09f40a78df5197202646388c6f1f5213ac27781eb1c7e3904014818f00560c9472184110001) (ReplayFast.packedGroup 6 0x1f920dec9c1064e24f459d815d1d8105860b08b1b163224bc55786610f860ae40ddc85b01fa042c6b98b0e82c305840a58d7303760cb43628aa11d3106ee5d3851f1735058675e8f3b02020cb40ae8ba6823f04045c341038636034c186900102063af406981270636034c18690010206047c1338e4b04c23ab401b81310a860c7412483471d820584755818718b205043344161828a034a08fc0d3024e034c18d830d2002040c75b8543063a0d1c7608ebd023e051477d411f849209fc098811f028a3aaa08fc1870379040e06986970206157c08f81451e521a5c06981030abe05140a181270dc2054c09882670492406491c411f81a60c6c18e811f024e0d1a08fc0d30d2e040c2af8543063a047c942825f02c205140a18f4704fe062c7108055018e3d2c0d3c0730a36121c0dd41619eb23d4c78f818d0a36121c29a878111763e74712411f81a61a5c081855f023e051479d411f81a61a5c081855f02a60c6c18e811f034e049c0b086e11e96406428d81011291058634b80d3034e040c2af81530262092437081431e8e3dcc0b08e211e7e40648488f4282c3034c34b81030d361a4427981610caa0e547c0919307c5058634b81bf25763d1c34e8160834f034c34b8103028a157a0b0d05f046a3ef208fc1451cc5040e08f81611cc6034c081855702c21a5c17981a6837b032c15187290379069e0a881231c89058608f85570a7a14fc039810301a604c42a1816100aa069c1978e531cea4a1412f826b04ce391440a8ee31d9e3b2c76880e51dbe075c0188dd505d10cbe2a180d30a7e14f42ab811f02c2069c18d831d024e05041a380011d32097c13582670871069e098831b063a039c017812709de1ce41a3832f02de03140d387010dfe1ab4819805f0dbe04047328f51102a0fd47a74101951204044b1432f80e63b8476d818b1ca60154942825f04d6099c40a80d7017209e47718ecf1d963b4476f8383090a075c0639024834f06140b780c5037105860b080d30aae047c0d380e706360c7437f9033065e05bc0938147068e37dc712825f18ea382a0b0c54301a6155c08f81a702620cbc0c2816f0372032c0a38160865f051c70142f399e2393486041619bee099c70b411f8aae040c06981310a860c6c18e86970492047c0b08171030a316401a802d034f05040a38dfe82c302042ab807302a604c40d382f3068e3b6c0c581410cd239d40738035028e13bc7018ee100aa02f416d808507ea1b4c36a8edf08a23dcc0b08ee3151212144b1832f2259069e09382f882ab3f045df411f826209240918ed702e2061462c802b006a047474a410381a604c418d8697049235cc3828271023e155c40a8b4f027e3af476b8e6302e248e2080c32d125d03fe05e885481a72e0406984a106361a5c1248119173214fc29e900109de03fc7368e9d00e6016408085630cd239d4942825f04d6099c40a81851d423a1c73e8e8b1d3612141c3827b03ae00fc06581552011040602c831b200239b418e869b0d221a74124839d0aae44247ce8d2d06963a8c05d80df1bfe308c000847f1d1600b40c5827f0df22a143d08ea081ff0c6c8008119063a041c123815d1d8a03fc1ce8d2d11b20d2c61140ff80b20c6c083824702ba1f4c8008119063a1a5c2b18669250a097c135826701ae02e413c8eab1d8e3adc7598ead019600ec0eb8101034e03fc1ee410180b2040444b88990352040c1ee410180b2042c08088bd03520f72123c2471196042c44d48d9820e0c9c44a8105143d22562918ac2820f041c50d88948f43114c22d90571d351be622b87a0887339f474384391d15041e08281071571034e18e869701a62d520bcc1930b15034e37c84a106360c7429f900102f2034c4af852311b1257e0d58105174e0574736886b8232205c7dc40d382f2034c18d853f20021be42508eab02ba23640828e751dae2d3c08c4179863621ac25040d3863614fc37c84a10d361a4434e910901a605e2435c52316f91e8623e8a8482f314fc8008b9d02322b8c00081791cd91be625086598a462bd2250c31b063a12844958697122e246432c89290df2285408c46f9924235cc58b46598d2e1be22c5d2bb0396157a250c31b063a2e145cc853109420c841a3858b0f861e844a7458b97320c7418d8b8509420d1c298858b138219646b989910f430b848b846598d2e2e6429f831d06361a4434d84a11802072c2b1834b052602bc1a386731aca046414d84c509be205c16188150cb209b42c887a08b171a5c5cc853f063a0c6c348869b094230040e5856306960a4c1a38d650d3a255c26284df102e35cc1cc8f73102a03f408a85f904da13344af81ef0b22162c4ad44a186361a5c18e8b8510d62eb42b18b81023212845bb811912ae0c9c5278e99132204cc6d18e25179303748c544a19db639d45bb832709412eb618d8b990a7e1a4434d831d170a1a742ab910901be2e745bb8957064e3d543158f2e973b205c7dd8d7297331a5c348869b0d3a4aec2af8b8f832644225c2c99f0a3e264c5c0c8171f7235ca5bcc5ad19612d5695d855f0326072a435c87110d221ec4359171169e2d52435c86b10f21be637c89c116d706949264b5790e22d5628f886e9323267428f8990949f2ddc330867b0f623f748738a4f1382144c1234b4b8a462ff258bc51f123d255e4ac851f12ad)) (q (ReplayFast.packedGroup 6 0x49c0b343a789ae00f41d345b7807a0e049354435808a10d22d9c045040615bc8fe443583b640da0b3c5b302ce10d22d9d0a3008a019c05487a503b616cc1014435808a019c05487a50362076c2db91fc8363108c0228e6f03b610d40d8821f1e3a02bc05b92c70406164491d443583b645a420b80450406164489541b18ce21cfc20b804522a610d42dd81b10c12194c2bc8cd68e7f01140ed8561014a03ac7548202886b1cfc02284348e7f454c20b8e668d6332d405b86b08e6b012c10145278a4e475a398c1d9050608b2099c81b249e04ca2ecc061103e00bc00045b38bb2454a0b3c41d252a16d401385b30152087a08fc47d019a059c5d84101823e04044a8472d8afa15fc4624005800a01aa394d21713d11c16297852b12cd1bfe41580008df30d1c1648d96826700bc062813300b91ac607184ba8c931ac432446b7a3ea194c6b84667876e179a15ccac31232057455a40738572148c03982b90a0714a452442b9857223ba189d0d519690ae6039851d11e1098633290ca82f33f7c87340d3862605e415c80d30a060984865852305e109862eb82608a0701cc478831301a605e487387350f76098428191f884c3199c13085290d6e31a428e852712f11ade28e89688ccf01cc4c4866712d6148c5e2466798d24862250c38909bd11463f78b62862701cc576430d8bb242da183c327087109860398988837f14844bd4179863601cc4a54161876e16aa081cf730be9034e07e80731ae62622039c0d3020605e40df80730646058407e8d7308a2199c1308741060e128418684d5130d0c3619182610e820c1c15f830d0a260c4a186c6970619199e07e8d7308a2199c26a89928ccf03f46b986670216291a333c6670d472ba44954667864609843a083070942135448f44a182de40f2228c0fd1ae61a5c2508451181e042c4db44518cce279c18984510a262672333c323057e0c360d2830c82c306fc081807306460afc0bc816109420b3c39687370e7e0c1c6bb86b682c306fc08180730d2e05841fa8667034a40f2333c323057e0c362af85310ccd098634b874f0f8e0d5c5b590b282c30c8c4244073837e0c6c34b807302f2040c0b08261061a06f46b985fd0a620cac35190c50f8e3f742eb85d10df2073c8e08abc8df31bc455b426197122afc8d086f1034a1cb42af8f652455058618d80fd02c106fe08180730636034c0bc8261037d1b162918b0284c3098436285310cd21be4503893d0a462cea37cc66901fa35cc37f810b0df22cc40b78ad48d8b1a5c2af81a50d8a03f46b986690df21bfe26a89348df3042c595815d13cd1b16340866882f301cc0bc826102f2040c36289e9057e23ec529815d24ee1d0c7e382cf24be03f46b98a468d8b05e418d81bd96fa148c4a84179863a1a5c0de853102f11966596852d1271156e4f8852d11c506f68b88b4f0636040c0de832b143245cc3e38fdd1402239493889d6837b0c6c039810301a606f45bb866921ce1cb439f8d0d13e605742ad41bd837a1964334cab10a46245232cc4d5161224d22adc51f126914d603c826c80e7049c039445182ba2fec0858af288730d5c88290f084d723e42968a4480e7034c1358b8100e610e443d89930a0226da21cc52d16950bce407904113260414575407381a6040c039826b17020bcc45084390a620c9c35187cb0ea62c2c09a817d16ad10e618e869708710bce0398103063a034c1358b810d2e0bcc2988439825a162a179c45109420bcc2808439123d1286579852312511146503845111aa14b443c4451940e1a040d5899088730c9c0d5852315e649e4351426b84be09ac1ca43f58cb224aa1cac39507c714b428f899e872b2ff4291899284d7034c039826b02050bce58a886484d709ac440852d10c509ae08c91711b4609ac51d852311d909ae135852d11c109ae193869702121a040d281390ac62f241708dfc80e70c6c039825f16ed05e62ad81790abd097e5a7917082f345c463c817880e7049c03941af8ba245320adc02500360472083c9170a462aea039c31d05fe04b40938b810d2e0c7409380d30b160c6c80081030d361a4434e8119072a041c73482f31bf601cc2b18e932212037c3158e8880e70154039831b072a041c08c85571ce206bc0d58171116a22e445b800109fa056c942825f04d620547488e851cf63a3c1c181d7007e3742179c119063640040838e6905e60f8c020800102e239c21f1c6970ac60e7606e8066872b21a44a38501129d0bce34d86910d3a03648844103872a1a5c18e831b05e628546b980fd02060f8c1ce83f512b214844aa8c6923de254c2ea895a87eb148c2978b9118d247bc5c585d5173d0f8e4a083dd8a462d4a1cec2b9020641ec5898ba505e2432a1cac31d112a24620bcc55f028a05e21a5cbb324150cbe20c8730861b0c6c5bb42f3863a0ba64ab852d0a462e4a133c5231621040e4b085231749034e0698127020505866b98b768207034c34b81030ac60c6c18e824902c205148b841bd955a24b40858b008377014c2ca8bec82c31a5c18683470ac606942ad8531200205840de894115fa2ad45488b5d056e19940dd87c2837b06f40dfcb030a4624b20dec31315822e244a882b7231e199442d80fd037d05860d28161037a0c8c8c78ec124f61ada0dec161037a098659e82358a4624fa0dfc10b1ae6) (ReplayFast.packedGroup 6 0x19d41a5856f0b8e0d2c0fe821901a60eec21385d1099a0d342a74427876a369c21784271f7a2dcc3c5456f839e29722a7c65f1afe15bc7f381e725550d361a68d7f07721a5421781490ac50d2e2a7834b0b9a23d22a7c2190a9e469c4a945758d52441a2a7c5d11449127635481c71c9907f624e81fd0953073c10c449d843207f42e88c6917dd07f610c854f12ed034e254821910060edc2e390ab0aea127430280d303fa166a401c4a90432073c4a947498d5623ac29088ee8d5714bc338c523145916fe2df891f0a5624722dfc52d0a5e2b622cbc597131e14ac4c045978a5a14bc5f344a9843212a463485d1099b23cc2978a30895b2ca42978938895308644a984ab0959034e2cb82190952034c354831d02ce045c2cd84cd0dfa498c2ab8b4f06f9166e10c85970956254a2cbc2190b8e165c33881cf129d165e10c84ad18d224f40b3867514ba0f9433785c72256436c2df86530c9a414a2a7c4ad234e253a256c5d10b2d034e10c86750b8e034c25686090956253c49a8a5c895b034c10c86750b8e254c52e86070699034e10c80d302ce045c2e383e50e92487424a81a1243e35cc40b827110d204449638802894b456c95040d38cea059c17c821901a60f944a984a50c1212ac256854f0d560d1c2cd8d8f207d19c61f2856f2255153e2e3921d0ce20c6c08b85c7243e153c05c4671a43a16fc8f58314878b19c41e24879a38e112c21543c59252262a15cc2b9160d07f61e281fc90d319bc1f284c50b9e35ca426c84d132614ac4c2484d8a5a14bc5f44705915614b443345278a4e28bc29488ea8ce314b4295897c8b37059c4f6816713d5165e66689a0887328d429788f68433086443442df8cea10e210cc5d70b8e08640b3867508720b7c43245738c12057a16fc56f05bd133629f86fc886b14bc2918b26875f046400043ad909a4b1a192c665056e0424280885a85bf0efc855416782ce0eb432e81170b8e19cc0e784c5102e21a48fa84df0ade0ecc57f868923e60034093887905be16f20b3c3ad02ce0c942b8894a864b059c1d68325075a059c43485c70b3613344a5434b8b9a2902192c6050b9a0b7651985211499059e1d685c70ce215bc0b3821905ba165c2b9922885bb08640b383ad0ade045c2e382dd02560d2a16ece6700a610d210cc5d705b9059e1d681170b8e42dc902868f0e0a0c941d782c30ade19c432e81170b8e0f940b382192115254e7288a2b0a5e23b2382c3ad0b8e42dc30285d70e09252e4a5860d0b9a298a4a7c5cd14aa1494520494b8b9a299a49ec0a9016e12e2434c5d7144515ce00285bc878b005c1e2893d0b8e15cc32e81170b32194c326864710d1250e0958114899b197408b85c70d1215c440c84cd06960ef489785f6886b19c40fe84351ce524f608b85c70b42166c1e28d5e926b0efc6cd91f4926307ac13749298a5e2f9248dd1e513bd0cee8d2833a920b4b0401444e38086138a1ddc3bb085e010c27248db85da232e1a18ca6916f01cc13a48b58af6138426f83b1118915ee26384c9118a0f0427245798af6194c2bc88c509c1225e137873504e521e632f84e125823f240518afe90d31ea427143ad8ba20eb23f3cf6710f202e21d6c67514ba19d40d781170b8e0f945128271102e0eb409580292286086492447d5926214bc58e4439835e10e2265c4cb244110e645a87e7145210e43068a9b23da279221cca29116a1f9c21c86c30faa197c45b852f0a52225c236860110d247b456547d5916e14b43ea91ed159922de48d91f7120921a6482852f1529219643288b712d11c164348705176922d651486c308720c6434588b51196182430689710a5a14a45e08bd10d52057a465c60d177214bc4b848b58c06184c93e88b512de11b42948bce8f5b012c3d648b58c7e41fa3f3c1af14522b4459082b70cc2432c07e8d73229d10e636188b5119610e42e8854792da148c5e344398872254c2918b8a887343c43dd87530f5e1cdc7b287b11fba0cac8b986130c1a10e41aa848f1252062425886f111b605f43f38546925324a43f78a6e92532b4c93e89e491373f748ed8d72901f140440746c38d8625cc2918bca8d8706bc44d88b50d86232e4ba852317991b0e19682bf0cca1b0c46548d9844e1462228c10b21950b7616e845112cd232e33c90f10cca2c923f7c2a1244d11462968523177510ee2288b0d08a210ec5a6445188a20c8c3f78b24917b09cc0f087348d77159c33186ba91770a7488f48b98992138245bc52112c922d64988523163d226e4a1852316bd22660548f8e839702ac05a81ca912f2b3c9698a98853f0a7c13748958bd206bc6f848798392158a434c52d0a56259216ec51f05b921962978523176d21561e2904509c52126113888c8e7b0dec08a811901e21cf241cc381074520ae15b80fd2195203e08488388fa73804711854d1c3d1f0e81a86c724fd1e9623f83d484c30adc13047a1831206e22e4c5670b9216123c0cd6b0caa41fa2d9c5dd077219fc34a8d9e886b15d40ed859a866701ec8c442c59b4a06be0d785d3144d087e82e800c8243116c01c83ef07022aac97f83a4800b011409081db000a049c199420389320e5a08fc54d023d06c626484e282cf483416241218362076c0b384350b66076c0229169043e048410180af1abe47f239fc059091a420a21ac43522d2))) (q (q (ReplayFast.packedGroup 6 0x182488445258c16423a25ecda3098a35cc3358271082a173a0d8cda1068a0efc3029199237e012c0d88a05012202ac06b90bd0979145e3cd852f0b35134e26985158a5e4ab2269c9070a462a72257c4af09a314bc2908948895f2d942918944895b1e3c5c8852312a90f8e477851f11d906fe29181be877723c42918a48865334344fa90e68027004c194893b0a462ce2194c0130ab6004c359801301a60ca45a190f10f621e541dd86588653034c009832907c614b4306893e87c7183459943299ae609c407e83990ced0af68268091095e158a11bc3451b4235c408881131abd03a603e80791a35004e00989e5056e199406990cb095a23dc0858a42803b05dc5454013857a03a400e80130fba47bc11b81310a86199406986790f621c841f1860d0a5a244c19482550f310f8e33280d30cf21eec3a987b11fba18343088aa70d6a2baa11bc7dd002603a411b801d057a03a406981310a4a14b44868329124508de8f7860d0a2e300a009c2bd01d2034c26882370c1a18440098aea803b00743ee91ef07630ec430683e287631834523401d803a03a406983b10cca19e43dd87530f621d04268860f0c222a2c0b9854489a3199433c87b11fba1314270827101fa0e643788f6d15de148c492401d803a0ec606982378a5a08dc30689aa846f199433c87af09a20adc2e6401d8fba03a406982bd003a134c009860d15d5004e33280d30cf21eec3a987b11fba04c4378851502fa004c7528c06803b01cc26284e1258209c400e83b1059208da2a2c3571d4a1f9228bc5450a52264a13ac07d00f209d226cd0c11c11134e33286790f5e1cdc443891e81d31f7406980e923de199433c87b11fba17ba074c0d30cca19e43d88fdd01d2145c7b6859709a614b426c90b90b991f76131866501a619e43d88fdd1ae603f4378860d15b9114615b84508f1f14bc29089588c2318344c9460f8c1a2dd2194c6650cf21ebc39b82b70f1e1eec3a987b70d7e1ec4390825521de0a847af80cd0c22183c19486bc8fab430467382768f37247429089208a2b034c28a860d11a2183460347998cca19e43dd87530f6e1afc47e87dd21de0a8444d8f5e846f0c6c774823711891c161918a8b02de35622f7c8e713b249c4506457b868a28142bd91f48b2f18345cd4517958a256c9388b94846f0b1c11b8fb1062a04a21c2c605216a4b0a15ec517057a0e1445785090a022c8c597827110d2073c1cc8b4520522d021c2c2bd070a1c14469852d10ed0e1615e851701a614041c28b97131e06ac6ac832b18190e1628b8509057a199406983850cf21eec3a985ef12e2165c5ef45ef84e20e6433280d30cf21eec3a98869039e17bc81489a90b2e30921c2c2bd171a21a41388baf039e0e641c24705857a12b633280d3098a138441589e4870b40a45d542bd857a12b438282bd095a0e148f788a90a5e219a1c2c2bd095a034c45684c51ae6137c1c28892895b0af42ad85170a120af425691ef039e1f52256c5170a120af40698271073212b459092c5164912b6138839918d221a49008f6d095919de7b687990cc22aca1c2c0fd07321e6215ec2bd0cee0e14296860d10f519de0698517057a20a428b8501141a0af615e867723de186a33bc2bd0cca034c33c87b10f2a3f742628d7309be03f41cc86f11101186e30d852f0a46232230dc8710a4221b215ec6650a2e034c28482bd0cf21ec47ee8d7301fa1bc40e78676857b199406986790f623f743ca85170a1209c46b9839901fa3b543788ad115f621a430d8af881d3199433c87b11fba1e541388d73073203f476a86f11589004e33286790f623f7437884b100761ebc39b82b70f1e1e6c2b48d491eda07c4074852d0f560af429180129053140433286790f761d4c414891f03563a9457548298a02199433c87af0e6e1ec47ee8829110f35dc4c943858c1a235a074c03b0cf21ec43cd85691a923db40f887ab01d20e1460d8c1e91033b5444e471d8cca1ae635c86788cef183456b45178a2e27e428b88870a2e279406986650cee1ec47ee851723661c7452145178a2e238c29189f28d6b43bc0be86f08a2f145c06986650cee1ec435a887e8a2f034c44086650cee1ec47ee851713b9226e1aa80cd0c22183c194c3291861220630689e90e3b199406986770d73226c3d846b59fba226c28b886324e2220228bc829236623b228ac6650cee1ec43ca87df1daa1e6c3d787370e823f748e785170a290eee13883991daa0eea359d1ef11e917be4d688dd0b2e30a228bcf610f5e199415b84d08a2b00fc6a485690cca0adc37881f11ac61e3c1c280e90d6a1acc38e86b90a2a145c2f78a8b050e447247ac4351266148449b48b382fa43ba401c0bd10051dce05e8772881f0fb4207478b819a1e2a455c0e1116510ce02b84328b5f19ac2d744058062101207dc27b01f5223e03c8cfc900700e464c4163831a058a106c66504190d9e09b83668b13032c923409983120262207c40f0b111f263018ae68f1711fc44747119eae1f2231ccf5724051736306892a803b01f400e80ad015e31ca2cdc52315b5165e0d58ea48adf01441e744d18ad23db426886388a9f0f9c2e2442f9356148c60c44278a462aa21ddc9390a462cda1a6c9010a462a1a1a5c2a10e210ace150911884c7165c306884c843329ec29688fe83fb098c15940d38432) (ReplayFast.packedGroup 6 0x86435d8a7682bf1aa430086890632057c22889dc862b160419b92d306290cde3098926864f23fc8fb8914862b23fc47e88df09610c162e8851705bb00740f7820482ab1ec43dd8fdd0e821d4c194401d85ba055451c895302aa00740b383050ce219848f08980860b00740b38305062a0cda182c01d02ce05544a9830521e21eec3a987b10e823f740e784ad0a2e0ca44ff4305803a059c87887af0f621e5433081cf12aa247418283150c06251419383a10b090c16257891c84c7353c7ed911e82ab055428b801d02ce4b4c290852f12160c5421c860d133d08b633c8f6d0ad20eda0aac155003a059c1318521242610e41788f6c82ab145c00e816702aa08140f88305049217ac29785210a5608b426886bb133e26647e5822725b10c9e46c8fca845b21344a387e90fd619847e58327060e1af413d822d218a032c84b848f031244b2182c01d060a059c9698514860b055426389e90cc20c9c5e98304898f14bc48b4155839e1e3a00ec5d102aa27bc33281cf141623ac00986790f621d044ed92d32186270c18a801d13fd05562e8815512a614bc38e88e2895f4b4c4834451a5a6222a19bd0f10f620cdc26941bf8a3a06fa227c57d10d11016263922283cf079c2d941a7831a069a1e8c0490e790f16204840481f7031c07d43bd81aa223a1dbc7b10f5e0e861cc9148839f073c46e416b93f623ec0b58a46862b08ec3e4801720fe195418a8d6a839f149c0e789530cbe348c3068438869f197c69141cf839e0b741a783a102ce4b4c4e943a195ba0d3e16e81cf0a2e059c8f689c323da14521a5d0ff05a10b7607a84cc839f03d416e81cf0ba219d42e380d3035e0f141f2921d105107de2e889ca839f03d40e7834b0cc243c40fb87b107321e546b984cd01fa16342c288df0c6a14bc86589da839f0d3c52389d314c228e44fd89e90742073c39990b0869f0f141a791ed0b7d0d3e4e1852b138907de33084e501fa07da1a5c9d314c24b4c4f442dd81ea0b7219bc5390a2d0b7626682dd1ace1aac46f430591fa14bc53841cf93a629848e789e88397049c0e74103839614f4081855c8453091c438420b8c2626d207ac0f512a6073c09380f4839f35cc0e3c817128505ae332845081eb254c29381cf02d603d42ba889f092a12dc6b98113253a029405480e316b2071c1e8837306320d3a0b5c1cf02d507de33c87b11fba23b20b5c16b10ca142430d416b839e03d432e81f702d60c743038fad089e193c326800d10aa082c7fb806d1a4e1dd4067827682d7235c33a82fb1e9a03d432e816b08da164c138416b83ee235c33e87b10e82134c2578439045205aa0fbc8d70cfa1ec43a080f5111a19742ff846d044e05ae46988f51c8e12ba0aac52f11c103d62c08675002615c42d591630bfe0d2c12480f508a60efc1db82f90f3601cc3ea8d5302aa0d1c43b8ef91e16386c0ea803103ee1c1c36b879d1cc2205479c840d066d0556009834b01ea16ac2ff8571231a0efc61a88d70cba354c2fb8889044e05ac26582b50cfa1ec40aa8741060a2dda0b5c01322c619d433385aa82ab004c2b885ab0bfe0d2c6a980f5077e21ea07fc5e501fd03d61a58249002617fc8b185ab186a19742c0867510be0d1c44e807311e20be43cd8155082a107c21183bd0b3622043f282390a023aa409180f482ab0be442f8347049243d40aa8fc110ee0b2c2f384cb008e01340b58e8d1cc23ae470d8175026e44d2478c34b00e6004c2d585ff22c615c461a8675177a0ecc440823900520ee4478489d802616ac1a5885f0ae217fc2fb822711ae19f43d88741113923c632e86890ae235cc8be923690bf1f2402683308697217c1a5876907c50d2e46b88dd21e21eec47a84ad0696134a46eca390a5e23ea42fc8d710be480433c87bb0ea6237444548ed91ea1bc428b489d913a23d246ec39505d21fbc2ad485f8026458c2d5867510bd166e70d8f0b1e723be42cd833690ef21dc21d48d78b8e458c06948d391f6148c5294889847217da27dca59111213ec52248d1a36a11e23fbc07d00f2029405787f68e6326c484c8730812f025c8ae8562915f011c7cb929a810723e451b808313a10c5618a81688b3f1a542cf41fd809607f2456c8ad133a14844c148ad8a5e148c5f5489b9ece158a42fc3b90bcd0f8e1f1852310a314b451d48438b8e20640694835894e11d2413c23b113510de42f87f5106a209c421843710a122a611c8880913b12bc7ae84ac88e31bfc73b41c5838a11c2445c88b0a5a148c54f488b9212147c485480b9116202c563489b9f6204a40cdc30f03363ec236ec6dd00fa17e2449c0b72379221e443860d1811222e5bf8ba906462cfa443d1951819220651e826e90f7040429687e490ef231c27e87e58fca2c3c193832b160121b635286828fdb1fb47904869888a323a347d2010cf119663478689001a4b1c32c47dd8fba0faa433c18521b1132e34485771e36132c014482ba0ae17d2414c6890aee1d2a27fc88b154a13fc44847dd816a406a3cdd1eb11191e663cc8e088b4f169c2d28f0e8f333c3c1fc8f128bf317dc2fc807f0db91ad687d8de906f119de7738e57049e3bfa32cc47916c1184605480b30399183e063827d05461c9c356901724c917be8c181cc8b9b1f8c3b083ef0ec9166e2cd8e1f07ee38722cdc3fd1e81165e06e806e8a8b)) (q (ReplayFast.packedGroup 6 0x382402a8ee7132a111c1288e8102e20a8c75781a901da41548bb848f1e2d0b9e0718f0105020374704805501ae395c016807101c23b3405d8d331a6a10e4787848d1e2a0ff41e986c70d921b3c81585890f221b543958f0b0312061478b8eaf05ce3b9c223825103520a8a173c0f301ba038405283d519aa19cc173833707190f5607980a509e213a41ea837f0f5110e627780dd1c1203847668f150272038c780828100aa035c72b807101763c5c2a5848f031230c40b88427a34a3aba1faccc1197e1a7a1b0c1ef11ad0086202831b20ea00848ff4297935e148c60e4267818a30c210fc87301de22820ecc8c701de2332000c00108e1058e00c92b080eb01d463d40cf8c3e10f204ec51b02c5015e1338a74804f03bc8f3400d80360fd4051821f00360fd40128027001a14dc067809c801b006c1fa84270e360a2c02b821f0d121a2c0138747087200343ba8347052e0d8424487250e321c4c85781d90bda3fb443382490c3110e600d8025004e10c404ed23f013a1d841f88820884f087c00d83f50d120094013912921f637a410e87250e8e113437a800d016602dc82784311f7a48fc7f28b61013a17343b0870b08a6016424684c3031642fc387421f80360fd4348868d0d160dfc0128027084e10e4894822121f637a410e85b50e4a33d42d18747043e1bd4059876500ea18ac827843b1fca1f8c39f86b50e163de46d944398c9a1914344854f17b1109e32686450d121bcc21385bd17b1109e87d86290e8d0fd634590c100d602ac06e8ff50cb10fbe0b391ec85ab0b5450943dd863608ec63941fb83f607e401443cd818a01921dec0c9018a3b621ddc27d21a50ede22d83ef0dae1d6c840838115560e942d1877087431a5423c43558846495a1a7c07900fe11d21a6c34700190cde27484f103c10cb627684e703c10ca622d8f8315550c9e23e84550f690c8e4f589ec862b02dc8ac41d183a202cc88743059b4203d2179c2f30c2611ea16bc0692222138a16ac2a113950afe26f83b311890ae63298bbd09910ade86084728567012c8284237846e03d2085c9ab15f6042c603428394ba178477b4267954a042c488423593ca07d44e7400180021bfc1288e8283d307a443e422d8d2a1a741be41c5838a11da10cc8630a46220a0f4c1f510fd06f697f88388043195c9604015802a00841e6925282e701f429a415fa242207a0aac5e91be1041e0139196820307fc0e740ef8ba2057c009830501de040408392d302aa12c40f7816b07410556182815f002603bc08081070cca057c33c92d30f761d4c0098305096209840f7816b02aa148c0be8ea5151905ae18d823b223e0cc42278079011e0b2431c88930779055696986650cf21ebc39b83291205041e33286790f761d4c08383f50cca19e43dd87530c02055411d85231586489c14e8519259e447a0aac6650cf21eec3a985231586489c1508a72820f246449592270c260a84493927d11f904060778669020208b40af80ef0cd24b4c0808267002643c43d887bb1fba1d4c0838155040a05f40f788bb06b1055616782d1056a07bc13141078a4629f2080c15f25a6004c182892f11fe24fc3f0823b21e2081422787bb03de1d4c15c40ef82be05ac08380ef0cca098433c87b10f761d043a9810102aa1c140de817d1d49055633286790f5e1cdc1ee81550a462e9a0aac2b70cca0cb416b410182be199433c87bb0ea61ebc39b87b10e8212c40f7830500261804080815500e6472a0aacd7712a104064b1894104322572077c10702d6057c00981010f6243c48e4893f168e14b459988291ae64b640f480ef059504060b981010d8a0554116c523167905560aa90f082031d040af8101125a24fc49b90c50a2643920b9c15f163624bc87887b10f76148c7ee87410ea608b2083c16b0492057c00985eb22f219e43d887af0f761d0439b87530cd208d40838f5d15160c8c16a82bf0e9a0d5c1aa805703b20a0c065861902e6185c495416b82be004c182816b0cf21ec43d787bb1fba1d0439b875305664b4c45f831504c20c9c1ab817d065335dc489432795262a0c54782198aee086218aca8111fe29e41948a768567057c0b586790f761d4c3d88741056608d4193831515160c8c56f432782be04045e988fc862b29b43f78ac085672abc5598aad056629aa15cc33104c6023c164422d845a2c4211ac2b9159108b659e8b03065224da0b5c6610cca0c548bc415f8ba2057c116816b0cca08d20b5c22d02d6057c193834d0ad23db41cc86790f623f7425f87ab056e08d659f8529127d08b6182816b0cbe0c9c0af86a9066e1c241fa81bd045a199411a82f0864f057c0b5832713ca2d248f886b8864f057c19b816b069e296a0b5c32702be05aa19bc33706990e862138912869b057c1fa433782be0c5490b84b0864f057c3514315a5a62a020bbc31d0d523dac26f415f8c1a057c18a8a5702be0c540bb831d060a1aa42968f8d0ae6290a18ac15f11ed05de306817702be273a0bbc15f23da18344f2415f82be0eec29491e282bf057c1a783e282bf0c140bb857702be0c54291832704322aec969834c864f2ac49698a7c862b0c141938219120247dc48b4219a1e21ec43a08e47044e37ba0bbd0f10f620c143a08fdd02be0c54291821906321bc4969817721ae0d3218cc61315e1086655892d314fe) (q (ReplayFast.packedGroup 6 0x1b443be80bd02ee150c24184a286e33c5402188151e260e5c70480c9081a0dc41c6439780a2026420b806a871b2054789809906d23c540bb85430192103406d437b80860fb420b8e090192036c1b8c77b0d5a01921b5c4071e290cde7f58e0881b7114c23280db0945047e05e80431066047c3668f170e061e82196cf131c12103478a40399d5e00e40bb85430086101c19487bd100620cc2298f131e221b3424887030f2e3b342ab86e10ce60e5c7c084f4865320cc05e8c9485af1234839428581d6391212dc27901710806704804300c5074622b8e56823f0334021802d10661b2436a80871efe114c08f41bd8132114c22d83691cad060e2f481af1e3105de4c481831e2a05dc7898099037a1004205840d1e1a3c6470484dd027e0b5a0decf1502ee3c4c0c181bd1e1e13bc78b85490086230c09f8e091e2a05dc789840d037a3c3c0c184cf008613bc78b85491186142c09e877f1d9a1b341e641bd9e2a05dc789809904023c540bb8f1307ee060c26780431186142c09f877f0fe638220c1c177030607447878c6907da3c5478984cf008602641b48e57037a3c342118e090fe61dfc28582018aa615247668f17032e04f40e641bd878600e422d81bc83a31054138418387da3c540bb8f13099e010c04c8f19022e060c63483691cae07441ef88c504021dfc36688331c12105c1384201808634cc69a850b0a1a152400e832d1e2d074609f842c830705dc13883b90306481c3d38a5d1e31060e0c1827083174bc422a838321421b220bbc27102ee02640c584910971062e0c584211c120fb40bb80990f7e3c3c78a84cf1e22074478b8495097107461c380430882038c766837b1cad0646971850c831712cc0bbc09902ee3c3c2498fd882ef09c478a804308d6117472b8f1102ee04fc30e41779c12038e1fe8387090a429441940438086382478a81371d0204c4435404380863c4c0718ecd02ee155c78b8f1502621874786838d084a106c78c8f0f25221d8c3ac8b73182a3a049368ee681e3046408a80f109bd05de0718f991d9901c66788545219d010e021813102da01c20b4c0491f7501c602180e31d9a01c4740904d00920dec7048169026202640c98c851f2a05dc0e641698086038c76680991a6634d40c581691d01062e098837b209a11bc5c7418381320b920a7c45725f501c60b48e08808b114c1e3404380863c3404c813105ca382478a8137254e3a02021c1310132010c1f6840300de3822021ce570086080c0718ecd0906382402a845b018601c40988d331a6a320478580450492334c36c86d50efa1ed42a181d106e20dac3918183225a0a1412d869e808b04c40718ecd19023c2c2418e0900aa116c0618071013201143bb82ad04f21e440a7818b040101163da85430bdd010e72b8329008a010c7738e81066e3c642c1845b0072120c0c8875b0752135c78a438d82620c2a0c8c45b0186038c76681310dae1dec62184a302ea150c0c88eae819f033c3ab433782620264037841d1e2a445c787432982620264033413588b614ea071c0e31d0204d478a430b813201ba071c0e31c1208fe04c856082d304dc78a40dda242334a068c17b02d102661ea80a50156026405480d11d9a3f1419b40db88fa3c42068c0d11c1200b478a80990616037478983d30d921b5411f8f0d071a036a11fc0d11c123c54016830b07a61b2436a80dd1e26029c22d8c4321d605a2068c0d11e1e13bc04c40d181a2395c78a809901ba3c4c11f8f0d06520e362298457023d0ca606e8f1308fe03647668f1506161e2c3bd877921021b5461d80d11cae036406d8ecc847f036476680d11cae0374789845b25f21e2a08fd2a51e21036e05d80a721d605a404340cfa0560f0a04cc0dd1e263c5c067809881ab18b478c40cf8a923c5204ccf1701aa3c3c1c68e5700b203747898481061602ec11f8f0101be3b3404c8f11070e115c251811f0ef61de421c876f019d026611f8f0101b6037c02c809901ba3c4c240830b017602ac30a83291e1a10e43bd84a308a6415a21cc30b065f420485d40999c1200b4766807101ba3c4c18580990d8e10f206ac3d51e2e0cbc06a8e0901b610e206ac23f1e02037c06a8f1101ba3c4c240830b017610ec57b86d088773b34016830b0879035606e8f1309020c2c21d877b0d5a0a0478080d501be036c72b8ecd1c1200b421ec3d31e2910ee18580dd1e2602ec25184571cae035421cc2811e010cbe19783d59cae0e3606a8337847e3c02197c0dd1e2602ac05480a5065e3b349838202865f3c5c0c4807101ba3c4c240830b01760cbc3c8877709460b9e229845705cd0cbe0d280dd0aba2032185c0dd1e263c542068e0901b6080a0b4c1691d010b9e7c08f10847f03743158f12840718ac78042019e2e06de3748eae835313bc787416982e204a475740ed82d23aba071c1391e29037678a82e71e1a038c780828101ba382402a80d71cae00b403880e11d9a02ec20383d30d8e03b478b848f03121e42076c0bb01c6037406b8e5701c23b341738f0d1c1200b420383d301da1b3438186c90daa1ab409c80551e0202ac0548d331a6a1ba47578171030a200c3b98087010a06dc1b390551e223bfc229824906a63a042468203047e3534785804f1e1e0c2c2f985f104020e441978fa50b3103b6367872b0d921b543568f010502) (ReplayFast.packedGroup 6 0xb5c786415b886206e40c18f171c123c540db80bd00723a040ba8367037a056c78641b9847e0a3c20d81b8851f00e4740800f02ea0744757428581323f8211fcf0f047e01a678a80391d02010c04c814300d2011c78684e5100108fe7878f1500723a0402183ed04563dcc2128f0d1e32135c0a1823f1e2e4a443b18767202a1dfc874850d1d5e059c920423f828622ac4a684e511aa059c06980ef1032233a115c0391d0205fc00741d18dd23e746bd8f988373050c18541658862060c01c8e81006a3c540218099017e06240bd854b18ba003c0dc84531ee61c04786908125223c3c20d81648307382405e805c82cb125c25b413588c23e0202ecf151e2200e47408e09005e010c02e8f13081a017c366877f0a9200e4740804309aa142a02ecf151c120264248805d0972124401c8e81005e010c04c8d331a6a114c230845d08be395c786840700be0ca4363817b02ea1d147668eaf066637b413c835106ba33b47858301031e1a8419a405d8a863c5401c8e811c1200bc021805d0d9a1dfc7b98de11e19047e01c8e81005e010c24884931e223e6c7874087a60a017a035c2491dce094478080810cee0a3c04c82ac801f010c09a800f00a601ac70480871e0244d4124823e810f01ac196806b02ca09247048135001e014c01c8e81010e001c0728f13018600d402183291066114c22b86ad1e220e2c91f844903ba3c5c77f8481023e3b341548f0b031e01d2035c135001e3c4c04c890f02ed003e04080991dce003c124867704a23edc780400f9e26030c01c8e81006a021436b908103a23c6409a8183008e021c007809900d60fb420b8f0f08fe169c1eb41d1830604d404c8cdc8307060c0b2ce0900860cb416d4087826a00e47408035008607441c5815b010e3824194883305b6114c3648249202a0434267822b0306014c0b283c90b2a10b2115c0391d0200d4021813503a2056c0438e0910661b2480a810d099e0b6c124832908a6471c0c1805302ca16441158f01047f09348978efe845717fc04c925483070924040809903063edc33b4087826a02647f08f13026a3c540e8815b00723a0401a8043010e114c115810d0dde1e349528f170a92142a115cf1303a204d41c5808708a6011c26783c9084605de3138f18810f3c4c787847f026a07440ad80c300723a0401a8043010e1b5c84086eb021a133c1ed81770846169c78c41d19e2a04d478980391d0200d402180991e22115c0e88e0904560fb43e7422b826a010c01c8e81006a3c4c78a8f1108ae074470480991a3e3f8478741d1881a0ca209acf131e1a04d42008f14826b3c4c786804300723a0478a8c430dae1bac06184d7183e003c09a41bd80723a0401a804310ea0ca20c1ce091dce010c9178f00823f00e4740817b0a9a047a0bbcd831cae0e2c78780391d02026402380690792114c78a81431d9a43ac886878a82b70fb41c5809902b605dc1b28f1282ef127c1f6803921ee0cb20adc3ed013211743e7832c829f00e4740816f01ce010c78a8c1f029d056604c905f092200e474086f70dbe05647808b6705260c0a0acc1850086032c0dc8f151ee63c3401c8e8101ce010c60f854b0dce3c5c81584ef05ae3c3a0a7cf731e190526978902d064d00e60a48f0d01d600e478981bd04e2451c7048397029d00e60a4803904e203ac0a48f0d1e2a451c704840702b100e601c8f0f092605247868f1502ee150c02186cd0efe060c0ad8271228e3824203850f03a23c640b380d301de206451041d182923c3478a817700723c3c13891471c12101c27783eb01d616b48108119027a049c2af859f05bd056e01c8f0f02920e4c26f815a83071b243ac80391e1e0524786817701320fb420d84ab083238241b48f190d0e00cc72b818306fe0e441f08f1108b22fc41d2418380723c3c20c8f19022e05dc34384ab01d605247868d331a6a060c32b864b0caa1ea4773859d003a160c52f418380723c3c04c817709560da472b84191e32045c36687030a86010c0c18ecd0f2e109a0c1c493032608ac370813d0aae15642c584f306820bb20acc0431066053e7228e5681a300cc1e9403980720524138403980720a1472b4039829e3c4c78a81491e1a0fc40bb8043228e382441986c720564a4478b855703421ba476680d10071053e78a81491e1a0fc40bb854308fe06f406192f9094505260a48f1303063c3c78a8feb1c120ff40a48f131fd6382440a8e5700a2010c41986cd0efe053c2679186829f3c540bb85430086142a0a4c1831e1e3c54021809907ee05243bd86ad02b23c440a78e5710661584704414f88ca0da20a4c1831e1e053c0a48f1507ee11fc24f805102ee150c021823f1c1203241c684a31cae114c419925d079e1b34216877f0b2a007428741499e2a0fdc23f8099071646dc78881590ef60b9c70487cf02920eac7668d2703a21e2a173c1770a8603241c681d10945056678a83f702b1053e7878f1507ee11fc0bb854301320b9c1c584051e22349c72b80c3029d0b9e26e84cf1e1e3c541fb847f093e05dc2a180430a161e143c4902b0ef64a3478882e706e33ac42ae42e78932112482d84531cae030c251418380a202640c18e09082e04fc034418381d605dc1738f13082645c45df84dd06e247d40c143718826124c04c84b685cf0dc472b82e7072f010c78a840d1066))))) (q (q (q (ReplayFast.packedGroup 6 0x1c00d8f130a9a033400b8f11090e00e474083ed004a3c3401e838308aa128c3bd875b250e3c52012c0251e1e006c0078e57000e3c4c2a6809906f6349a012c3ed0036003c72b80071e26153406680171e2202641c380251e1a1e94840877b004d009600b8f11070e001c00d8f130a9a0334243845509461dec84087a480373c5400d8f0d002e3c4401c8e81000e109c073816f0a3613ac86f881a8037006c7f58e09004a3abc03d81991e2a031402a80171e22001c243818900ee010c04c854b023e096c13340259c1200e474080171e22001c28d8132803700e4740817b102a395a003cf17002e3c4400384850351001e00d8f0b030e3c5400b8f1100ee00e4740828d000e3c340128e57006a02fc0078041066e015402e40419e2a3c5c020804b1c1101060128e57001e00e474080bf00363c2c14681871e2a3c5c00b8f1100ee13bc787805907f644b478c86d5106201ac64d4025800e3c3478b8041004a016a02ecffd07a501060038f0d00363c2c1468f151e2e13bc78780590082016e40a8f128083005c7888077013203342a992bd0efa009e06d8d26800f006c785828d030e3c5400b8f1100ee00e474080430732135c0138e090082001c02c8f0f00ba395c02d808508aa3c4c272841b107d021600b8f11070600e4740803d00860e8c3ae86ed021a01d60b7842680bb11646244041802e3c4403b8f1500363c2c0c3828d004e382401c8e810082016c72b80bf08b2340c896405b87da4302020c0171e2201dc78a801b1e16061c14680271c1200e474084d70732016c06680bf01963c4c72b8f0100823fa41348f1900ba1d5c81583f31e1e106c41b8ee70b4213943f8405d802e3c441c180391d02135c01e83a70746160c22981fd1dcd016e00b8f1100ee061c14680271c120e0c01c8e8109ae00f4844875b0746114c22c8cf11cad009e02a8407018a3ff4068401b9e2a3c5c0d280171e2200e474080990346006c24a8f691dfe009c786803d09ae0e0c02d8e0902a2015420380c501a21b2435687590746116472b807900ea06147578ced01e6232c649405b80723a040138f0d007a3c5c0d18099003612547b48eff034a005c788828700b631b403d80791d5e299472b87cd08b21f1202dc0171e223bfc2f68f0d01323c0402e842510623b9c6e2871f0c46423402d405d9e0218a478c402780360cdc78b8f15004e012e1fe81a8804f031401c8e81005e3c5c0d18099003612547b48eff1e2a0f4c36486d5102a395c0bd80850ee60924780829319a1006e78a80171e2200e4740804301323c4c00780cd0aa6395c00d8e09005e052420683d31e1a1b1c368862b009a1c5c3be8f0101b602547fc81fd04923bfc77381d70b51006e0078e571e2a3c4c78b80171e2200e474080271e1e006c786845502ca012a00dcf130c4e3c64211801a80971154944401b801e006a013c09900f2068c24d80b90526080a012cf1507ee06a200dd0c11cad003e01c8e8102f6003a00bc14f1cae0094020801b1e2e005c7578f1500723a040218099012611842328f131e1a10042a484d70a1600e474080e700861e1c80a8c1f02de012a012c01b1e2e053c72b8f150862382402e815b018e3c4c7808461026a07f478783fd00723a040218815003a3c3426b81912521006e01c8e81029e395c78a8043004a114c23084651e263c3400d8e0925e21b243ac92890351006e012814f1cae119478684611e26114c78a80391d02006c0138f0e8097090c766401b804a053c72b804b011e00e47408f1508ca3c3426b803d08c23c4c20084e508ce114c00d80171d5e039c02180cf1dce035460f89670dde10743af8f190b060ea206acf1301aa350410140d580723a047738f151e1a135c2728f190b42160c5b7815d17e9033e012814f1cae11847898099203a2da406a8f00809700e40a78e57004a11942728f0d01323a0400b8eaf01ce114c2308f13012200e47408f1509ae00f420080430082012c7048ee725e21b243ac901507524894087402589324a0c0a78e570132024a00dc3010932005c757814f1cae3c5401c8e810086026482d8f0d007a135c0128ecd044a006c7de824116c23c3c7898453004f033c944402581ce05bc87186de803717ac01c8e811e2a053c72b849920b63c3426b803d0602005c75780e7008609e411e8eff003604343738717030608bc0e981d704923b9c4468fd08037053c72b8099004a024c00d8448804b00e474080171d5e05bc766814f1cae08f477f8f150932416c78684d700fe139422280250caa0b241b1808f00963c04773824b1389009611e83171ad63ec4149833d06860acc34b888d1e023b9c16a903b004d005e0a78e5700fe02640ac8f170932067405c91772002008c00b802501f2024c0488fa11a9e119c119831b05263afc44b41838bd609e4180823d04623bfa0b2c75b0ef61e2a0acc14f1cae10c40ac8f1302b6010478a8549090201fc01c8e8100860264678845308ca3c3401e84d708020594251877b21021d6c3c4929107460ea42888f0f06fe03bc24b8ced09e60b0c46d416582b23c4c218815b019a0744766415b9c12032402e4159829e4a1472b414f82b63b340b28f17036e056c76681651e2e00e4740817b001e06840ac86eb029d0566380815882b706e470480431e2a056c78783fd10661b1c815822b1ee6) (ReplayFast.packedGroup 6 0x4548ee858f246d03ce352864f0c8a13849608b590d0503c60f780fd060903b635b80f4812b1a9404a40d1880e0342071c6a90fcd036e02482bc81ab494c46840d38c062222067c3ed09fd03364748523143902fe01887c307750276424825281330a8450b40958d4e202a049c0bd1ee21762048c89114ea0424552408f9ae203d2043c453003902161dc884280f70ae48fa4077867603ba03ac3b91afe013c0784071a3d63fcc137406ba1e21ec47ee82d10a2d01a679d8f3707fa386a02fc9d5137607d44fb405d8e52298202dd2b31a2501360f4888480971a7c321830e80871014482404191420eba01ec16101e900d68df80912386071200dc0c71b8a00c45bd4011855607fc0128035002200e401e92d300823bac17f82ab03fe00e401e8025006a004496980410506006c0218fae80374b4c020801b0ada3dbc021c66113d1006e0988eeb05f20b4c77b80430c62161c3ca87a3003618ba021c1311dd60be41698ef71f3e006e00d81471c09010615089d8807b009401a8011007208144dc40398022246c29188de8037168c24180c919f24bc477886c70b6a40d41088ee48023009401a81ff05560b5400d80390bc217a42d18011007a010402181451d91010e012803500220b543ed83590ea21ecc878842e80830b540ff82ab1dd61f6c1ac874f0ea23f743d990f10cf218cc02180fd0081010e74481ff003a369c085403d83fe0bfc77587db110a0d643a787511fba1ecc87886790c6600f4706813700830b3c57d403d87da108c5e4841d0079004601c85e900360b5401282ab00220bfc4428501027228fc706842304e1004601c85e907da17842d1801b05aa00d401281ff05560104021804b05f20134702805b07a61b1c364902b206a1d64171814105c23b9473c8eed0512085400883a71dde107c20a8ef30f3e3bc202dc02f028239e2026c04d139607cc4f0404d87da012c2d1804d05c60b8402d80c507a6067c36486d11cfe1d643be805d1e0e107c20c8f030b6e3c1202ec3ed03fe017a02dc3ed03fe37e47038e0f03aa0a2410a870d0e2a1d643be805b00ba385402fc553003a114c6d3810b0c2e128a02ec3ed083e106470885b71c25016e6fc80cd1c2a107c2728e1109ae28fa026c3ed0282012e2d181ff1dd6383401880c507a6067c3638007205616d485d8f248087069416982f902a203f413089e0808300e42f483ed0bc2168c16a81ff0556108c212841d028e00f67758f231e4e3c9401f812115560e0472e8763186e494201cc2d5006a0aac79582ff05f200f479581ff1dee00e40a38e18807304c479580c5007100f6155803505aa3cac17f81451da500e616982e305c23c246618f3280370b54155801b05fe3ca200dc2d5004a00d401c87db0556006c2f48f3480370fb4098867d0f761d4c1ac90fd030e1ec439091610aa2120c146803d04aa2044066801a807b033441188250037006c372403985aa07fc1558ef4806b00940b382f90556174416a85d103fe3bac46f80278a46292a012c8f90a46294200dcc310efa14bc25140178cae214c89e400f81520b62003c0070036003c78684131e2610540bb400f800e0fb401c8e81004a3824017800f0d920802007c0391d023c5426b8043004a382400b8f110706006c003802f07da062c78984191e320f1477380990eb20e8c2298459239a395a003c0251c12003c786836b001e3c3400d80071d9a005c78880391d02026478a84e509ae13cc013845308b2395c01a8455096a3c4a01ac45310da2f0c3d6801c804f010c01c800f09ca3a047868f1509ae23040128123024a005c78880351e2e0e0c704802f07461d5c3aa83ff01d9003e0138f13002e3c4424480251c123c5420680351e2e1524007403589de006a013c0990036009c72b8493002e3c4424480391d0213bc78b84bb0a86109c07381750139009e2358fb2804b006c1428f15004a3c4c00d80171e2200e474080431e1a00f41c1840108aa135c1d187570eba1d543bf88b10bd6009c20e8f1901a61432013c0391d023c3400b8f11004a3c4c22a8f1509ae100401382b71769009e01c84e4804b3fac78a801b0836001c76680391d02010c78684d7028641a42728e5710de46940ba8eae80373c3c0038ecd002e3c4401c8e810086006c78980251f3238243cc802f0192021a012c01b1e26001c76681931e1e005c78880991a6634d42a18025028601c472b80c308ae4bf41f68068804b006c78980171e223c3c2428e090f32003a00dcf0f000e3b3400b8f1100723a04021801b0a86155c78a8f17004a009c0a18e0901c60ff472b928d102a1d9c786877f1bbd009e00b8f1100723a0402192411ae63abc28d8228804b001c766801b0aae049c01c8e81235235cc33985c505e5006e0038ecd002e3c44787838700723a0402180991f3238240178f1501c60ff472b928d087e20543b387591e1a1dfc94484d708a614348e6801c801f001c76680171e2200e47408043005e03240a4805f1e1a1b443be84a308a6115c3e08e56800f006c0078e57004a001c02a84d8800f001c00d8f130a9a033400b8f11090e062403b80391d02010c01380751861009e1408f0104f2006c0078e57004e3c3402680991a6634d414682871e163bfc7fc825908de0d6c1574027804a006c0078e57000e3c4c2a680171e22010c0a484d8804b)) (q (ReplayFast.packedGroup 6 0x363432e863f0d3618f434986990026231c02591eb2465017689f865b05f219740ff8d130fb6017c6ee805d06563632045c63b0c86196c045829305224912045d10f0012197432d8011196a0ac41229151049202ec04580c325ce06bc1718da48187168c32d865f07da0f9409382ff190633bc6cc8d9308fe1ffc1ed8d910ec604ac36a8b51193626fa045c65b0cba0b4c2d1865f008a0fb409382ff10b2001c0cf8e59026a3672022c65b0cba0044124865f019a17a40d78da51bd6325c63582ff080604c46e3804501fd002632e865b0bc20022012c119025d002632d802502c2058c96f814f0f6e1afc3d887410c7e1a642fb81210012325c0b78543202635442f5829d0c5e120c0ba89e30186120c14585390a5a14ac04586d70da61b6480b876d0efa1894251866120e246020bad0131aa2089c32f8c0b15ca47dc551825904ae08ec64b8d2916e2030c0ea8309188a391c659416f8cbe2622090c1630cbe1974090416989fa37c20b1c1630c261974530416583aa32f466741638b96159c331863f0cbe058434c85f7053a058c8e487b10f2a05943098f9f0b922bac5f4849f073214e423c8259154d05967b781ef010d058e29585cb02c61ec40a741638b961a6431f86630bee0a743ca816304b2184c7cf85c9093e0e6423c8a3882c71e5432e861300ba36b20b0c65f110e05840b1852d1359058e32f88870a5a14920b0c60b0a5a082a08bc63f0cbe1a6403e807f022e17ec6b68de30bda211c28f884e82bb087c097404d8cbe0bec68992b300be01340778a3f064a278203dca05068a01ea078c4b101e2098203cc07901dd056e06082510545005600a84ab069d05660e481c1094e20d41128d7a82a3449c388414f82521a3a0a4c60d17f104a60e58128826b070c0938f93152d04a60b390f1072903de1f191ef0e9101a603480f6824701a4219410f80d220f2081c0690d5d026604c89d281eb0ae415f84e081c7268c07982f681a714b45fd40b9982e176c60840b3a41e271a055c0ab049e09446aa40ab9a16093468740a9936618344db408d8c2206b203cc1cb131101be08c865f255501a63ec85231011019e33a8010804332dc3158ca4801f01cc1388d73102e003c30391ef076600842b880670222040c4154067986a181c0fd88a90051008600781cb23de004c456400f80d218246b9827100de131400783cb08ba00842218fbd06e10086007807f00d2101440b8d730396197c34480210cde15dc41480a9024500861388069001e1174037807f080a205c6b981cb00e613146c485df00160dc429f81290df21e04010806701a622d2033c2fd03b23cf2007c0690c1235cc03781cb00ce01e400785f519f60086323872d01e9003e0e5806f00d235cc03380b30a7e04a40398817080a01e437c80210d8614f404680b904e211ac07185730c12004c4638649001e15e417e92611e76386c2068f38801f19bc6b9806f0cbe48dc0558fb5001d02ce034827108d635cc0b4855c80cf072c07180690c12205c6b9827100de01cc262865f08ea1554033916b0166004a071c68b0699019e03488171ae609c403781cb00e613142fe916b0d1a02cc033807d015a02bc0da406780d21824262865f0086192433781e100cd02ce30480b30dba1ce42fd8239008502ce0f28655104d01a60e582f91ae601bc0e5827123ba03648ef838f115a004c07781e50a8e0d1c4668f3700d23cec1fb80b31e7103661c491dc816704fc40240ab839601cc262865f0cde1d2c16581df126102a62bf80d2814f22f413740a580e615cc037882f0b5d024689b827680df024403781cb01de31a4456409184e20ee463484cc80df09c403781cb098a03cc3358d730b9e105417b868480df09c463485271ae605048b88c6903960ee445680ef0999019e0f588b6808f178c3d34041898a128200fc12720d9005e892837c8003005c059806f0292421c09a800501e647ac0b686db003e011c8d3806705ca0d5405280a9014e02ac071821f021e010400081f680cf04d4328816d210e0dcc1168de908f200641ce404782da495c2cb921107420df200fc4e5076a495a00bc149003e005c10e80af008d005e0a4908723d602cc09a8019042e019c05380d906e6005c270401fa10e00148f5816d04da03cc09a81cf016605240488019003e085c033806d014e02ac06c822d01c60c34020409181e600148438135029247ac0b6826d039e02440378de906ea1aa427d4041843e01047448e951cf6094427c412f995232ac34f40919d2a2d6c048406f80de02ce110822300323192037c06f0032008c03380a7025d01be18e90cf0ffa1a740a49087026a00140798047043a37a405480b306e601bc17281cd061a083c10f81cf256639ea023c4e5008e22e20a4c135210e2dcc1b981631bd104d607982fa823f0edc669411583b61cd2079d02f05ea03cc08a8d7307c5045608c84c509be0f045ac40f5823e0452079c6a70cd619fc81782f5026a177429389530cd6196c1388d7301e603d209ac527205e0bd47eb8135097a254a09ac6a70b5e254a099cc690a4d048e91b82c9059504864d3852d1809047e14d87dc822b043408c400d801a452a01ac57b080a06c41df8605022600d2087c2fb043e3a5a058c0b1228606ca086c4c50b9d042e50889c881f33f1c3d98be306c219e207ac0510536) (ReplayFast.packedGroup 6 0x16602e803718d6107c62980150116315c0048c4707da168c02c8c410c42379a02ccc57083e314c1c08059189e0fb42d1863b0c8212341eb908109ea00246238495015a01a482a8c39185e065c69688a304361b82056c1871ef230e202ec03707da022c00a85a30012197434d86930cb600c40568d791b52031c13f80610d8e1b3c81a872b1bce34fc07d805d1ac2374c03e8295035a0de467b8b35007102b600a808b006e02b420f90da815b00c400a808b006e02841f685a3001202b46ba80c700c21b1c81590ba815b0e04056809f80620fb42d1809f00c70fb4004806107a6018c0128ceb026204dc1e88ca4815b0e0401883ed0b46031c04f806081430fb42d180091be2318c6c28dcf083e00c40638dc100be018204fc6c720560f62046c1d5014100de04580330cba196c066808d02aa033401980090cba197c0488c47189e315c13f805907e2314c1e3845d08d6114c62d8c2f090a00dc0608251150a061c0c78c3910c2319a048c0cd0012197434d865b0cbe1a6420383fd1b7635e41e3846b08a609dc644825101fe04c4067408d987a34641fe8d2481170054045865d0cb62692045cc6b1be20f94022c69b0d261a64066804501220144038c1c307e9005600a803317e637cc6db818f18d634a401880091b1609fc0638df10116375c7be804500e101fe03f8d6c81170ff4245810e80ff17ac00d4071801231ac6c58d291b6e37cc063803104fe01760c7848f021d00fe0af836e804b002406380bd18fd005601980090cba18fc321869b0cb6197c34c8495004a01f403f80ad02e63ba42fd8541002a007421b4025892a00cc004805d00262fcc6e38c6b1b1634a4063802501c221840d6855709720fb422980610d921b543ac836f192e20746f183830746002434d86930d3237c426b83f507a222640a58374804b00245f98d8b18d600cc0638db700ba371c009865d0d361a4c32d8d0706f20094367872b0d960924008402580c2034401240138026314c01f8c3c80bb197432d8f7d00ba107c2ef405d806600246358d8b1a5236dc6eb80c70062017443081ad0aae0fb449e806108a611ac3648c970daa0dba02ecc6b006200246c5827f0cba1a6c349865f0d32341c0c3805d090a378c582838b08ba325c2b7809f07e9017663580091b16031c02e810e8067022c019405d87fa37c202dc63f0d3217d2019c0330cba196c52e803301760f942e3842a806702ec02d869b0d26197c34c8033083201741fa814101d63dea02ec0bb00661064453403381760314215865d1f26197c810865b0cba016c2f085a303fe09247c980bb07da002434d86930d3202346578ca50066017417c82fb0dc60d4409883790c1e01c4650405d8012329416982e300ba3282046c65b0cba016c2f08f93108a02ec004869b0d26190406a82ff219a0de48e985570119035632d865d00b617842d180bb07da04c4017865d03fe00240a280df05a60b8c06a8d3b00ba35d206fc24900121a6c349865b0d320be41a8837900e2070c6a5860f1b090356017800905a60b8c06a8d4b00ba361206ac2e305a60514017865d03fe092400484d701aa33ac69780d10d8e1b2481a86d52096326c6aa825d18fd03560a2865f05a60bbc17182e100ba283469b835319c90316631865d1f26197c0e19021186502ee97380cd016a31ac0228024816b197432d81ae8137197432f838b08ba0f3a02dc05b01163642048c65d0cbe104c5c1408b80a6002432e869b0cbe1a640ff810719fe0f3c235809080b7002432e865b1ade312c019805b1b4a17a42f0841907da168c6c9927f00bf1b1c815915e80bb09f4109927e80b700243148d6e808b10442038dc6804b37042048df0802700cc0188d168013017c02e8013008a190c012863b00b60bb41b6812d024e0b4c00485a30cba18fc32d8641011646b40d985e907da02d405d809b19c204e410c40c381aa073a04dc1c30cbe026c08c8ca0813707540cf809b018a313467b40bb9a02352c6d88d25018a0a240b240b58cba211493181fe8117017c004865d0cb64b6a02fc013008a190c012863b00b60bb41b68127001218fc349865b0cbe39ac2e084ef0abe14140258df080bb004c0228643004a18ec02d82ed06da049c00486930cb6197c02e83e509de1e4c2af850518c5017601280090c7e46aa02dc04500260d7c093865f00bd009602d8131008a197c171812b004a344c7bd898c804b009432e865b03de17a402282eb0d36004c34982e306ee037c096805b02620a4434c82ad04ea498c6da8faa80b701140938218804b011417180450cba1a6c349865b0cbe1a646d281671b5e2914093821902120092026c65d0cb607fc02d4045809a197402e81ff0026196c32f8045256604040778a3f011612744c44045808a344a045c65d0cb603342f481af02d1013632e805d03fe196c026405f8232263202ec05d00260a9c15292dd0cbe017c05a8db51311017e00992dd0cb6498c09282fb0cba1a6c349865b0cbe1a6408c815c80bb004c96e865d0cb617a40d78da505f60174092926280bb002431f83e92255012e32e863f0cb6171c73581ae808b050464e40138026022c02e86990d36196c004865d0c7e0a4c12282652465004e045805d062a1a6434d80e9227e002431f86930cbe004c86a831324960914887898911360112009c65b05f2))) (q (q (ReplayFast.packedGroup 6 0x197c97640138cba196c2f4865b0cba0b12001c0150026002432e865b0036168c0018019188e35546978311212a40d4363801f07da174c2f48d8a803f002432e865f199e01840328d0f005600bc0988f930236329200cc65b0006006c2d180150026002432e869b0d32007c0ff8f930492225c00c81d300460c440108d4704fa4aa480b90350e4e1b1c151835100520fb42e985e91bd5008600483110d321a6c32e81ff112e074c00c82491f26168c32f802d004a0d44018806100ca00bc098811b004100c636386cf206a1cac95482a304f634aa012c02d019a196c316869900121a6c32e81ff112e074c00c82731f26168c01486c7206a4aa40038bdd004900b632e865b07da17a420740298cbe0184032802f0262046c4df40238026008a012c3ed1aa2168c0128d3b25e21b1c8158aab07ca34fa012c65f03762c1469f8d4320d604743b58ca10da227f2001c02504ba004c0ee8cff00a6013c015865d03fe092400180230d3211e432e865f0c5632446df8cb707360fb40bf8092800700246c08c4718fe35d406e8002804b006c00a8009003e00940258d8a804b002400f8d0f002a34bc0ea8c4700260c4432d801b0b4619742f483ed199e1b1c81a906e803f004c01180150026007c3158d46803f006c32d801f0062168c009865d1bce1c3481a86d50d8e49fc1f685d3006617a46f58069000620b46e3401f802618ac690401b8026002432e865b0035005600980090cba196c00a801b8bc2005e52e80251b15005600b80130046006c0148033002a005c009802d003d00ce009865d0cb60fb42f48506805b196c32e801106a207fc2d1862b1b963484140803124fe1b1c367902b0e564a840ad8ddb160a324200fc029002e168c009862b003e372a014c0170036004c2da80258c5637aa00ac01700260054011c62b18bd005600b8013002a18ac6e54015802e168c009865d0c7e18ec32d85bb0bd20fb400a801f0c56005a00fc0090622196c6df848d19f204c46cc82e305f50056004869b0d32005413b8b050c5634846ed8031094a49fa00bc0090026168c00d8c471b1616d46bc8d81002e31fc00f8d0f002600246c08c471af20fe406684291b0a2c146be8387013d005e0048d8b1b02032400f8d0f00620fe432e869b0d26196c32f8699010209dc00892b3039e114c1a7802301560a548f5898902b2005a011c089065e1b5a00fc0090cba196c00a8e6f022a07fc6ba802b18fe092408f401b801218a400986271b0100560298e6e8027006c00f80130b8e10ac1f28014803f007c00985c70036104c970401f804600a400f80330026006c20983ed0012114c2358025005a35e41a48d0e805b009401b8d1918ee00b419c4037806249fc36486d506de32242d287d08053007c00d83ed00660024014845308ba11ac68e8d7d007e3232014c0130036104c2e392e1004700cc00e869900121a6c13b865d0cb6008c9598c76804700cc00e865b0105007e019801f18b62c1422e8022803f004c00d84130b8e4b8400f8033004730f40048c47185e094434c869b04ee197432f81570cb62efc00e80571865007e00d841318ae0e1c0198c3d0012311c1f6801308a611ac617836f0dae42046e1401b816a004a00ad2df002718ec32080130926017a009c0450066197432d80131be2349420c80a10bc1004e02c804507da0054019801f0036008c20f8013005200e402480370d8e0fb493f8062806f0024815903500a200dc02e40519a124254685403987da0144363902b206a00e41f6800900b601766bc8d2f1aea0e04046405b87da00de6f3803722be34ea014c033008a005402c801f0036008c20f801307da00a40f1904700920144363902b1b26457c6c8405180120f4c93f8cea8093038476140298532107c1f680090d361a6413780290d8e01741f683d30012197432d869924fe33ac0ca8d2d2566030c008402980121a6c34c826f083e0fb48158039005235748af8d6080730fb468c915f1a2d00a681583ed001200a46bc915f1ae900a61f6865d0cb6031c13d824b00c21b3c39582a306a200e2011c3ed0012362c694842b1bae031c01880610d8e1b2481590350daa4a846f38de31aa2112c014807e8037007c02c804507da005401980090832104c6c58d290026031c03086c70d9240d436a8de71aa200a46b6801b0bd6008c2f68de280530a6469480091b161a6c34c81e30052038406b8d0704ee325c4bf844702e2337a014c07d194d008e00484191b1621e442b845306de325a00fc04507da00cc02884130026016420c8d290012362c06380610d9e1cac36486d525ea168c02a80150c7e190c34d86930d32045c1ef81c307ea01a406b80490046007c6f18d51070609f405f81d502060b4c072884b00520d4419f81ed0546016c124820680d334a40048d8b0cba1a6c32d869904ee325c00892b30202114c1b740238012362c063801f1aa209f405f82d310960d44151815b0492361c64b401f8c820a6478e82230046007a028c059008a0fb401980090d361a4c34c80691b1634a42158dd7018e00c40e1833907ea378c028809a80d3168c5f9405f892a13d202cc015114620ec62540458066197432d85e918d634a46f88045012100de0048d791bce34fa00ac0150b4600cc045803707da016461e8d291a32107c0098d1700be0176004927f1a1d) (ReplayFast.packedGroup 6 0x16fa003c0ef039600a4077858100123e4c005800706360b0403b823b2372066c1ee400b81de00240f7800b02521ec47ee90e103962dda004c02b000e006c00c801b0bd6002c01380cd01de04a43d88167000e0924004839f0a5a13dc47d88e70fae00944724009941a280400580ef02521ec47ee8167000e092487081f1148e201c004402b839603ba00dc0070d12006c03c4029876229a2013cc6907c5004642287f6801703bc0e589dc800f03bc09487b10f2a059c00387df0c1a1ca2003c00501de059c003800b040a148c47e4007801600440778581000e0bbc0f4833b137a04a43d88fdd1372439c08288de800f0044077800b02521ec43a08fdd0f5e001c39486610c260cec4de89cd005226e401390e6805300440778007046a0cec42e85810202180496b40078b0200440778101001604a43d8879502ce161c2b2833b0052001c42e8def139d00a607785810cea059c0ff8efd0bc204a43d887950b0e159410486752465009e01d82d3000e1cc41848c4501ce048c2b5926f09820012005c0ef02ce04a43d8853900162382012c1f10011006e304801a800300040534023800216c2010c001246d007e0009144803700047d640178002414a00ac00103d5003e0008f8a8017148c0024009a1e21eec3a987af1eca1ec43a08d0d1f960c1c8599119031a0a1c065848f0c3100160048a51000a005490a89f313be294c011832b002a1a9400591730a62157c0d283570ea21cec6bb400b8046294c19589df0f8e1f2c7ee87530de20d5c0be88ee800b001410c400987c6002400a86750016003c00580118b02019a004c2f1001600140048ac315de21fc11b81ef095219e43d88721002200d42bd809d14e5004628b800985e200140048871132e08dc0f784a90cf21ec47ee834a80130024008807b002200740fc852f000a232442080f48023002c8f7801d03de004409487b10f763f743a982d10a5e134c4598b90802347bc25480f1086900260e58008800b04c400b80cd003600840028c69003a07bc03a8009132e2bbc2e18128800b00144ef80110042005c00d82f1019a007c4cb8987234e14044cc919b0c1607bc01e899a803f008400b8a53019a14b400f91a70c262fda010c017019a00840128c6913b9009628b8021803603bc0b38017019a008463482dc8043006c0778a5307de008448581290f761d4c3d88fdd00460bc44c38011101e0b441678b7703de0ad4131860d1335008600d80ef002e04a43d88fdd019a14b408282d103de00746348a3a8037006c0148025004e002c0148ac3020a00845468017019a005400d85db174207d42dc4029805a00a401580270356008400a801b001619b47e7891b0166171c1ac874f0f2a3f742c382cd13bd00ae00b8a530036033400a85430056368a016c027002e033400a801b0bb6294c8f483188057177430980b88053009c00b80cd0a5a2cac6348434804f006c00b8a53019a00542ed86131331008600d88ef002a005c06685db14a6008418c4025802e03340058b9f03ce0ba2010c10514a6008401181ab0d02280a011c00b141d008600a86a500261aaa00dc8ad133a005c0668c6901a5006688f831b04760cc40b591b90489005e00b8a510032277c082801b05e214240108023035619ec3dc86c10275008e178800b173e466c0f7801d0ed2023c5d085710c162e8a010c50905e200644ef8105001603bc2ea812902f21ec43dc85390d8204ec0d58b53151a294c3068613174649f45d0401b93ba04c400c82470016006c1cc802105e2142452991fb1faa083492d919b0c6a0aec3d887bb03de1e5437d8753010e14b45068b2b16da06ac1ac835702ce0c842c291010302054c8779077153d008600b826a8037005c13581310032091c00582f10a12294c8fd8fd524b6466c15a87b10f7607bc3a9801b0baa14b429c8a0d16da2a7c1318148803714240988019048e0bc400b919b03de0fb400d401f8a5a2fd200dc01d0a5a0e145fa4019802e0fb4490899d05e2142433d87b10f06006400889872336216c0f780050c6e136c1cc839f070a265a00cc017133a0bc4284867b0f623f7449081311ae6205c07e89430de224da00bc8ef002a21443528131002e071c07140179ae6214200ac50311dd004e00087088017002c0e583e2802304140848986801703cc52880010012294c330800b131227742ad80050c0a03e4236874316ee18347238227111a0524296899a80170024529801100160332008c0851afe31a407e80ed03de01aa005c0090d66175c00480f123de145a004c0ef149500167288be10a5e261a001c02711e5000600580030d26005421280010286158c0b74001800618fc0058015083a18ec32d865d00121a6421285e10b8a0014009869b02da11e413b801100020404171804c802b002c00c80030cba1a6c349865b0cbe1a6400a8119002e106c86d8a5d00e1005e004865d0cb6005c452800a802b002c001865d0c7e18ec32d8147028636940b78a5d20b21cba009c00b0006002432e865b0846105c21090db002d002e32e865b25ce06bc00980030016053400c869b0d261a64038400b819a006432e865b0016005497381af1b8e10046f5400b819a006432e865b25ce436c0058dd707ee37aa00cc65d0cb622540048d8500060064212862b1bc900660048d850c5237c200ac0030cba)) (q (ReplayFast.packedGroup 4 0x1e9c00786950d1a40340ef82c91bb2000414f92d7068e00143588279217a00540058e1b0fa60252005c00b00aa0d1c1918f591dba3b047a983bd034d006e089802100322d64023400781e60aac00381410f4d001e003801903fe044c26280210cd603cc0e582710bc6050481d868d0d2e007c27a8125027a01041f48b7901b2008c00d900d058e37bc1a38dd9064642f4002801d0132042c76e8533102a1fb465d401f828240ec3468019004213142f18111022619ac0e5801f002f02dc00b80b0803f04942a080078222044c262802101fa006433580f303961a947e7917104e2002400388af0dfa171c0a58399080a14f42b185e3075a11a48d8831f003e1fec40990c70ff1008601080250282268a012c6a50265008633580f303960434138841505ee1e9a00cc25f0031006e6b981110396282416580af02a1006600291ef037d00567a28f490a363aea005c40d0199002635285ae800f036c04b4003800e002c00285230006006c3008cfa8007000c00580050a46002420280070cde09c426288171ae62b8423186890aee008402180150bf1001e0028523000e184c00c401d9e5a3ad428d8f308007000c135401b800602a200cc003052d002e00188ac8013000c3fa4007936e000e07b800301de072c0778007003a07bc0b38007040a) (q (ReplayFast.packedGroup 2 0x6407984c525820bdc03680a30f4e178c2d6806e8003008400c80f30396001c00086a500121bf400980a50a7a0d1c00640018222044c262866b0396006c00091ad16b2049481d868d002e1502000c0f30032001c00d801107ce23141f481110226450c03984c5004219ac0e58b59024a04f409f84ef2076) (ReplayFast.packedGroup 0 0xf8c0018d73039619ac000810d0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31790 : (runProg 6 (evenMask 217) (s31790,get4 s31790 0) p31790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h55 h56 h64 h75 h78 h84 h90 h107 h108 h109 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s31790 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4140 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R (R Z5105 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1829,Z5772,Z1829,Z1829⟩,⟨(R u126 Z2806 126),(R Z6783 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z247,(R (R Z4758 u20 20) u84 84),Z247,Z247⟩,⟨(R u55 (R u7 Z1139 7) 55),(R Z5221 u127 127),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨(R u7 Z1986 7),Z6060,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3119,(R Z7097 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z446,(R Z4923 u78 78),Z446,Z446⟩,⟨Z1447,Z5421,Z1447,Z1447⟩,⟨Z2258,(R Z6334 u108 108),Z2258,Z2258⟩,⟨Z3471,(R Z7578 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z673 u30 30),(R Z5008 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1663 1),(R Z5576 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6514,Z2560,Z2560⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4197,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5132 u20 20) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1857,(R (R Z5837 u109 109) u127 127),Z1857,Z1857⟩,⟨(R u55 Z2839 55),(R (R Z6844 u28 28) u108 108),(R u55 Z2839 55),(R u55 Z2839 55)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4797 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u56 Z1197 56),Z5270,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 Z2042 56),Z6118,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u55 Z3231 55),(R Z7159 u108 108),(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩,⟨⟨(R u75 Z522 75),(R (R (R Z4944 u78 78) u90 90) u109 109),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1553,Z5448,Z1553,Z1553⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6382,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3528,Z7657,Z3528,Z3528⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5036 u78 78),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1729,(R Z5627 u109 109),Z1729,Z1729⟩,⟨Z2612,(R Z6558 u28 28),Z2612,Z2612⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4524 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1072,(R (R Z5152 u20 20) u84 84),Z1072,Z1072⟩,⟨Z1897,Z5978,Z1897,Z1897⟩,⟨(R u121 Z2952 121),Z6898,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4839,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),(R (R Z5339 u90 90) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),Z6164,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3337,(R Z7366 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u75 Z575 75),(R Z4966 u78 78),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1584,Z5495,Z1584,Z1584⟩,⟨(R (R Z2451 u109 109) u127 127),Z6424,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3591,(R Z7749 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z794,(R (R Z5061 u20 20) u84 84),Z794,Z794⟩,⟨Z1756,Z5668,Z1756,Z1756⟩,⟨Z2663,(R Z6614 u108 108),Z2663,Z2663⟩,Z3875⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4720 u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1113,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1113,Z1113⟩,⟨Z1954,Z6012,Z1954,Z1954⟩,⟨(R u57 Z3019 57),(R Z6992 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R (R Z4905 u20 20) u78 78) u84 84) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u75 Z1373 75),(R Z5375 u90 90),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6294,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3386,(R Z7470 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z620,(R Z4989 u78 78),Z620,Z620⟩,⟨Z1638,Z5527,Z1638,Z1638⟩,⟨(R Z2504 u110 110),Z6466,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3642⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1794,(R Z5709 u109 109),Z1794,Z1794⟩,⟨(R (R Z2714 u84 84) u120 120),Z6664,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4064 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4159 u20 20) u84 84) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R (R (R Z5114 u20 20) u84 84) u127 127),Z917,Z917⟩,⟨Z1834,Z5779,Z1834,Z1834⟩,⟨(R u126 Z2818 126),(R Z6808 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z270,(R (R Z4766 u20 20) u84 84),Z270,Z270⟩,⟨(R u7 Z1146 7),Z5231,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u55 (R u7 Z1993 7) 55),Z6074,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7118 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z456,(R Z4927 u78 78),Z456,Z456⟩,⟨(R (R Z1472 u30 30) u61 61),Z5427,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2262,Z6350,Z2262,Z2262⟩,⟨Z3495,Z7586,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z714 7),(R Z5014 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),(R Z5586 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2584 u58 58),Z6524,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3727⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4276 u90 90),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1032,(R (R (R Z5137 u20 20) u84 84) u127 127),Z1032,Z1032⟩,⟨(R Z1866 u108 108),(R Z5865 u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 (R u55 Z2885 55) 56),Z6886,(R u56 (R u55 Z2885 55) 56),(R u56 (R u55 Z2885 55) 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4802,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),(R (R Z5291 u109 109) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2061,(R Z6130 u28 28),Z2061,Z2061⟩,⟨(R u126 Z3306 126),Z7298,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u75 Z531 75),(R (R Z4950 u78 78) u90 90),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨Z1559,Z5458,Z1559,Z1559⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6394,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3548,(R (R Z7693 u28 28) u108 108),Z3548,Z3548⟩⟩,⟨⟨Z761,(R Z5043 u78 78),Z761,Z761⟩,⟨Z1738,(R Z5637 u127 127),Z1738,Z1738⟩,⟨Z2623,Z6574,Z2623,Z2623⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4624 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1076,Z1076⟩,⟨(R Z1919 u109 109),Z5988,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2956 121),Z6923,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4851 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R (R Z5351 u90 90) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),Z6248,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3352,Z7400,Z3352,Z3352⟩⟩,⟨⟨Z583,(R (R Z4971 u78 78) u109 109),Z583,Z583⟩,⟨(R Z1602 u127 127),(R Z5505 u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2459,Z6432,Z2459,Z2459⟩,⟨Z3610,(R Z7760 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z804,(R (R Z5066 u20 20) u84 84),Z804,Z804⟩,⟨Z1760,(R Z5682 u109 109),Z1760,Z1760⟩,⟨(R u56 Z2667 56),Z6632,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3883⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4737 u78 78),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1118,(R (R (R Z5189 u20 20) u84 84) u127 127),Z1118,Z1118⟩,⟨Z1962,Z6020,Z1962,Z1962⟩,⟨(R u121 Z3046 121),(R Z7058 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4909 u20 20) u78 78) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u75 Z1381 75),(R Z5380 u90 90),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u107 (R u75 Z2228 75) 107),Z6304,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨Z3413,Z7503,Z3413,Z3413⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4994 u78 78) u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1643,Z5538,Z1643,Z1643⟩,⟨(R u57 Z2512 57),(R Z6480 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1808 107),(R Z5716 u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6680,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4081 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4165 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z941 u20 20),(R (R Z5120 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1838,(R Z5817 u109 109),Z1838,Z1838⟩,⟨(R u56 (R u55 Z2829 55) 56),Z6831,(R u56 (R u55 Z2829 55) 56),(R u56 (R u55 Z2829 55) 56)⟩⟩,⟨⟨(R Z294 u78 78),Z4782,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1161 71),Z5245,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),Z6082,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3199 126),(R Z7131 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z470,(R Z4935 u78 78),Z470,Z470⟩,⟨Z1496,(R Z5435 u109 109),Z1496,Z1496⟩,⟨Z2268,Z6360,Z2268,Z2268⟩,⟨Z3503,(R Z7591 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z733 71),(R Z5019 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),(R Z5600 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,(R Z6538 u28 28),Z2596,Z2596⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4392 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1049,(R (R Z5142 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1871,Z5956,Z1871,Z1871⟩,⟨(R u57 Z2939 57),Z6890,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4812 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5319 u90 90) u109 109),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2074,Z6140,Z2074,Z2074⟩,⟨Z3322,Z7334,Z3322,Z3322⟩⟩,⟨⟨Z546,(R Z4954 u78 78),Z546,Z546⟩,⟨Z1569,Z5471,Z1569,Z1569⟩,⟨Z2401,Z6408,Z2401,Z2401⟩,⟨Z3566,Z7702,Z3566,Z3566⟩⟩,⟨⟨Z774,(R (R Z5050 u78 78) u127 127),Z774,Z774⟩,⟨Z1743,(R Z5649 u127 127),Z1743,Z1743⟩,⟨Z2647,(R Z6586 u108 108),Z2647,Z2647⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4644 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1088,Z1088⟩,⟨(R Z1923 u109 109),Z5996,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u121 Z2960 121),Z6937,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4863,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5357 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2141 46),Z6260,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3359,(R Z7440 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4978 u78 78) u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1606,Z5511,Z1606,Z1606⟩,⟨(R u46 Z2469 46),Z6442,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3616,(R Z7778 u108 108),Z3616,Z3616⟩⟩,⟨⟨Z809,(R (R Z5071 u20 20) u84 84),Z809,Z809⟩,⟨Z1764,Z5689,Z1764,Z1764⟩,⟨(R u56 Z2677 56),(R Z6640 u108 108),(R u56 Z2677 56),(R u56 Z2677 56)⟩,(R (R Z3979 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4743 u78 78) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1125,(R Z5197 u90 90),Z1125,Z1125⟩,⟨(R Z1971 u110 110),Z6032,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3059 121),(R Z7072 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4914 u20 20) u78 78) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1427,(R (R Z5392 u90 90) u109 109),Z1427,Z1427⟩,⟨(R u107 (R u75 Z2234 75) 107),(R Z6312 u28 28),(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨Z3437,Z7515,Z3437,Z3437⟩⟩,⟨⟨Z654,(R Z4998 u78 78),Z654,Z654⟩,⟨Z1652,Z5546,Z1652,Z1652⟩,⟨(R u121 Z2538 121),(R Z6496 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3665⟩,⟨⟨Z873,(R (R Z5092 u20 20) u84 84),Z873,Z873⟩,⟨Z1820,Z5745,Z1820,Z1820⟩,⟨Z2755,(R Z6694 u108 108),Z2755,Z2755⟩,(R Z4096 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4176 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R (R Z5127 u20 20) u84 84),Z958,Z958⟩,⟨Z1850,(R (R Z5827 u109 109) u127 127),Z1850,Z1850⟩,⟨(R u56 (R u55 Z2834 55) 56),Z6837,(R u56 (R u55 Z2834 55) 56),(R u56 (R u55 Z2834 55) 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4789 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),Z5251,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z6108,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3204 126),(R Z7141 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4939 u78 78) u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u126 Z1530 126),Z5441,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u46 Z2304 46),Z6374,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3519,(R Z7595 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5031 u78 78) u109 109),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1712,Z5615,Z1712,Z1712⟩,⟨Z2607,(R Z6550 u28 28),Z2607,Z2607⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4440 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1056,Z1056⟩,⟨Z1885,Z5970,Z1885,Z1885⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6894,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4824,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 Z1242 57),(R Z5330 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2080 u120 120),Z6152,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3327,(R Z7353 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z564,(R Z4960 u78 78),Z564,Z564⟩,⟨Z1579,(R Z5484 u109 109),Z1579,Z1579⟩,⟨(R Z2426 u43 43),Z6416,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3574,(R Z7736 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z780,(R (R (R Z5057 u20 20) u84 84) u90 90),Z780,Z780⟩,⟨Z1752,Z5659,Z1752,Z1752⟩,⟨Z2659,Z6596,Z2659,Z2659⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4656,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R (R Z5176 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1931,Z6004,Z1931,Z1931⟩,⟨(R u121 Z2964 121),Z6973,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4882 u109 109) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5363 u90 90),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u46 Z2154 46),Z6276,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3380,Z7456,Z3380,Z3380⟩⟩,⟨⟨Z605,(R (R Z4983 u78 78) u109 109),Z605,Z605⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5517,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2500,(R Z6456 u28 28),Z2500,Z2500⟩,⟨Z3633,(R Z7791 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1789 u43 43),Z5698,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2695,Z6648,Z2695,Z2695⟩,(R (R (R Z4051 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4749 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z5209,Z1129,Z1129⟩,⟨(R Z1976 u110 110),Z6048,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7084,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4919 u20 20) u78 78) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5403 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2254,Z6324,Z2254,Z2254⟩,⟨Z3446,(R Z7522 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z5004 u78 78) u109 109),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1656,(R Z5561 u109 109),Z1656,Z1656⟩,⟨(R u121 Z2547 121),Z6506,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3690⟩,⟨⟨Z897,(R (R Z5098 u20 20) u84 84),Z897,Z897⟩,⟨Z1825,(R Z5764 u109 109),Z1825,Z1825⟩,⟨(R Z2769 u119 119),Z6737,(R Z2769 u119 119),(R Z2769 u119 119)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4144 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5107 u20 20) u84 84) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1831,(R Z5773 u127 127),Z1831,Z1831⟩,⟨(R u126 Z2807 126),(R Z6789 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z267,(R (R (R Z4760 u20 20) u84 84) u109 109),Z267,Z267⟩,⟨(R u7 Z1141 7),Z5222,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u55 (R u7 Z1987 7) 55),(R Z6062 u28 28),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R Z3120 u108 108),Z7107,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z447,(R Z4924 u78 78),Z447,Z447⟩,⟨Z1461,(R Z5423 u109 109),Z1461,Z1461⟩,⟨Z2259,Z6338,Z2259,Z2259⟩,⟨Z3472,Z7580,Z3472,Z3472⟩⟩,⟨⟨Z705,(R Z5010 u78 78),Z705,Z705⟩,⟨(R u1 Z1666 1),Z5577,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,Z6516,Z2576,Z2576⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4229,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5133 u20 20) u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1860,Z5855,Z1860,Z1860⟩,⟨(R u55 Z2842 55),(R Z6845 u28 28),(R u55 Z2842 55),(R u55 Z2842 55)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4798 u90 90) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1203 u20 20),Z5272,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2052,Z6124,Z2052,Z2052⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7163 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R (R Z4945 u78 78) u90 90),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨Z1554,Z5450,Z1554,Z1554⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6384,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3545,(R Z7689 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z751 71),(R Z5037 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,(R Z5628 u109 109),Z1734,Z1734⟩,⟨Z2613,(R Z6560 u28 28),Z2613,Z2613⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4548,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1073,(R (R Z5153 u20 20) u84 84),Z1073,Z1073⟩,⟨Z1898,Z5980,Z1898,Z1898⟩,⟨(R u121 Z2953 121),Z6899,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4842,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R (R Z5344 u90 90) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2105 u43 43),Z6236,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3339,Z7367,Z3339,Z3339⟩⟩,⟨⟨(R u75 Z577 75),(R Z4967 u78 78),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1590,(R Z5498 u127 127),Z1590,Z1590⟩,⟨Z2454,Z6426,Z2454,Z2454⟩,⟨Z3593,(R (R Z7750 u28 28) u108 108),Z3593,Z3593⟩⟩,⟨⟨Z801,(R (R Z5062 u20 20) u84 84),Z801,Z801⟩,⟨Z1757,Z5670,Z1757,Z1757⟩,⟨(R Z2664 u119 119),(R Z6616 u108 108),(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z3880⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4733 u20 20) u78 78) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1114,(R (R Z5183 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1956,(R Z6014 u108 108),Z1956,Z1956⟩,⟨(R u57 Z3020 57),(R (R Z6997 u28 28) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4906 u20 20) u78 78) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u75 Z1375 75),(R Z5376 u90 90),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R Z2187 u110 110),Z6296,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3388,(R Z7475 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z621,(R (R Z4990 u78 78) u127 127),Z621,Z621⟩,⟨Z1640,(R Z5531 u127 127),Z1640,Z1640⟩,⟨(R (R Z2506 u108 108) u110 110),Z6468,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3644⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1796 107),Z5710,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6666,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4069 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4160 u20 20) u84 84) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,(R (R Z5116 u20 20) u84 84),Z935,Z935⟩,⟨Z1835,(R Z5782 u127 127),Z1835,Z1835⟩,⟨(R u56 (R u55 Z2826 55) 56),(R Z6825 u108 108),(R u56 (R u55 Z2826 55) 56),(R u56 (R u55 Z2826 55) 56)⟩⟩,⟨⟨Z271,Z4772,Z271,Z271⟩,⟨(R u55 (R u7 Z1148 7) 55),(R Z5234 u127 127),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R u7 Z1995 7),Z6076,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7124 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z459,(R (R Z4929 u78 78) u109 109),Z459,Z459⟩,⟨Z1484,Z5429,Z1484,Z1484⟩,⟨(R Z2264 u43 43),Z6354,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3498,(R Z7588 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z719 7),(R Z5015 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R Z5590 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6526,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3729⟩⟩,⟨⟨⟨Z35,(R (R Z4284 u90 90) u109 109),Z35,Z35⟩,⟨Z1044,(R (R Z5138 u20 20) u84 84),Z1044,Z1044⟩,⟨(R Z1868 u108 108),(R Z5868 u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 (R u55 Z2888 55) 56),Z6887,(R u56 (R u55 Z2888 55) 56),(R u56 (R u55 Z2888 55) 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4803,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5296,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2067,(R Z6132 u28 28),Z2067,Z2067⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7303 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R (R (R Z4951 u78 78) u90 90) u127 127),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1560,(R Z5465 u109 109),Z1560,Z1560⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6402,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3550,(R Z7695 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z770,(R (R Z5046 u78 78) u127 127),Z770,Z770⟩,⟨Z1739,Z5639,Z1739,Z1739⟩,⟨(R u55 Z2632 55),Z6576,(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4628 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1077,Z1077⟩,⟨Z1920,(R Z5990 u28 28),Z1920,Z1920⟩,⟨(R u121 Z2957 121),(R Z6928 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4860 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1282 u90 90),(R Z5352 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6252,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3353,(R Z7407 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z584,(R Z4972 u78 78),Z584,Z584⟩,⟨(R Z1603 u127 127),(R Z5508 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2461,(R Z6434 u108 108),Z2461,Z2461⟩,⟨Z3613,(R (R Z7763 u28 28) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z5067 u20 20) u84 84),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1761,(R Z5685 u109 109),Z1761,Z1761⟩,⟨Z2668,Z6634,Z2668,Z2668⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4738 u78 78),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1119,(R Z5193 u90 90),Z1119,Z1119⟩,⟨Z1963,Z6022,Z1963,Z1963⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7059,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R (R Z4910 u20 20) u78 78) u84 84),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u75 Z1384 75),(R (R Z5381 u90 90) u127 127),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u107 (R u75 Z2230 75) 107),Z6306,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨Z3415,(R Z7512 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4995 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1646,(R Z5541 u127 127),Z1646,Z1646⟩,⟨(R u57 Z2515 57),Z6484,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3651⟩,⟨⟨(R u65 Z856 65),(R (R Z5088 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u67 67),(R Z5730 u109 109),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2719,Z6682,Z2719,Z2719⟩,(R Z4083 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4168 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u20 20),(R (R Z5121 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1845,(R Z5819 u109 109),Z1845,Z1845⟩,⟨(R u56 (R u55 Z2830 55) 56),Z6832,(R u56 (R u55 Z2830 55) 56),(R u56 (R u55 Z2830 55) 56)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4784 u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1163 71),(R Z5246 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2010 71),Z6084,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3200 126),(R Z7132 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z481,(R (R Z4936 u78 78) u127 127),Z481,Z481⟩,⟨Z1497,Z5436,Z1497,Z1497⟩,⟨(R u46 Z2299 46),(R Z6362 u28 28),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3505,(R Z7592 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z5020 u78 78) u127 127),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u65 Z1700 65),(R Z5609 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2598,(R Z6542 u28 28),Z2598,Z2598⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4408,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,(R (R Z5143 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1873,Z5958,Z1873,Z1873⟩,⟨(R u57 Z2941 57),(R Z6891 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4813,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5326 u90 90) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2077 u120 120),Z6144,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3323,(R Z7339 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z557,(R Z4955 u78 78),Z557,Z557⟩,⟨Z1574,(R Z5472 u127 127),Z1574,Z1574⟩,⟨Z2404,(R Z6410 u28 28),Z2404,Z2404⟩,⟨Z3568,Z7703,Z3568,Z3568⟩⟩,⟨⟨Z775,(R Z5052 u78 78),Z775,Z775⟩,⟨Z1746,(R Z5652 u127 127),Z1746,Z1746⟩,⟨Z2648,(R Z6588 u108 108),Z2648,Z2648⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4645 u109 109) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R (R Z5171 u20 20) u84 84) u109 109) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1924,Z5998,Z1924,Z1924⟩,⟨(R u121 Z2961 121),(R Z6942 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4864,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,(R Z5358 u90 90),Z1341,Z1341⟩,⟨(R u46 Z2147 46),Z6264,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3372,Z7442,Z3372,Z3372⟩⟩,⟨⟨Z599,(R Z4979 u78 78),Z599,Z599⟩,⟨Z1614,(R Z5513 u109 109),Z1614,Z1614⟩,⟨Z2472,Z6444,Z2472,Z2472⟩,⟨Z3619,(R Z7783 u108 108),Z3619,Z3619⟩⟩,⟨⟨Z811,(R (R (R Z5072 u20 20) u84 84) u127 127),Z811,Z811⟩,⟨Z1765,Z5691,Z1765,Z1765⟩,⟨(R u56 Z2678 56),Z6642,(R u56 Z2678 56),(R u56 Z2678 56)⟩,(R Z3988 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4745 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1126,(R (R Z5200 u90 90) u109 109),Z1126,Z1126⟩,⟨(R Z1972 u110 110),Z6040,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7073,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R (R Z4915 u20 20) u78 78) u84 84),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1430,(R (R Z5395 u90 90) u109 109),Z1430,Z1430⟩,⟨(R u107 (R u75 Z2235 75) 107),Z6316,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨Z3441,Z7517,Z3441,Z3441⟩⟩,⟨⟨(R u46 Z656 46),(R Z5000 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1653,Z5547,Z1653,Z1653⟩,⟨(R u121 Z2541 121),Z6500,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3668⟩,⟨⟨Z881,(R (R (R Z5094 u20 20) u84 84) u109 109),Z881,Z881⟩,⟨Z1821,(R Z5761 u109 109),Z1821,Z1821⟩,⟨Z2764,Z6702,Z2764,Z2764⟩,(R Z4108 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4184 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,(R (R Z5128 u20 20) u84 84),Z961,Z961⟩,⟨Z1851,(R Z5828 u109 109),Z1851,Z1851⟩,⟨(R u55 Z2836 55),(R Z6839 u28 28),(R u55 Z2836 55),(R u55 Z2836 55)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4791 u90 90) u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1177 u119 119),Z5254,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u71 Z2021 71),Z6112,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3206 126),(R Z7148 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4940 u78 78) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u126 Z1535 126),(R Z5442 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2310,Z6376,Z2310,Z2310⟩,⟨Z3521,Z7634,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5032 u78 78) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,(R Z5616 u127 127),Z1723,Z1723⟩,⟨Z2608,(R Z6552 u28 28),Z2608,Z2608⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4465 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1058,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1058,Z1058⟩,⟨Z1893,Z5972,Z1893,Z1893⟩,⟨(R u121 Z2949 121),Z6895,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z334,(R Z4825 u127 127),Z334,Z334⟩,⟨(R u57 Z1244 57),(R (R Z5332 u90 90) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2081 u120 120),(R Z6156 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3328,(R Z7357 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R Z4962 u78 78),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨Z1580,(R Z5486 u109 109),Z1580,Z1580⟩,⟨(R Z2427 u43 43),Z6418,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3575,(R (R Z7737 u28 28) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z782,(R (R Z5058 u20 20) u84 84),Z782,Z782⟩,⟨Z1753,(R Z5664 u109 109),Z1753,Z1753⟩,⟨(R Z2660 u119 119),Z6602,(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3864⟩⟩,⟨⟨⟨Z141,Z4660,Z141,Z141⟩,⟨Z1106,(R (R (R Z5177 u20 20) u84 84) u127 127),Z1106,Z1106⟩,⟨Z1937,Z6006,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6976,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4887,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1369,(R (R Z5365 u90 90) u109 109),Z1369,Z1369⟩,⟨(R Z2160 u58 58),(R Z6280 u108 108),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3382,(R Z7457 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z606,(R Z4985 u78 78),Z606,Z606⟩,⟨Z1634,Z5519,Z1634,Z1634⟩,⟨(R (R Z2501 u108 108) u110 110),Z6460,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3635⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u43 43),Z5700,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2700,Z6654,Z2700,Z2700⟩,(R (R (R Z4052 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4750 u78 78) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z5212,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,Z6052,Z1977,Z1977⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7085 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4920 u20 20) u78 78) u84 84) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5407 u90 90) u127 127),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2255,Z6328,Z2255,Z2255⟩,⟨Z3452,(R (R Z7527 u28 28) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z663,(R Z5005 u78 78),Z663,Z663⟩,⟨Z1657,(R Z5562 u109 109),Z1657,Z1657⟩,⟨(R u121 Z2548 121),Z6508,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3691⟩,⟨⟨Z909,(R (R (R Z5101 u20 20) u84 84) u127 127),Z909,Z909⟩,⟨Z1826,(R Z5766 u109 109),Z1826,Z1826⟩,⟨Z2770,(R Z6738 u28 28),Z2770,Z2770⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4148 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u90 90),(R (R Z5110 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1832,Z5774,Z1832,Z1832⟩,⟨(R u126 Z2815 126),Z6795,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z268,(R (R Z4762 u20 20) u84 84),Z268,Z268⟩,⟨(R u7 Z1143 7),Z5224,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),Z6068,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3121 u108 108),(R Z7108 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z452,(R Z4925 u78 78),Z452,Z452⟩,⟨(R (R Z1469 u30 30) u61 61),Z5424,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2260,Z6340,Z2260,Z2260⟩,⟨Z3489,Z7581,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5011 u78 78) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1668 1),(R Z5580 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6518 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4231,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u67 67),(R (R Z5134 u20 20) u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1863,(R Z5859 u127 127),Z1863,Z1863⟩,⟨(R u55 Z2851 55),(R Z6852 u108 108),(R u55 Z2851 55),(R u55 Z2851 55)⟩⟩,⟨⟨(R u71 Z318 71),Z4799,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1210,Z5275,Z1210,Z1210⟩,⟨Z2057,Z6126,Z2057,Z2057⟩,⟨(R u126 Z3302 126),Z7295,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R (R Z4946 u78 78) u90 90),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨Z1556,(R Z5453 u127 127),Z1556,Z1556⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6386 u108 108),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3546,(R Z7690 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z758,(R Z5040 u78 78),Z758,Z758⟩,⟨Z1735,(R Z5630 u109 109),Z1735,Z1735⟩,⟨(R u55 Z2619 55),(R Z6562 u28 28),(R u55 Z2619 55),(R u55 Z2619 55)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4560 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1074,(R (R Z5155 u20 20) u84 84),Z1074,Z1074⟩,⟨Z1903,Z5984,Z1903,Z1903⟩,⟨(R u121 Z2954 121),Z6920,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4844,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R Z5346 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6240,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3341,(R Z7379 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u75 Z578 75),(R Z4968 u78 78),(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1600,Z5499,Z1600,Z1600⟩,⟨(R u46 Z2455 46),Z6428,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3606,(R Z7754 u28 28),Z3606,Z3606⟩⟩,⟨⟨Z802,(R (R Z5063 u20 20) u84 84),Z802,Z802⟩,⟨Z1758,(R Z5680 u109 109),Z1758,Z1758⟩,⟨(R Z2665 u119 119),Z6620,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3881⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4735 u78 78) u90 90),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1115,(R (R Z5185 u20 20) u84 84),Z1115,Z1115⟩,⟨Z1957,(R Z6016 u108 108),Z1957,Z1957⟩,⟨(R u57 Z3022 57),(R Z7005 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,(R (R (R Z4907 u20 20) u78 78) u84 84),Z387,Z387⟩,⟨Z1378,(R Z5377 u90 90),Z1378,Z1378⟩,⟨(R (R Z2188 u108 108) u110 110),Z6298,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3390,Z7490,Z3390,Z3390⟩⟩,⟨⟨Z623,(R Z4991 u78 78),Z623,Z623⟩,⟨Z1641,(R Z5534 u109 109),Z1641,Z1641⟩,⟨Z2507,Z6472,Z2507,Z2507⟩,Z3645⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1799 107),Z5711,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2716 u84 84),(R Z6674 u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z4072 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4161 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R (R Z5117 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1836,(R Z5785 u127 127),Z1836,Z1836⟩,⟨(R u56 (R u55 Z2827 55) 56),(R Z6829 u28 28),(R u56 (R u55 Z2827 55) 56),(R u56 (R u55 Z2827 55) 56)⟩⟩,⟨⟨Z289,Z4774,Z289,Z289⟩,⟨(R u55 (R u7 Z1149 7) 55),(R Z5239 u109 109),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨(R u55 (R u7 Z1996 7) 55),Z6078,(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u126 Z3195 126),(R Z7128 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z462,(R Z4930 u78 78),Z462,Z462⟩,⟨Z1487,Z5431,Z1487,Z1487⟩,⟨(R Z2266 u43 43),Z6356,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3500,(R Z7589 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z720 7),(R Z5016 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z5594,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6534 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4316,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1046,Z1046⟩,⟨(R Z1869 u108 108),(R Z5871 u127 127),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2897 56),Z6888,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4807,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5313 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2069,Z6136,Z2069,Z2069⟩,⟨Z3318,(R Z7316 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R Z4952 u78 78),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1566,Z5467,Z1566,Z1566⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6404,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3563,Z7699,Z3563,Z3563⟩⟩,⟨⟨Z771,(R Z5047 u78 78),Z771,Z771⟩,⟨Z1740,(R Z5642 u127 127),Z1740,Z1740⟩,⟨Z2642,Z6580,Z2642,Z2642⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4632 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1079,Z1079⟩,⟨(R Z1921 u109 109),(R Z5992 u28 28),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u121 Z2958 121),Z6934,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4861,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5353 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6254 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3355,(R Z7413 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z586,(R Z4975 u78 78),Z586,Z586⟩,⟨(R Z1604 u127 127),Z5509,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2463,(R Z6436 u108 108),Z2463,Z2463⟩,⟨Z3614,(R (R Z7764 u28 28) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z5068 u20 20) u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1762,(R (R Z5686 u109 109) u127 127),Z1762,Z1762⟩,⟨(R u56 Z2671 56),Z6636,(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R Z3898 u78 78)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z4740 u78 78),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1123,(R Z5194 u90 90),Z1123,Z1123⟩,⟨Z1966,Z6024,Z1966,Z1966⟩,⟨(R u121 Z3048 121),(R Z7064 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4911 u20 20) u78 78) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R (R Z5390 u90 90) u109 109),Z1389,Z1389⟩,⟨(R u107 Z2232 107),Z6308,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3417,Z7513,Z3417,Z3417⟩⟩,⟨⟨(R Z651 u109 109),(R Z4996 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1649,(R Z5543 u109 109),Z1649,Z1649⟩,⟨(R u57 Z2516 57),Z6486,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3661⟩,⟨⟨Z859,(R (R Z5089 u20 20) u84 84),Z859,Z859⟩,⟨Z1818,(R (R Z5731 u109 109) u127 127),Z1818,Z1818⟩,⟨(R u55 Z2735 55),(R Z6690 u108 108),(R u55 Z2735 55),(R u55 Z2735 55)⟩,(R Z4084 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4171 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R (R Z5123 u20 20) u84 84),Z943,Z943⟩,⟨Z1847,(R (R Z5822 u109 109) u127 127),Z1847,Z1847⟩,⟨(R u56 (R u55 Z2832 55) 56),Z6834,(R u56 (R u55 Z2832 55) 56),(R u56 (R u55 Z2832 55) 56)⟩⟩,⟨⟨Z296,(R Z4785 u90 90),Z296,Z296⟩,⟨(R u71 Z1167 71),Z5247,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),Z6092,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3201 126),(R (R Z7133 u28 28) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4937 u78 78) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1498,Z5437,Z1498,Z1498⟩,⟨(R u46 Z2300 46),Z6368,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3506,(R (R Z7593 u28 28) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5029 u78 78) u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),Z5611,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2602,(R Z6544 u28 28),Z2602,Z2602⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4416,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1053,(R (R Z5144 u20 20) u84 84),Z1053,Z1053⟩,⟨Z1876,Z5966,Z1876,Z1876⟩,⟨(R u57 Z2946 57),Z6892,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4816,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R Z5327 u90 90),Z1235,Z1235⟩,⟨Z2078,Z6148,Z2078,Z2078⟩,⟨Z3325,Z7344,Z3325,Z3325⟩⟩,⟨⟨Z559,(R Z4956 u78 78),Z559,Z559⟩,⟨Z1577,(R Z5481 u109 109),Z1577,Z1577⟩,⟨(R Z2423 u43 43),(R Z6412 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3570,(R Z7728 u108 108),Z3570,Z3570⟩⟩,⟨⟨Z777,(R (R Z5053 u78 78) u127 127),Z777,Z777⟩,⟨Z1749,Z5653,Z1749,Z1749⟩,⟨Z2649,Z6592,Z2649,Z2649⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4648 u109 109) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5173 u20 20) u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1925,Z6000,Z1925,Z1925⟩,⟨(R u121 Z2962 121),Z6950,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4866,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R Z5361 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2149 46),Z6268,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3373,(R Z7444 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z602,(R Z4980 u78 78),Z602,Z602⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5514,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2488,Z6450,Z2488,Z2488⟩,⟨Z3620,(R Z7787 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u43 43),Z5693,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2680,Z6644,Z2680,Z2680⟩,Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4746 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1127,(R Z5206 u90 90),Z1127,Z1127⟩,⟨(R Z1974 u110 110),Z6044,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3071,(R Z7078 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R (R Z4916 u20 20) u78 78) u84 84),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1439,(R (R (R Z5396 u90 90) u109 109) u127 127),Z1439,Z1439⟩,⟨(R (R u107 Z2236 107) u108 108),Z6320,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3443,(R Z7518 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z657,(R (R Z5001 u78 78) u127 127),Z657,Z657⟩,⟨Z1654,(R Z5550 u127 127),Z1654,Z1654⟩,⟨(R u121 Z2542 121),Z6502,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3670⟩,⟨⟨Z882,(R (R Z5095 u20 20) u84 84),Z882,Z882⟩,⟨Z1822,(R Z5762 u109 109),Z1822,Z1822⟩,⟨(R Z2766 u119 119),Z6713,(R Z2766 u119 119),(R Z2766 u119 119)⟩,(R Z4116 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4187 u20 20) u84 84) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R (R Z5130 u20 20) u84 84) u109 109),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1854,(R Z5830 u109 109),Z1854,Z1854⟩,⟨(R u55 Z2837 55),(R Z6841 u28 28),(R u55 Z2837 55),(R u55 Z2837 55)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4793 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R Z5260 u109 109),Z1182,Z1182⟩,⟨(R Z2024 u119 119),Z6114,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u126 Z3208 126),(R Z7154 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4941 u78 78) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u126 Z1541 126),Z5443,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6378,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3524,(R (R Z7648 u28 28) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5034 u78 78) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,(R Z5625 u109 109),Z1724,Z1724⟩,⟨Z2610,(R (R Z6554 u28 28) u108 108),Z2610,Z2610⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4467 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1064,(R (R Z5150 u20 20) u84 84),Z1064,Z1064⟩,⟨Z1894,Z5974,Z1894,Z1894⟩,⟨(R u121 Z2950 121),Z6896,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4828,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),(R Z5334 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2082 u120 120),Z6160,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3333,(R (R Z7358 u28 28) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u75 Z573 75),(R Z4964 u78 78),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1581,(R (R Z5487 u109 109) u127 127),Z1581,Z1581⟩,⟨(R u107 Z2432 107),Z6420,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3579,(R Z7739 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z783,(R (R Z5059 u20 20) u84 84),Z783,Z783⟩,⟨Z1754,Z5665,Z1754,Z1754⟩,⟨(R Z2661 u119 119),Z6604,(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3866⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4707 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1108,(R (R Z5178 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1951,Z6008,Z1951,Z1951⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6982 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4894,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u75 Z1370 75),(R (R Z5372 u90 90) u127 127),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2171,Z6284,Z2171,Z2171⟩,⟨Z3384,Z7458,Z3384,Z3384⟩⟩,⟨⟨Z609,(R Z4986 u78 78),Z609,Z609⟩,⟨Z1635,(R Z5520 u127 127),Z1635,Z1635⟩,⟨(R (R Z2502 u108 108) u110 110),Z6462,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3637⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u43 43),(R Z5701 u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2706,Z6656,Z2706,Z2706⟩,(R (R Z4057 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4751 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5214 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),Z6056,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7091 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4921 u78 78) u90 90),Z440,Z440⟩,⟨(R Z1445 u84 84),Z5418,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2256,Z6330,Z2256,Z2256⟩,⟨Z3469,(R Z7529 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u46 Z665 46),(R Z5006 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1658,(R (R Z5565 u109 109) u127 127),Z1658,Z1658⟩,⟨(R u121 Z2550 121),Z6510,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3696⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5102 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1827,(R (R Z5767 u109 109) u127 127),Z1827,Z1827⟩,⟨(R Z2771 u119 119),Z6739,(R Z2771 u119 119),(R Z2771 u119 119)⟩,(R (R Z4132 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4149 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5111 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1833,(R Z5778 u127 127),Z1833,Z1833⟩,⟨(R u126 Z2816 126),Z6807,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z269,(R (R Z4764 u20 20) u84 84),Z269,Z269⟩,⟨(R u55 (R u7 Z1145 7) 55),(R Z5227 u109 109),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R u7 Z1992 7),Z6072,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3123 u108 108),(R Z7114 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z453,(R Z4926 u78 78),Z453,Z453⟩,⟨(R (R Z1470 u30 30) u61 61),Z5425,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2261,Z6342,Z2261,Z2261⟩,⟨Z3491,Z7583,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5013 u78 78) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R Z5583 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6520 u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4248,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z5136 u20 20) u84 84),Z1023,Z1023⟩,⟨(R Z1865 u108 108),Z5864,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 (R u55 Z2884 55) 56),Z6885,(R u56 (R u55 Z2884 55) 56),(R u56 (R u55 Z2884 55) 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4800,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,(R Z5276 u127 127),Z1222,Z1222⟩,⟨Z2058,Z6128,Z2058,Z2058⟩,⟨(R u126 Z3303 126),(R Z7297 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R (R Z4947 u78 78) u90 90),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨Z1557,(R Z5456 u109 109),Z1557,Z1557⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6392,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3547,(R Z7692 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z759,(R Z5042 u78 78),Z759,Z759⟩,⟨Z1736,(R (R Z5631 u109 109) u127 127),Z1736,Z1736⟩,⟨(R u55 Z2620 55),Z6572,(R u55 Z2620 55),(R u55 Z2620 55)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4576,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1075,(R (R (R Z5156 u20 20) u84 84) u127 127),Z1075,Z1075⟩,⟨(R Z1918 u109 109),Z5986,(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨(R u121 Z2955 121),(R Z6922 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4847,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),(R Z5350 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),Z6244,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3351,(R Z7384 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u75 Z580 75),(R Z4969 u78 78),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R Z1601 u127 127),(R Z5502 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u46 Z2458 46),Z6430,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3609,(R (R Z7755 u28 28) u108 108),Z3609,Z3609⟩⟩,⟨⟨Z803,(R (R (R Z5065 u20 20) u84 84) u109 109),Z803,Z803⟩,⟨Z1759,(R Z5681 u109 109),Z1759,Z1759⟩,⟨Z2666,Z6622,Z2666,Z2666⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z4736 u78 78),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1116,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1116,Z1116⟩,⟨Z1960,Z6018,Z1960,Z1960⟩,⟨(R u57 Z3031 57),Z7056,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4908 u20 20) u78 78) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u75 Z1379 75),(R Z5378 u90 90),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u107 Z2226 107),Z6300,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3412,(R Z7491 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z625,(R Z4992 u78 78),Z625,Z625⟩,⟨Z1642,Z5537,Z1642,Z1642⟩,⟨(R u57 Z2509 57),Z6476,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1805 107),Z5713,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6678,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4075 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4164 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5119 u20 20) u84 84) u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1837,(R Z5788 u127 127),Z1837,Z1837⟩,⟨(R u56 (R u55 Z2828 55) 56),Z6830,(R u56 (R u55 Z2828 55) 56),(R u56 (R u55 Z2828 55) 56)⟩⟩,⟨⟨Z292,Z4777,Z292,Z292⟩,⟨(R u71 Z1158 71),Z5242,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u55 (R u7 Z1997 7) 55),Z6080,(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u126 Z3197 126),(R Z7129 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z464,(R Z4933 u78 78),Z464,Z464⟩,⟨Z1495,Z5433,Z1495,Z1495⟩,⟨(R Z2267 u43 43),Z6358,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3501,(R Z7590 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z725 7),(R Z5017 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),(R Z5597 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2589,(R Z6536 u28 28),Z2589,Z2589⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4340 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1047,(R (R Z5141 u20 20) u84 84),Z1047,Z1047⟩,⟨(R Z1870 u108 108),Z5954,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z6889,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4809,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1232 u120 120),(R Z5314 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2071,Z6138,Z2071,Z2071⟩,⟨Z3319,(R Z7322 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z4953 u78 78),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1568,Z5469,Z1568,Z1568⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6406,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3564,(R Z7701 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z772,(R Z5049 u78 78),Z772,Z772⟩,⟨Z1741,Z5643,Z1741,Z1741⟩,⟨Z2643,Z6584,Z2643,Z2643⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4636 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R (R (R Z5168 u20 20) u84 84) u109 109),Z1082,Z1082⟩,⟨(R Z1922 u109 109),Z5994,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u121 Z2959 121),(R Z6936 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4862,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5356 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2136,(R Z6256 u28 28),Z2136,Z2136⟩,⟨Z3357,(R Z7430 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z589,(R Z4977 u78 78),Z589,Z589⟩,⟨(R Z1605 u127 127),Z5510,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u46 Z2467 46),Z6440,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3615,(R Z7772 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z5069 u20 20) u84 84),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1763,Z5688,Z1763,Z1763⟩,⟨(R u56 Z2672 56),(R Z6638 u108 108),(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z4741 u78 78),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1124,(R Z5196 u90 90),Z1124,Z1124⟩,⟨Z1969,Z6030,Z1969,Z1969⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7070,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4913 u20 20) u78 78) u84 84) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1426,(R (R Z5391 u90 90) u109 109),Z1426,Z1426⟩,⟨(R u107 (R u75 Z2233 75) 107),(R Z6310 u28 28),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨Z3420,Z7514,Z3420,Z3420⟩⟩,⟨⟨Z653,(R Z4997 u78 78),Z653,Z653⟩,⟨Z1650,Z5545,Z1650,Z1650⟩,⟨(R u121 Z2535 121),(R Z6494 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩,⟨⟨Z864,(R (R Z5091 u20 20) u84 84),Z864,Z864⟩,⟨Z1819,Z5732,Z1819,Z1819⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6692 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4092 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4172 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z956,(R (R (R Z5126 u20 20) u84 84) u127 127),Z956,Z956⟩,⟨Z1848,(R Z5823 u109 109),Z1848,Z1848⟩,⟨(R u56 (R u55 Z2833 55) 56),(R Z6835 u108 108),(R u56 (R u55 Z2833 55) 56),(R u56 (R u55 Z2833 55) 56)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4786 u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1169 71),Z5248,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),Z6094,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3203 126),(R Z7135 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4938 u78 78) u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1499,Z5439,Z1499,Z1499⟩,⟨(R u46 Z2302 46),Z6370,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3517,(R Z7594 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5030 u78 78) u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z5613,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2605,(R Z6548 u28 28),Z2605,Z2605⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4437 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,(R (R Z5146 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1879,Z5968,Z1879,Z1879⟩,⟨(R u57 Z2947 57),Z6893,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4818 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R Z5328 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2079 u120 120),Z6150,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3326,(R Z7349 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z561,(R (R Z4958 u78 78) u109 109),Z561,Z561⟩,⟨Z1578,(R Z5482 u109 109),Z1578,Z1578⟩,⟨Z2425,Z6414,Z2425,Z2425⟩,⟨Z3572,(R Z7734 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z779,(R (R Z5056 u78 78) u127 127),Z779,Z779⟩,⟨Z1750,(R Z5655 u109 109),Z1750,Z1750⟩,⟨Z2655,Z6594,Z2655,Z2655⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4652,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R (R Z5174 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1928,Z6002,Z1928,Z1928⟩,⟨(R u121 Z2963 121),(R Z6961 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4867 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R Z5362 u90 90) u127 127),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2151,Z6272,Z2151,Z2151⟩,⟨Z3375,(R (R Z7449 u28 28) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z603,(R Z4981 u78 78),Z603,Z603⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5515,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z6452,Z2489,Z2489⟩,⟨Z3632,Z7788,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z5696,Z1788,Z1788⟩,⟨(R u56 Z2683 56),Z6646,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R (R (R Z4049 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4747 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1128,Z5208,Z1128,Z1128⟩,⟨(R Z1975 u110 110),Z6046,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7083,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R (R Z4917 u20 20) u78 78) u84 84),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5401 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2253,Z6322,Z2253,Z2253⟩,⟨Z3445,Z7520,Z3445,Z3445⟩⟩,⟨⟨(R u46 Z659 46),(R Z5002 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1655,(R Z5559 u109 109),Z1655,Z1655⟩,⟨(R u121 Z2544 121),Z6504,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3689⟩,⟨⟨(R Z887 u20 20),(R (R Z5096 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1823,(R Z5763 u109 109),Z1823,Z1823⟩,⟨(R Z2767 u119 119),(R Z6727 u108 108),(R Z2767 u119 119),(R Z2767 u119 119)⟩,(R (R Z4120 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4188 u20 20) u84 84) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5131 u20 20) u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1856,(R (R Z5831 u109 109) u127 127),Z1856,Z1856⟩,⟨(R u55 Z2838 55),(R Z6843 u28 28),(R u55 Z2838 55),(R u55 Z2838 55)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4794 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1196,(R Z5269 u109 109),Z1196,Z1196⟩,⟨Z2030,Z6116,Z2030,Z2030⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7158,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4942 u78 78) u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5446 u109 109),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6380,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3525,(R Z7656 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R (R Z5035 u78 78) u109 109) u127 127),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1726,(R Z5626 u109 109),Z1726,Z1726⟩,⟨Z2611,(R (R Z6556 u28 28) u108 108),Z2611,Z2611⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4473,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1070,(R (R Z5151 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1895,Z5976,Z1895,Z1895⟩,⟨(R u121 Z2951 121),(R Z6897 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4837 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R Z5338 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z6162,Z2083,Z2083⟩,⟨Z3335,Z7364,Z3335,Z3335⟩⟩,⟨⟨(R u75 Z574 75),(R (R Z4965 u78 78) u127 127),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1582,(R Z5493 u127 127),Z1582,Z1582⟩,⟨(R u107 Z2434 107),Z6422,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3589,(R (R Z7744 u28 28) u108 108),Z3589,Z3589⟩⟩,⟨⟨Z791,(R (R Z5060 u20 20) u84 84),Z791,Z791⟩,⟨Z1755,Z5666,Z1755,Z1755⟩,⟨(R Z2662 u119 119),Z6610,(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3868⟩⟩,⟨⟨⟨Z163,Z4716,Z163,Z163⟩,⟨Z1110,(R (R Z5181 u20 20) u84 84),Z1110,Z1110⟩,⟨Z1953,Z6010,Z1953,Z1953⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6983,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4904 u20 20) u78 78) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1372,(R (R Z5374 u90 90) u109 109),Z1372,Z1372⟩,⟨(R (R Z2183 u108 108) u110 110),Z6286,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3385,(R Z7464 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z615,(R Z4987 u78 78),Z615,Z615⟩,⟨Z1637,(R Z5524 u109 109),Z1637,Z1637⟩,⟨(R (R Z2503 u108 108) u110 110),Z6464,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3641⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1793 107),(R Z5704 u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2713 u120 120),(R Z6660 u108 108),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R (R Z4060 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),Z5217,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),Z6058,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3118 u108 108),Z7096,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z441,(R Z4922 u78 78),Z441,Z441⟩,⟨(R (R Z1446 u84 84) u90 90),Z5419,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2257,Z6332,Z2257,Z2257⟩,⟨Z3470,(R Z7568 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u46 Z670 46),(R Z5007 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1659,(R Z5571 u127 127),Z1659,Z1659⟩,⟨(R u121 Z2551 121),Z6512,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3703⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5104 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1828,Z5768,Z1828,Z1828⟩,⟨(R u126 Z2803 126),(R Z6744 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4136 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31790 ok31790)
