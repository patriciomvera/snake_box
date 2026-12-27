import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s34046 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 8191264178321450680342) (lf 90117)) (node (lf 2885984291) (lf 1008908577555300376) (lf 2885984291) (lf 2885984291)) (node (lf 15369609413) (lf 1080966172666970164) (lf 15369609413) (lf 15369609413)) (node (lf 9076870067985174806694) (lf 134706147819630) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9740061028098481635332) (lf 136347495137291) (lf 855785095410728998) (lf 9740061028098481635332)) (node (lf 6862972516324592599178) (lf 1008900880973791260) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1827023) (lf 8412580091001303466042) (lf 1827023) (lf 1827023)) (node (lf 2007267) (lf 6125039683181291503624) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 131948911951883) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833297) (lf 117656200593436) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881991) (lf 1026937271729553492) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211535) (lf 7231790286609372577804) (lf 3211535) (lf 3211535))) (node (node (lf 10330573015638421438472) (lf 126452897923174) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 434221) (lf 1026937269984591912) (lf 434221) (lf 434221)) (node (lf 69825364418639) (lf 1103486372243030036) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227975) (lf 8781370836397368541204) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138823) (lf 9328558104) (lf 7969903251635556663322) (lf 1138823)) (node (lf 55528357437477) (lf 1035944469373550616) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503843527) (lf 1035940071326974004) (lf 15503843527) (lf 15503843527)) (node (lf 61030076604459) (lf 1103512765085892696) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 42334217805837) (lf 116557292929064) (lf 7969786166841337839658) (lf 42334217805837)) (node (lf 130304007577771) (lf 7113965596) (lf 130304007577771) (lf 130304007577771)) (node (lf 15101173905) (lf 1080966173606936634) (lf 15101173905) (lf 15101173905)) (node (lf 8121147479) (lf 6272640657369000624136) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 100064618856502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 1117024657037197340) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 9150612004428334268512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3522841) (lf 7010483400919983849484) (lf 3522841) (lf 3522841))) (node (node (lf 2214830093) (lf 116553869918232) (lf 2214830093) (lf 2214830093)) (node (lf 106115691405487) (lf 1080990361923141672) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321437) (lf 1103473178908606496) (lf 15101321437) (lf 15101321437)) (node (lf 3473749) (lf 7969786154746709934100) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409392645) (lf 9060728856) (lf 7969903254934091546656) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 1035953265466703896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829174317131) (lf 1080981565829988404) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826572574799) (lf 6051198663690790535176) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 647199) (lf 9329164328) (lf 7969903263730184568880) (lf 647199)) (node (lf 3154468903) (lf 1026922976333217820) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 8855473088855513284672) (lf 14430134419) (lf 14430134419)) (node (lf 136905708437720) (lf 828759097586614280) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1237015) (lf 105562176995392) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 117653515960360) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 1103469878763061256) (lf 14564384981) (lf 14564384981)) (node (lf 3309863) (lf 7305793435686459179020) (lf 3309863) (lf 3309863))) (node (node (lf 12819112095) (lf 125351036780568) (lf 12819112095) (lf 12819112095)) (node (lf 106115691323553) (lf 94565113954348) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 1103489671851704356) (lf 15504007331) (lf 15504007331)) (node (lf 3514795) (lf 7969687076654419230742) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 116557292929052) (lf 8781442902787499622436) (lf 7231862348606289805445)) (node (lf 3288670247) (lf 116553870016540) (lf 3288670247) (lf 3288670247)) (node (lf 13758980237) (lf 136347495776308) (lf 13758980237) (lf 13758980237)) (node (lf 1080995317645164718) (lf 7010438362724686807048) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695919) (lf 105557411659787) (lf 1071975470918910040) (lf 1695919)) (node (lf 8781505959783715651750) (lf 112157300195356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834406084) (lf 9150666036628746534988) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3350935) (lf 7453376393276635529224) (lf 3350935) (lf 3350935))) (node (node (lf 963857191810515078) (lf 1080981565829988363) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015911276715) (lf 864793387331960872) (lf 105015911276715) (lf 105015911276715)) (node (lf 14966939803) (lf 1103473177566429196) (lf 14966939803) (lf 14966939803)) (node (lf 3522869) (lf 6125012668180596998164) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293657) (lf 117653515960344) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161600707) (lf 9150611975841031946284) (lf 14161600707) (lf 14161600707)) (node (lf 6912794663) (lf 1103489672254357546) (lf 6912794663) (lf 6912794663)) (node (lf 3309935) (lf 7305676347593705472022) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 155659) (lf 3441023) (lf 6272613645666841002010) (lf 155659)) (node (lf 11208532131) (lf 918839882200645656) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 954868679756480564) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121098343) (lf 1103503967247908926) (lf 8121098343) (lf 8121098343))) (node (node (lf 106507) (lf 94560953106443) (lf 972878685722574886) (lf 106507)) (node (lf 837765199679471754) (lf 1080958476085461020) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040714443) (lf 864793391492759610) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 7969714090555602108424) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 136348770959412) (lf 1543675923) (lf 1543675923)) (node (lf 8855301943827497320592) (lf 1117015860944044060) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804250415255) (lf 1117009264277127252) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326223) (lf 8191020978444014092300) (lf 3326223) (lf 3326223))) (node (node (lf 10404224882845128286218) (lf 9329164394) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 35738356244535) (lf 1008923970718318632) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913288357382309134366) (lf 1103503964429336596) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3162443) (lf 7010501419716539875348) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204363) (lf 105562176487448) (lf 6494001599448057430048) (lf 1204363)) (node (lf 125905692565667) (lf 116556688949272) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630405) (lf 963886874261880884) (lf 1630405) (lf 1630405)) (node (lf 1630361895557480490) (lf 5903588682303826657288) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 95117487743109) (lf 123154362794024) (lf 1071957877793341482) (lf 95117487743109)) (node (lf 130304007577741) (lf 837769590141796380) (lf 130304007577741) (lf 130304007577741)) (node (lf 1974417) (lf 7896161332227578953792) (lf 1974417) (lf 1974417)) (node (lf 8523800631) (lf 7305658325498614562824) (lf 8523800631) (lf 8523800631))) (node (node (lf 46731190542357) (lf 1035930177937129530) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 819749693805658152) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882133) (lf 9150621013826612281444) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277083) (lf 6493992581253686394892) (lf 3277083) (lf 3277083))) (node (node (lf 2214846491) (lf 126450682527768) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309487) (lf 1117024657037197352) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305049) (lf 1103486373048336416) (lf 15101305049) (lf 15101305049)) (node (lf 3424599) (lf 909828289731313684) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630683653) (lf 94560953008139) (lf 828753601907441700) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1080990361923141656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893214411) (lf 123152416636980) (lf 13893214411) (lf 13893214411)) (node (lf 69826438324303) (lf 7010429355525432049672) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187975) (lf 837764098019508268) (lf 891817192172601406) (lf 1187975)) (node (lf 7449468967) (lf 1116994970222805020) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369429) (lf 7896161338824648720460) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007277) (lf 8191147077034557440008) (lf 2007277) (lf 2007277))) (node (node (lf 47830836387863) (lf 963886877550231636) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 7113965608) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272277) (lf 134702523547656) (lf 15101272277) (lf 15101272277)) (node (lf 3244331) (lf 7969903243938975268876) (lf 3244331) (lf 3244331))) (node (node (lf 14966579355) (lf 94561490010136) (lf 14966579355) (lf 14966579355)) (node (lf 106115624272032) (lf 8412535047308448284716) (lf 106115624272032) (lf 106115624272032)) (node (lf 6778560549) (lf 1103503965503078436) (lf 6778560549) (lf 6778560549)) (node (lf 3457381) (lf 8191075027137100775446) (lf 3457381) (lf 3457381)))) (node (node (node (lf 319495) (lf 117653515763723) (lf 7453376408669798318116) (lf 319495)) (node (lf 2751766537) (lf 126450682626076) (lf 2751766537) (lf 2751766537)) (node (lf 13758931085) (lf 136347898544180) (lf 13758931085) (lf 13758931085)) (node (lf 202317723713584) (lf 7969669054559328321544) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 2214731789) (lf 116553870114827) (lf 8781623064364780814404) (lf 2214731789)) (node (lf 62125695672361) (lf 1008922871206674460) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002018649834291348) (lf 8486466160781729382484) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178761) (lf 7969903241739952013320) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768341) (lf 1035951068658057312) (lf 18143619768341) (lf 18143619768341)) (node (lf 104466155454634) (lf 1008911876090232872) (lf 104466155454634) (lf 104466155454634)) (node (lf 122060556288154) (lf 1103486371706159116) (lf 122060556288154) (lf 122060556288154)) (node (lf 3211583) (lf 7305604288900155785236) (lf 3211583) (lf 3211583))) (node (node (lf 87046201075363972919787536) (lf 7113965592) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8338874188302428700867) (lf 1008906378532012084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 1103486374122078256) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506545) (lf 855785094336987158) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 548883) (lf 136348502523915) (lf 7969714100451206758426) (lf 548883)) (node (lf 11476983971) (lf 1035933474257109016) (lf 11476983971) (lf 11476983971)) (node (lf 56630687883331) (lf 1035933474257109044) (lf 56630687883331) (lf 56630687883331)) (node (lf 7584129065) (lf 1103503967650562116) (lf 7584129065) (lf 7584129065))) (node (node (lf 1155211) (lf 9328558120) (lf 7969885243834116915238) (lf 1155211)) (node (lf 3020251173) (lf 102258474123292) (lf 3020251173) (lf 3020251173)) (node (lf 1695949) (lf 8412724206189379584058) (lf 1695949) (lf 1695949)) (node (lf 1728691) (lf 6493992579054663139336) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 954863185621057590) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 1080989262411497500) (lf 12550856883) (lf 12550856883)) (node (lf 135804653068487) (lf 9150593984532266614870) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162391) (lf 6125012663782550487052) (lf 3162391) (lf 3162391))) (node (node (lf 12550660251) (lf 136348771008632) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956063) (lf 1026943867054456872) (lf 69823350956063) (lf 69823350956063)) (node (lf 14967038159) (lf 1103473178237517846) (lf 14967038159) (lf 14967038159)) (node (lf 3342667) (lf 6494001592850987663380) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597587) (lf 123154362794008) (lf 7305703374689027883040) (lf 1597587)) (node (lf 1026915284114751620) (lf 117654858416152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630345) (lf 116555346772020) (lf 1630345) (lf 1630345)) (node (lf 16175177901) (lf 828739306377019400) (lf 16175177901) (lf 16175177901))) (node (node (lf 918813498284261508) (lf 126453166161960) (lf 8781541985277836836906) (lf 918813498284261508)) (node (lf 1062946280693907596) (lf 1035927976698888220) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839167571) (lf 8265105220901695832128) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 8781397851398063046664) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980732527781374738436) (lf 1116994971498381370) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 1026915279751708712) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882073) (lf 9150666050922397696102) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211553) (lf 7305658327697637818380) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 8455946264) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299327646) (lf 837764092583641132) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1013431976714764448) (lf 1103500666699710496) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3342681) (lf 7969849205141493235732) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11074084997) (lf 9328558108) (lf 6494019616045590200356) (lf 11074084997)) (node (lf 1035923583015338118) (lf 131949851967512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 125351439925300) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361578709332299202606) (lf 8191020976244990836744) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1302667) (lf 1026915279751708683) (lf 1071961177267748926) (lf 1302667)) (node (lf 12819243183) (lf 963875879145439260) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522515988) (lf 8855401037858544992332) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 69826438225983) (lf 891813890416492552) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517546404981246148614) (lf 1035944471588290644) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12886417590) (lf 837769590141796392) (lf 12886417590) (lf 12886417590)) (node (lf 1117015867454570708) (lf 1103492968507588616) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3178801) (lf 6051207677487115059220) (lf 3178801) (lf 3178801))) (node (node (lf 8191210140627843104918) (lf 1026915279751708696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4765294659) (lf 8412670155297269645356) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820260004) (lf 134702523793446) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359083) (lf 7305649325995941199894) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1368199) (lf 126452897726492) (lf 8191327236412815376420) (lf 1368199)) (node (lf 58827831894059) (lf 8456044572) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 8412580088802280210486) (lf 5302214727) (lf 5302214727)) (node (lf 16175177905) (lf 6051225685288554807304) (lf 16175177905) (lf 16175177905))) (node (node (lf 3288604689) (lf 123154362794036) (lf 8191327255104513048646) (lf 3288604689)) (node (lf 91880723694654925561987088) (lf 1080980466318344220) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106488855) (lf 8486511196778003169364) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293449) (lf 5682263784414951669772) (lf 3293449) (lf 3293449))) (node (node (lf 48930482233367) (lf 1080989264223535204) (lf 48930482233367) (lf 48930482233367)) (node (lf 855786745484361882) (lf 1080969471201902632) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810645) (lf 1103500665357533196) (lf 1810645) (lf 1810645)) (node (lf 3350935) (lf 6125039689778361270292) (lf 3350935) (lf 3350935))) (node (node (lf 105563922088080) (lf 837769590141796376) (lf 105563922088080) (lf 105563922088080)) (node (lf 11953940561512599404548) (lf 1080963973643681844) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 135805726941351) (lf 1103500667773452336) (lf 135805726941351) (lf 135805726941351)) (node (lf 3252619) (lf 1071957876451164182) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 9060024344) (lf 972878684917268506) (lf 1138821)) (node (lf 15235113123) (lf 963882476215304216) (lf 15235113123) (lf 15235113123)) (node (lf 12027736550504384708614) (lf 105561572507700) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621361843396968488) (lf 1103512763877933126) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 1155085) (lf 102263909990440) (lf 8781559997477323096102) (lf 1155085)) (node (lf 3288702989) (lf 117653515960348) (lf 3288702989) (lf 3288702989)) (node (lf 1843405) (lf 8855473085556978401338) (lf 1843405) (lf 1843405)) (node (lf 2007253) (lf 7453223270889304653832) (lf 2007253) (lf 2007253))) (node (node (lf 12013723795) (lf 1035927979182309430) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 1080990361923141660) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 9150666042126304673878) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293463) (lf 7305604284502109274124) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236557) (lf 100059182235672) (lf 18143888236557) (lf 18143888236557)) (node (lf 96114251527134608856825886) (lf 1080989262411497512) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690018337) (lf 1103500666028621846) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490125) (lf 8191102047635353419796) (lf 3490125) (lf 3490125)))) (node (node (node (lf 872488965) (lf 131950455947288) (lf 1071957877122252832) (lf 872488965)) (node (lf 1368103) (lf 1035951066443415576) (lf 1368103) (lf 1368103)) (node (lf 14564237449) (lf 1008923970718318644) (lf 14564237449) (lf 14564237449)) (node (lf 1957999) (lf 8190984947447971807240) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 136348502523944) (lf 7453376415266868084784) (lf 385041)) (node (lf 3288719403) (lf 864793387331960860) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 8855446067257749012544) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 7453250292487068925960) (lf 16577650871) (lf 16577650871))) (node (node (lf 14228299922) (lf 1026926277485690944) (lf 14228299922) (lf 14228299922)) (node (lf 105015642841239) (lf 100059182432296) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769369) (lf 1117024657439916144) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162407) (lf 855785093665898508) (lf 3162407) (lf 3162407))) (node (node (lf 6375596055) (lf 105557411561496) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 963864884029063212) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 1103475378200330276) (lf 15504023779) (lf 15504023779)) (node (lf 3375457) (lf 7969903248337021779988) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221601413) (lf 102263909990428) (lf 7010555471708161441828) (lf 13221601413)) (node (lf 26940786663461) (lf 100059182333980) (lf 26940786663461) (lf 26940786663461)) (node (lf 182524098150412) (lf 126450951569460) (lf 182524098150412) (lf 182524098150412)) (node (lf 131957436235982) (lf 6124994647185017716744) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1433735) (lf 1116987274916986924) (lf 999907981276201030) (lf 1433735)) (node (lf 16040452267) (lf 105560230330396) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530389) (lf 8855464088253328293964) (lf 119311307530389) (lf 119311307530389)) (node (lf 3187075) (lf 7453340364479616499720) (lf 3187075) (lf 3187075))) (node (node (lf 118208171532435) (lf 116557293273172) (lf 118208171532435) (lf 118208171532435)) (node (lf 136352328261814) (lf 1026920777309929512) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832787611) (lf 1103463281961631756) (lf 14832787611) (lf 14832787611)) (node (lf 3309873) (lf 7305586274501646270484) (lf 3309873) (lf 3309873))) (node (node (lf 53328528777241) (lf 100059182432280) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 8855401020266358947884) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 1103492970520854566) (lf 1892455) (lf 1892455)) (node (lf 3506539) (lf 7305658333195195957270) (lf 3506539) (lf 3506539)))) (node (node (node (lf 22541666230281) (lf 7113768971) (lf 828759099599880230) (lf 22541666230281)) (node (lf 90068884532267570048622602) (lf 864785690750451740) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 963870384271835190) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 7453178234893030866952) (lf 811059) (lf 811059))) (node (node (lf 1187981) (lf 126450682724363) (lf 8781623067663315697738) (lf 1187981)) (node (lf 132503030849709) (lf 1035945568885194780) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151126) (lf 8486529211176512684116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 6272559594774731063308) (lf 3244301) (lf 3244301))) (node (node (lf 48929945329673) (lf 126452897759334) (lf 48929945329673) (lf 48929945329673)) (node (lf 483357) (lf 1035940071326973992) (lf 483357) (lf 483357)) (node (lf 14832804045) (lf 1103472078591655956) (lf 14832804045) (lf 14832804045)) (node (lf 3227973) (lf 7010483405318030360596) (lf 3227973) (lf 3227973))) (node (node (lf 1008911880453079184) (lf 1080963973643681816) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15369543875) (lf 963872580610506804) (lf 15369543875) (lf 15369543875)) (node (lf 1108016365720846502) (lf 134703463465030) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3449251) (lf 7453376400973216923670) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 8191327228716233981974) (lf 155653)) (node (lf 2886000675) (lf 1035930175722176536) (lf 2886000675) (lf 2886000675)) (node (lf 15369674949) (lf 1116994970222805044) (lf 15369674949) (lf 15369674949)) (node (lf 7584145509) (lf 1103489673596534846) (lf 7584145509) (lf 7584145509))) (node (node (lf 9740061028098951421958) (lf 136348770959388) (lf 882806693175001126) (lf 9740061028098951421958)) (node (lf 783720904639398026) (lf 1026915279751708700) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1958095) (lf 8486367067296275890234) (lf 1958095) (lf 1958095)) (node (lf 2007251) (lf 6493974564656153624584) (lf 2007251) (lf 2007251))) (node (node (lf 1319057) (lf 131950724382772) (lf 1319057) (lf 1319057)) (node (lf 132504104607889) (lf 1026943867054456860) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610110881943) (lf 8855473099850629562452) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244303) (lf 7305577262904345001996) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 126453166358630) (lf 1269787) (lf 1269787)) (node (lf 434205) (lf 1035944469373550632) (lf 434205) (lf 434205)) (node (lf 69825364418591) (lf 1103489670777962516) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260743) (lf 6125057704176870785044) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204359) (lf 100064618266648) (lf 6125057710773940551712) (lf 1204359)) (node (lf 55528894308389) (lf 116555346771992) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503909063) (lf 112157300195380) (lf 15503909063) (lf 15503909063)) (node (lf 1630363545429098570) (lf 5460866824533992112136) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 80999653353768227677749252) (lf 116557561364520) (lf 891813892698193962) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 131948911951900) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174915729) (lf 1116994970625966138) (lf 16174915729) (lf 16174915729)) (node (lf 8121147447) (lf 6494001586253917896712) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 864793392365174842) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 131949851967516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798001593970114710) (lf 9150666047623862812768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162395) (lf 7305631306099873546252) (lf 3162395) (lf 3162395))) (node (node (lf 1946329101) (lf 117653515763736) (lf 1946329101) (lf 1946329101)) (node (lf 106115691405471) (lf 1117019159478976552) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321433) (lf 1103475377931894816) (lf 15101321433) (lf 15101321433)) (node (lf 3490133) (lf 855785094202769428) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483134469) (lf 9060024348) (lf 8191327234213792120864) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 1080989262411497496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175202411205714526218) (lf 1117010363385823284) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 69826572574767) (lf 6124985639985762959368) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 647215) (lf 94567060111404) (lf 8191327243009885143088) (lf 647215)) (node (lf 4228243499) (lf 1035930175722176540) (lf 4228243499) (lf 4228243499)) (node (lf 1728707) (lf 1035933475868033088) (lf 1728707) (lf 1728707)) (node (lf 136905708437688) (lf 7010555456314998652936) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 30238247673875) (lf 1026932871938015243) (lf 30238247673875) (lf 30238247673875)) (node (lf 7010591510958326464662) (lf 123151745187880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272279) (lf 1103472077786349576) (lf 15101272279) (lf 15101272279)) (node (lf 3326247) (lf 7453376395475658784780) (lf 3326247) (lf 3326247))) (node (node (lf 14966595743) (lf 126450682626072) (lf 14966595743) (lf 14966595743)) (node (lf 106115288670369) (lf 1080958476085526572) (lf 106115288670369) (lf 106115288670369)) (node (lf 1035953273856082082) (lf 1103490771363348516) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375461) (lf 8191048005539336503318) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1105927) (lf 116553869918219) (lf 855785095276511268) (lf 1105927)) (node (lf 2751782921) (lf 117653515862044) (lf 2751782921) (lf 2751782921)) (node (lf 112713566560397) (lf 8456585268) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407076245678) (lf 7231799291609604079624) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7600842271574581133446) (lf 105562444922932) (lf 7453376422963449479230) (lf 7600842271574581133446)) (node (lf 1450033) (lf 1117004865827602460) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 1117004866230616140) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3449251) (lf 7969885227341442498568) (lf 3449251) (lf 3449251))) (node (node (lf 963870385950048390) (lf 1117010364392734806) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015911276699) (lf 1035930175722176552) (lf 105015911276699) (lf 105015911276699)) (node (lf 14161633435) (lf 1103475376589717516) (lf 14161633435) (lf 14161633435)) (node (lf 3359031) (lf 6272586620770541846548) (lf 3359031) (lf 3359031))) (node (node (lf 87045020344130017658339344) (lf 123151745187864) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235342531) (lf 1026915281496997932) (lf 15235342531) (lf 15235342531)) (node (lf 61029808365639) (lf 1103490771766001706) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342703) (lf 7969759134248457289750) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 286731) (lf 3473791) (lf 828750302701420570) (lf 286731)) (node (lf 11476967587) (lf 954868679756480536) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 963875879145439284) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584145449) (lf 1103512763341062206) (lf 7584145449) (lf 7584145449))) (node (node (lf 221195) (lf 94567328481320) (lf 999900283486847014) (lf 221195)) (node (lf 1417261) (lf 1116987273641295900) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 8265096210403906191418) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 8191075019440519381000) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 9060728884) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564880016) (lf 123153758814236) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122609976631495) (lf 8412724221582542372950) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195157) (lf 8781316788803793485836) (lf 3195157) (lf 3195157))) (node (node (lf 10404224882845061103626) (lf 1117024657037197323) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356244527) (lf 1026938369496236072) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321431) (lf 1103512760522489876) (lf 15101321431) (lf 15101321431)) (node (lf 3195211) (lf 7305649324896429572116) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335435) (lf 116557292929048) (lf 828753601639006240) (lf 1335435)) (node (lf 125905692565637) (lf 1008923970718318616) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564253893) (lf 1008922871206674484) (lf 14564253893) (lf 14564253893)) (node (lf 13355938164155175485482) (lf 6051162634893771505672) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112711552868493) (lf 123154631229480) (lf 7969876238833885413418) (lf 112711552868493)) (node (lf 130303739076749) (lf 864791188308672540) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079569) (lf 8265096213702441074752) (lf 16175079569) (lf 16175079569)) (node (lf 7986798679) (lf 7453232278088559411208) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801155093) (lf 1035930178205564986) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957911) (lf 837764092583575592) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603545) (lf 1035953267077333092) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293467) (lf 7969732107153134878732) (lf 3293467) (lf 3293467))) (node (node (lf 2214846487) (lf 7113768984) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309471) (lf 131949851967528) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709890961569) (lf 1103489671583268896) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490135) (lf 972878684514615316) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630814725) (lf 94567328481308) (lf 7305658340891777351716) (lf 4630814725)) (node (lf 127005875298467) (lf 1117019159478976536) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198019) (lf 1080987063388209204) (lf 13893198019) (lf 13893198019)) (node (lf 110621361578709332567834670) (lf 7305577260705321746440) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1302673) (lf 918828887084204043) (lf 909831590682116158) (lf 1302673)) (node (lf 7449600047) (lf 102263037575196) (lf 7449600047) (lf 7449600047)) (node (lf 46734814781461) (lf 8265096220299510841420) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007261) (lf 8781442887394336833544) (lf 2007261) (lf 2007261))) (node (node (lf 47832447000599) (lf 1008922873824018516) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 131948911951912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930389) (lf 1103486371437723656) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260715) (lf 8781623033578455236620) (lf 3260715) (lf 3260715))) (node (node (lf 12819095703) (lf 954857684640038936) (lf 12819095703) (lf 12819095703)) (node (lf 106115624206496) (lf 9150422824656682041388) (lf 106115624206496) (lf 106115624206496)) (node (lf 1603336999258325028) (lf 1103512761596231716) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506533) (lf 6125057705276382412822) (lf 3506533) (lf 3506533)))) (node (node (node (lf 581639) (lf 123154362794012) (lf 7969885242734605287460) (lf 581639)) (node (lf 3288670217) (lf 7113867292) (lf 3288670217) (lf 3288670217)) (node (lf 14832738445) (lf 8412553067204515938358) (lf 14832738445) (lf 14832738445)) (node (lf 16175194349) (lf 8191029983444245594120) (lf 16175194349) (lf 16175194349))) (node (node (lf 3288473613) (lf 116557561364532) (lf 7969903275824812474438) (lf 3288473613)) (node (lf 62125695672337) (lf 1026937269984591900) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761367) (lf 8855401042256591503444) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 8191264170624869285896) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 1117015861950873696) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466155454618) (lf 1026926274868150312) (lf 104466155454618) (lf 104466155454618)) (node (lf 120960373571738) (lf 1103489670241091596) (lf 120960373571738) (lf 120960373571738)) (node (lf 3244351) (lf 7969687075554907602964) (lf 3244351) (lf 3244351))) (node (node (lf 87046201075363972785569808) (lf 131948911951896) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1613893) (lf 1026920777309929524) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 1103489672657010736) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359091) (lf 891813891356016662) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548899) (lf 9059926040) (lf 6493992588950267789338) (lf 548899)) (node (lf 12013854883) (lf 1080969471201902616) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 105560230330420) (lf 56630687948871) (lf 56630687948871)) (node (lf 8120999977) (lf 1103512763743715396) (lf 8120999977) (lf 8120999977))) (node (node (lf 1269899) (lf 100064618266664) (lf 8191246172719034187814) (lf 1269899)) (node (lf 24741897609229) (lf 105557411659804) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843407) (lf 9150593969139103825978) (lf 1843407) (lf 1843407)) (node (lf 1108019663920054450) (lf 828752500516749320) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013707411) (lf 963870384875814966) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 1117018059967332380) (lf 12282388643) (lf 12282388643)) (node (lf 122609976533143) (lf 9150611998930776129622) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211543) (lf 6272586616372495335436) (lf 3211543) (lf 3211543))) (node (node (lf 12550627475) (lf 2684583960) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705591) (lf 1035951066443415592) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967038111) (lf 1103478675795738646) (lf 14967038111) (lf 14967038111)) (node (lf 3375437) (lf 828753600833699860) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597603) (lf 126452897726488) (lf 855785095008075808) (lf 1597603)) (node (lf 125355399856260) (lf 1080981565829988376) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564253833) (lf 1080980466318344244) (lf 14564253833) (lf 14564253833)) (node (lf 15906676941) (lf 7010393326728413020168) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046280383705464964) (lf 9329000488) (lf 7969903260431649685546) (lf 7527046280383705464964)) (node (lf 1062944631225090188) (lf 1080963973643681820) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933443) (lf 9150548936441364922432) (lf 5704933443) (lf 5704933443)) (node (lf 16712130743) (lf 7010528434717234380808) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980840616371656237060) (lf 102263642112058) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 135802102669479) (lf 1035922479140667432) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 1117019159881777254) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244321) (lf 7305676342096147333132) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 94560953106456) (lf 4228112411) (lf 4228112411)) (node (lf 864796144299262110) (lf 864785690750517292) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1859683) (lf 1103503965234642976) (lf 1859683) (lf 1859683)) (node (lf 3244383) (lf 7453376399873705295892) (lf 3244383) (lf 3244383)))) (node (node (node (lf 13221568645) (lf 100064618266652) (lf 7305676355290286866468) (lf 13221568645)) (node (lf 1035927981061849222) (lf 136347898544152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 182524098199620) (lf 1080989262411497524) (lf 182524098199620) (lf 182524098199620)) (node (lf 110621361574202983892762670) (lf 5682272789415183171592) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433739) (lf 94565113888779) (lf 972885284000301124) (lf 1433739)) (node (lf 16040468655) (lf 1008911876090232860) (lf 16040468655) (lf 16040468655)) (node (lf 12544182333624451366932) (lf 9150548943038434689100) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1720444884563640414) (lf 972878683709308936) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 84023517546408279848181766) (lf 1080980466318344203) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 136352328261814) (lf 864791188308672552) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967087315) (lf 1103500665089097736) (lf 14967087315) (lf 14967087315)) (node (lf 3211569) (lf 6124994653782087483412) (lf 3211569) (lf 3211569))) (node (node (lf 1318945) (lf 1035922479140667416) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 8855392013067104190508) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 1103486373450989606) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391851) (lf 7969732112650693017622) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1630343) (lf 126450682527755) (lf 8781623046772594769956) (lf 1630343)) (node (lf 58827831861283) (lf 94561490010140) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989323) (lf 8486367065097252634678) (lf 6375989323) (lf 6375989323)) (node (lf 132507124990128) (lf 6272586614173472079880) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 9731940489) (lf 125353386082356) (lf 8781623065464292442182) (lf 9731940489)) (node (lf 91882494582086001678942224) (lf 1117009263874179100) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 47834326425623) (lf 8855446078252865290324) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326217) (lf 5903624713299868942348) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346057) (lf 1117018061242564708) (lf 48929945346057) (lf 48929945346057)) (node (lf 532539) (lf 1116998268757737512) (lf 532539) (lf 532539)) (node (lf 1810637) (lf 1103512759985618956) (lf 1810637) (lf 1810637)) (node (lf 3547567) (lf 6272613642368306118676) (lf 3547567) (lf 3547567))) (node (node (lf 123156108132496) (lf 864791188308672536) (lf 123156108132496) (lf 123156108132496)) (node (lf 11953940565910645915652) (lf 100064014286900) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143297191) (lf 1103503966308384816) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375481) (lf 7305766419586253045782) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204357) (lf 9328459800) (lf 8191210137324945391642) (lf 1204357)) (node (lf 8338730055520019054755) (lf 963886874261880856) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504854511622) (lf 954875276826345524) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1621361844068073512) (lf 1103500669518282826) (lf 1621361844068073512) (lf 1621361844068073512))) (node (node (lf 24740957921293) (lf 105562176487464) (lf 8191327237512327004198) (lf 24740957921293)) (node (lf 3020201997) (lf 123151745187868) (lf 3020201997) (lf 3020201997)) (node (lf 1974477) (lf 1035930177333149754) (lf 1974477) (lf 1974477)) (node (lf 2023543) (lf 7969732104954111623176) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 100064887128118) (lf 14161207443) (lf 14161207443)) (node (lf 3557072917) (lf 1117019159478976540) (lf 3557072917) (lf 3557072917)) (node (lf 8191327264458147414166) (lf 1080981566769725526) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326231) (lf 7969687071156861091852) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 102258473926680) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251527134608588390430) (lf 1117018059967332392) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 193520556818520) (lf 1103472078994309146) (lf 193520556818520) (lf 193520556818520)) (node (lf 3375445) (lf 7305676346494193844244) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409359877) (lf 131948911722507) (lf 7453376406470775062560) (lf 1409359877)) (node (lf 56627600613411) (lf 1080987063388209176) (lf 56627600613411) (lf 56627600613411)) (node (lf 1777801) (lf 1026938369496236084) (lf 1777801) (lf 1777801)) (node (lf 62129856929895) (lf 5534689829625983565832) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647185) (lf 136348770959400) (lf 7969885249331675054128) (lf 647185)) (node (lf 3288719399) (lf 954865381221548060) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 8486529200181396406336) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 7969759126551875895304) (lf 2039929) (lf 2039929))) (node (node (lf 116558232961156) (lf 1035933476740448320) (lf 116558232961156) (lf 116558232961156)) (node (lf 100617327796375) (lf 102258474123304) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210438565912) (lf 1103458883646619656) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3211559) (lf 891813890684928012) (lf 3211559) (lf 3211559))) (node (node (lf 6375858207) (lf 116553870016536) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 1008900880973856812) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 1103478676735262756) (lf 15369789635) (lf 15369789635)) (node (lf 3408225) (lf 8191327227616722354196) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074183301) (lf 105562176487452) (lf 7305703376888051138596) (lf 11074183301)) (node (lf 22542605918217) (lf 102258474024988) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980293) (lf 1080990361923141684) (lf 13758980293) (lf 13758980293)) (node (lf 131957436235950) (lf 6272568599774962565128) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1695879) (lf 100064618266676) (lf 1071965575314260038) (lf 1695879)) (node (lf 12819226791) (lf 1080969471201902620) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237781) (lf 9150611993433217990732) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195139) (lf 8191210127429340741640) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145171) (lf 1008923973335646294) (lf 118209782145171) (lf 118209782145171)) (node (lf 16644571321) (lf 1035927976698888232) (lf 16644571321) (lf 16644571321)) (node (lf 14832722075) (lf 1103464381473275916) (lf 14832722075) (lf 14832722075)) (node (lf 3391797) (lf 7969669061156398088212) (lf 3391797) (lf 3391797))) (node (node (lf 53328528777233) (lf 102258474123288) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161584323) (lf 8412724198492798189612) (lf 14161584323) (lf 14161584323)) (node (lf 7449927779) (lf 1103500667102363686) (lf 7449927779) (lf 7449927779)) (node (lf 3162479) (lf 7969741119849947774998) (lf 3162479) (lf 3162479)))) (node (node (node (lf 79790579942186610048679940) (lf 131950455947292) (lf 7305703377987562766374) (lf 79790579942186610048679940)) (node (lf 90068884532267569981440010) (lf 918828887084204060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 1026920779055136822) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 7969687068957837836296) (lf 679987) (lf 679987))) (node (node (lf 10805715081) (lf 126453166161972) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607919) (lf 117654858416156) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038939215052822) (lf 1026937270387376212) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3260685) (lf 6493920523659648335884) (lf 3260685) (lf 3260685))) (node (node (lf 48930482233353) (lf 126453166194790) (lf 48930482233353) (lf 48930482233353)) (node (lf 532533) (lf 1117004865827602472) (lf 532533) (lf 532533)) (node (lf 1826911) (lf 1103473178103300116) (lf 1826911) (lf 1826911)) (node (lf 3342661) (lf 7305631310497920057364) (lf 3342661) (lf 3342661))) (node (node (lf 123158188531856) (lf 100064014286872) (lf 123158188531856) (lf 123158188531856)) (node (lf 125907840311491) (lf 1008908577555300404) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071983720075411622) (lf 134703731900490) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3506553) (lf 8191246163922941165590) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 8781623039076013375510) (lf 286725)) (node (lf 3422871587) (lf 1116994970222805016) (lf 3422871587) (lf 3422871587)) (node (lf 14295801989) (lf 102263037575220) (lf 14295801989) (lf 14295801989)) (node (lf 8121016421) (lf 1103490773108179006) (lf 8121016421) (lf 8121016421))) (node (node (lf 79174032212100) (lf 9060728860) (lf 891813892429758502) (lf 79174032212100)) (node (lf 837765199746654346) (lf 1035922479140667420) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13893198023) (lf 864793390150582330) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 828750301493461000) (lf 2007219) (lf 2007219))) (node (node (lf 1450129) (lf 136348502523956) (lf 1450129) (lf 1450129)) (node (lf 864788446912544912) (lf 1035951066443415580) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135804250415303) (lf 9150621005030519259220) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260687) (lf 7453151215494289850380) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 131948912394251) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 368669) (lf 1080980466318344232) (lf 368669) (lf 368669)) (node (lf 12913153249393488019486) (lf 1103490770289606676) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293511) (lf 6493992585651732906004) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335431) (lf 102263641554968) (lf 828752502127362080) (lf 1335431)) (node (lf 55528894341157) (lf 1080980466318344216) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 1117004865827602484) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098538) (lf 5534653800828964536328) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81000833945388945089052676) (lf 117656804573224) (lf 972878685991010346) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 136347495333916) (lf 97318390243469) (lf 97318390243469)) (node (lf 1974497) (lf 8265060184905422045248) (lf 1974497) (lf 1974497)) (node (lf 8523800679) (lf 828753600028393480) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801122323) (lf 1008908580441292858) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512784544503578646) (lf 136347898544156) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 1117015861346893920) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 7969714092754625363980) (lf 3195163) (lf 3195163))) (node (node (lf 10477894764999764770828) (lf 123151744991256) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691372719) (lf 126452293746728) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025179297) (lf 1103478676466827296) (lf 123710025179297) (lf 123710025179297)) (node (lf 3539285) (lf 882806691967041556) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630618117) (lf 9328459804) (lf 8781623044573571514400) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 1117018059967332376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291179273090748661770) (lf 1026943867054456884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 6493920521460625080328) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81605370723245044590002182) (lf 94561490010123) (lf 8781623053369664536624) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 102261695397916) (lf 7449468971) (lf 7449468971)) (node (lf 1728659) (lf 105561572851776) (lf 1728659) (lf 1728659)) (node (lf 1121531563521802424) (lf 7305703361494888349704) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 47830433718291) (lf 1080976068271767563) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076653869361651925158) (lf 125351036878888) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930391) (lf 1103473177297993736) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162411) (lf 7969885229540465754124) (lf 3162411) (lf 3162411))) (node (node (lf 10671579287) (lf 131948911853592) (lf 10671579287) (lf 10671579287)) (node (lf 869299194036617376) (lf 1116987273641361452) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1876069) (lf 1103492970386636836) (lf 1876069) (lf 1876069)) (node (lf 3391845) (lf 828750302432985110) (lf 3391845) (lf 3391845)))) (node (node (node (lf 73735) (lf 116557561364508) (lf 891813892295540772) (lf 73735)) (node (lf 26940786647049) (lf 123151745089564) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793849485) (lf 1117024657037197364) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 7305586267904576503816) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 112159246352436) (lf 7969903271426765963326) (lf 1187857)) (node (lf 35737416605737) (lf 112158642372636) (lf 35737416605737) (lf 35737416605737)) (node (lf 9002984002601856041108) (lf 8265105231896812109908) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3514795) (lf 8191246156226359771144) (lf 3514795) (lf 3514795))) (node (node (lf 963870386419851398) (lf 1117010364661170262) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015911211163) (lf 1116994970222805032) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060556353738) (lf 1103478675124649996) (lf 122060556353738) (lf 122060556353738)) (node (lf 3424567) (lf 828747003763834900) (lf 3424567) (lf 3424567))) (node (node (lf 87046200935750735069642768) (lf 125351036878872) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161633475) (lf 864791188308672564) (lf 14161633475) (lf 14161633475)) (node (lf 56631493189671) (lf 1103500667370799146) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408241) (lf 7305703369191469744150) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548875) (lf 3506559) (lf 7010483408616565243930) (lf 548875)) (node (lf 12013838499) (lf 963875879145439256) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 1008911876090232884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121016361) (lf 1103490773510832196) (lf 8121016361) (lf 8121016361))) (node (node (lf 352267) (lf 9060122664) (lf 1071957877524906022) (lf 352267)) (node (lf 26941055131685) (lf 94566456066076) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 9150539925943575281722) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 6125057697579801018376) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 9329164340) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 1035953265466703900) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 8486511197877514797142) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227925) (lf 7305586270103599759372) (lf 3227925) (lf 3227925))) (node (node (lf 102815008776339) (lf 1117024658312331376) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823350956091) (lf 1035945568885194792) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321423) (lf 1103469879702585366) (lf 15101321423) (lf 15101321423)) (node (lf 3260747) (lf 7969732111551181389844) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597579) (lf 116557561364504) (lf 8191102054232423186464) (lf 1597579)) (node (lf 94569074278532) (lf 1026938369496236056) (lf 94569074278532) (lf 94569074278532)) (node (lf 13356277897) (lf 1026937269984591924) (lf 13356277897) (lf 13356277897)) (node (lf 16175177957) (lf 6124949611188743929864) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552835717) (lf 125353654517800) (lf 7453376411968333201450) (lf 112711552835717)) (node (lf 792728653582860428) (lf 954863182198259740) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069697327248) (lf 9150539929242110165056) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 7986667575) (lf 7969741112153366380552) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 102263910383674) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091751) (lf 864785690750451752) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 9150666049822886068324) (lf 66526963769431) (lf 66526963769431)) (node (lf 3440925) (lf 6494001588452941152268) (lf 3440925) (lf 3440925))) (node (node (lf 4228128799) (lf 131948911755288) (lf 4228128799) (lf 4228128799)) (node (lf 7084410014100092207262) (lf 136347898544168) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101304993) (lf 1103490771094913056) (lf 15101304993) (lf 15101304993)) (node (lf 3178841) (lf 999900282278887444) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9463472261) (lf 9060122652) (lf 7969741127546529169444) (lf 9463472261)) (node (lf 127005875364007) (lf 126452293746712) (lf 127005875364007) (lf 127005875364007)) (node (lf 927853687049044106) (lf 1117015860944044084) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 110620845065368920025317422) (lf 7453151213295266594824) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433745) (lf 954857684640038923) (lf 972881985465417790) (lf 1433745)) (node (lf 11879702699) (lf 918839882200645660) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 9150539935839179931724) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941725) (lf 855785093397463048) (lf 1941725) (lf 1941725))) (node (node (lf 84022336846697872777953286) (lf 1026937272333533268) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 136347495333928) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885013) (lf 1103489669972656136) (lf 16711885013) (lf 16711885013)) (node (lf 3309867) (lf 5682272796012252938260) (lf 3309867) (lf 3309867))) (node (node (lf 14966579351) (lf 963864884028997656) (lf 14966579351) (lf 14966579351)) (node (lf 106115221553312) (lf 8412580083304722071596) (lf 106115221553312) (lf 106115221553312)) (node (lf 130307497435301) (lf 1103475378334548006) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309929) (lf 6493992586751244533782) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122439) (lf 123151744991243) (lf 8781541981979301953572) (lf 1122439)) (node (lf 1400875) (lf 131948911853596) (lf 1400875) (lf 1400875)) (node (lf 15906480269) (lf 8486340043499488362550) (lf 15906480269) (lf 15906480269)) (node (lf 132507192107185) (lf 8781325793804024987656) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2214731785) (lf 117656804573236) (lf 8191264204709729747014) (lf 2214731785)) (node (lf 62126769446953) (lf 1035944469373550620) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232775721031) (lf 9150548947436481200212) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227913) (lf 8191327221019652587528) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346069) (lf 1117015862219309152) (lf 48929945346069) (lf 48929945346069)) (node (lf 104466155389082) (lf 1035933474257109032) (lf 104466155389082) (lf 104466155389082)) (node (lf 122059885199514) (lf 1103490769752735756) (lf 122059885199514) (lf 122059885199514)) (node (lf 3277119) (lf 8781343814799604269076) (lf 3277119) (lf 3277119))) (node (node (lf 123708011454623) (lf 136347495333912) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042086981) (lf 1035927976698888244) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 1103490772168654896) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424627) (lf 972878684648833046) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1879244811) (lf 828753601236353050) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 1116998268757737496) (lf 15235080355) (lf 15235080355)) (node (lf 12027664488512300269574) (lf 1080969471201902644) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121098281) (lf 1103492972668338246) (lf 8121098281) (lf 8121098281))) (node (node (lf 1400971) (lf 100059182333963) (lf 8781541983078813581350) (lf 1400971)) (node (lf 3020251149) (lf 112155286732828) (lf 3020251149) (lf 3020251149)) (node (lf 1974479) (lf 9150611983537613340730) (lf 1974479) (lf 1974479)) (node (lf 2040053) (lf 7010501413119470108680) (lf 2040053) (lf 2040053))) (node (node (lf 14161191059) (lf 1008906381149601846) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 125352782102556) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068439) (lf 1026938371241181270) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227927) (lf 828747003226963980) (lf 3227927) (lf 3227927))) (node (node (lf 837756402512576650) (lf 94560953008152) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705567) (lf 1117015860944044072) (lf 69823216705567) (lf 69823216705567)) (node (lf 1008928926440472734) (lf 134702523662358) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391821) (lf 7010510426915794632724) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7158066364012550996100) (lf 126453166161944) (lf 891813892027105312) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 1117010363385823256) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1777861) (lf 1117009263874179124) (lf 1777861) (lf 1777861)) (node (lf 15906676909) (lf 7305541231908302716936) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891648401546) (lf 131948911853579) (lf 891813893100847152) (lf 918828891648401546)) (node (lf 1062946280693858444) (lf 1116992771199516700) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 8412724209487914467392) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 7231889363602151653384) (lf 16577781975) (lf 16577781975))) (node (node (lf 10000416900) (lf 102263910547514) (lf 10000416900) (lf 10000416900)) (node (lf 135802102669463) (lf 1116987273641295912) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332377) (lf 1117024657037197418) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277089) (lf 7969759128750899150860) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 3489988632) (lf 6375596059) (lf 6375596059)) (node (lf 864796144030826654) (lf 918828887084269612) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181475939) (lf 1103512761327796256) (lf 7181475939) (lf 7181475939)) (node (lf 3277151) (lf 8191246162823429537812) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000375941) (lf 100059182235659) (lf 7969759141945038684196) (lf 10000375941)) (node (lf 1035927981531652230) (lf 94560953106460) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 182524098199564) (lf 1117018059967332404) (lf 182524098199564) (lf 182524098199564)) (node (lf 132507192058063) (lf 5903633718300100444168) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695883) (lf 1080958476085461003) (lf 909835988728627270) (lf 1695883)) (node (lf 11745452199) (lf 1026926274868150300) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 9150593979034708475980) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563640382) (lf 999900281473581064) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84023517546408279781031942) (lf 1117009264881107028) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 954863182198259752) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967087307) (lf 1103503963624030216) (lf 14967087307) (lf 14967087307)) (node (lf 3244337) (lf 6493929535256949604372) (lf 3244337) (lf 3244337))) (node (node (lf 35736342749213) (lf 1080958476085461016) (lf 35736342749213) (lf 35736342749213)) (node (lf 5033746499) (lf 9150539918246993887276) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 1103489671985922086) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3441003) (lf 6494001593950499291158) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122313) (lf 126453166161948) (lf 828755801064947750) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 819749693805658140) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 9150449851752004452406) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 6493947543058389352456) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 125351036878859) (lf 8781650087062056714310) (lf 10805715085)) (node (lf 91882494649641645491159056) (lf 116556688949276) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232641372183) (lf 9150593983432754987092) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 6051198665889813790732) (lf 3178765) (lf 3178765))) (node (node (lf 18143619751945) (lf 125352782102539) (lf 18143619751945) (lf 18143619751945)) (node (lf 483381) (lf 105561572507688) (lf 483381) (lf 483381)) (node (lf 15101305045) (lf 1103464382010146836) (lf 15101305045) (lf 15101305045)) (node (lf 3178821) (lf 6493974571253223391252) (lf 3178821) (lf 3178821))) (node (node (lf 123158188531870) (lf 954863182198259736) (lf 123158188531870) (lf 123158188531870)) (node (lf 11953940565911115702276) (lf 864793387331960884) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 135805189808295) (lf 134702926594110) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408249) (lf 7969849206241004863510) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335429) (lf 94560952975371) (lf 7453376403172240179226) (lf 1335429)) (node (lf 1351717) (lf 1008922871206674456) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 963882476215304244) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621361844068057128) (lf 1103512764146368586) (lf 1621361844068057128) (lf 1621361844068057128))) (node (node (lf 42333143965709) (lf 105562444922920) (lf 8781650069469870669862) (lf 42333143965709)) (node (lf 97318390292645) (lf 125351036878876) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679505) (lf 1116994970223198266) (lf 1679505) (lf 1679505)) (node (lf 8523817079) (lf 8191093033839028895752) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 1116992772206690358) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 136347495776284) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061571222) (lf 8486529217773582450784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3424537) (lf 6272613637970259607564) (lf 3424537) (lf 3424537))) (node (node (lf 18143888187405) (lf 105557411463192) (lf 18143888187405) (lf 18143888187405)) (node (lf 96114251522628260181950494) (lf 125352782102568) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457315872) (lf 134702523695130) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391829) (lf 7969759133148945661972) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483101701) (lf 136348502523928) (lf 8191246169420499304480) (lf 2483101701)) (node (lf 56628003282983) (lf 1117015860944044056) (lf 56628003282983) (lf 56628003282983)) (node (lf 118760544960648) (lf 1035945568885194804) (lf 118760544960648) (lf 118760544960648)) (node (lf 69826572574827) (lf 5682263782215928414216) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 253963) (lf 9060728872) (lf 8191246178216592326704) (lf 253963)) (node (lf 4228259887) (lf 963872580610506780) (lf 4228259887) (lf 4228259887)) (node (lf 1761491) (lf 1026926275271098432) (lf 1761491) (lf 1761491)) (node (lf 206716307161176) (lf 8191120055436793167880) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 116558232961156) (lf 1116998269764829248) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015642742935) (lf 105557411659816) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900403601495457816) (lf 1103463281693196296) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3227943) (lf 972878683977744396) (lf 3227943) (lf 3227943))) (node (node (lf 10805829787) (lf 117653515862040) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389105) (lf 1026915279751774252) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 134702523777060) (lf 15369789603) (lf 15369789603)) (node (lf 3440993) (lf 8781623037976501747732) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221666949) (lf 105557411463179) (lf 7453277329477995986980) (lf 13221666949)) (node (lf 2751782949) (lf 105557411561500) (lf 2751782949) (lf 2751782949)) (node (lf 14832738507) (lf 1117019159478976564) (lf 14832738507) (lf 14832738507)) (node (lf 1080995317645164718) (lf 6493929528659879837704) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433759) (lf 102263909990452) (lf 972888582535184458) (lf 1433759)) (node (lf 16040452263) (lf 1116998268757737500) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 8855473095452583051340) (lf 119311307415701) (lf 119311307415701)) (node (lf 3252619) (lf 8781505937789120135176) (lf 3252619) (lf 3252619))) (node (node (lf 118209782210711) (lf 1035945571099918422) (lf 118209782210711) (lf 118209782210711)) (node (lf 1531963) (lf 1116992771199516712) (lf 1531963) (lf 1531963)) (node (lf 14967005387) (lf 1103469879031496716) (lf 14967005387) (lf 14967005387)) (node (lf 3473717) (lf 8191029990041315360788) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293661) (lf 112155286732824) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 9150593961442522431532) (lf 15235326147) (lf 15235326147)) (node (lf 7449927751) (lf 1103512761730449446) (lf 7449927751) (lf 7449927751)) (node (lf 3244399) (lf 8191102048734865047574) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9739988966106397196292) (lf 131950724382748) (lf 7969786164642314584102) (lf 9739988966106397196292)) (node (lf 102816082665643) (lf 954857684640038940) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695947) (lf 1035927978309894198) (lf 1695947) (lf 1695947)) (node (lf 1666396739890462770) (lf 8191047997842755108872) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456905) (lf 9060565044) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 1080981565829988380) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311441748167) (lf 8855464092651374805076) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293453) (lf 828743704692031500) (lf 3293453) (lf 3293453))) (node (node (lf 10330573015638421454868) (lf 1117019160485757030) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 532525) (lf 963886874261880872) (lf 532525) (lf 532525)) (node (lf 69825498701911) (lf 1103478675661520916) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162439) (lf 7969714097152671875092) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 864793387331960856) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 1026922976333217844) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108012517094375590) (lf 134704671424600) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3187075) (lf 8781541974282720559126) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 6125039693076896153626) (lf 548869)) (node (lf 6644097059) (lf 102263037575192) (lf 6644097059) (lf 6644097059)) (node (lf 15369543813) (lf 918839882200645684) (lf 15369543813) (lf 15369543813)) (node (lf 6913040425) (lf 1103500668712976446) (lf 6913040425) (lf 6913040425))) (node (node (lf 1138699) (lf 8455946251) (lf 909828290939273254) (lf 1138699)) (node (lf 837764100167843978) (lf 94565113888796) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966972619) (lf 9150449853951027707962) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 7305631303900850290696) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 136347495333899) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328720) (lf 1080987063388209180) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441649815) (lf 9150666041026793046100) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293455) (lf 7969660049559096819724) (lf 3293455) (lf 3293455))) (node (node (lf 10404098780955983101962) (lf 136348770959466) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1564735) (lf 1117009263874179112) (lf 1564735) (lf 1564735)) (node (lf 12913288357932668928030) (lf 1103500665894404116) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3342663) (lf 828752501322055700) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597575) (lf 102263909990424) (lf 7969732118148251156512) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 1117009263874179096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 112158642372660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630363545428901930) (lf 5682227753418909384712) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81000834017446539126980612) (lf 117657073008680) (lf 999900283755282474) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 8456142876) (lf 130304007577765) (lf 130304007577765)) (node (lf 1843345) (lf 918839885556187200) (lf 1843345) (lf 1843345)) (node (lf 8523800663) (lf 7010510420318724866056) (lf 8523800663) (lf 8523800663))) (node (node (lf 29139004497941) (lf 1026922978950807610) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512780695877238806) (lf 94561490010152) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348821) (lf 8855473108646722584676) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244315) (lf 6125057699778824273932) (lf 3244315) (lf 3244315))) (node (node (lf 1302559) (lf 125351036682264) (lf 1302559) (lf 1302559)) (node (lf 106115691372703) (lf 131948912394280) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321377) (lf 134702523744288) (lf 15101321377) (lf 15101321377)) (node (lf 3359063) (lf 891813891221798932) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483200005) (lf 94567060045852) (lf 6494001601647080685604) (lf 2483200005)) (node (lf 88859811120685952419553286) (lf 126450951569432) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12175328513094792527882) (lf 1035951066443415604) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 61030076833839) (lf 828743704423596040) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187979) (lf 94567328546860) (lf 882809992917844030) (lf 1187979)) (node (lf 4228243495) (lf 1080966172666970140) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 1116998269160849472) (lf 1744981) (lf 1744981)) (node (lf 136905573990584) (lf 7969786148149640167432) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 30238650343447) (lf 1117004867103031372) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 126450682724392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885015) (lf 1103478674856214536) (lf 16711885015) (lf 16711885015)) (node (lf 3195179) (lf 8781541968785162420236) (lf 3195179) (lf 3195179))) (node (node (lf 12819095707) (lf 136347495235608) (lf 12819095707) (lf 12819095707)) (node (lf 106115624272048) (lf 94566456131628) (lf 106115624272048) (lf 106115624272048)) (node (lf 6778806309) (lf 1103500666968145956) (lf 6778806309) (lf 6778806309)) (node (lf 3424613) (lf 7969714098252183502870) (lf 3424613) (lf 3424613)))) (node (node (node (lf 188423) (lf 117656804573212) (lf 7969849213937586257956) (lf 188423)) (node (lf 3288670245) (lf 125351036780572) (lf 3288670245) (lf 3288670245)) (node (lf 130305886871693) (lf 131949851967540) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584210993) (lf 7453160220494521352200) (lf 7584210993) (lf 7584210993))) (node (node (lf 1140957193) (lf 116557292929076) (lf 8781623061066245931070) (lf 1140957193)) (node (lf 26941055115281) (lf 963886874261880860) (lf 26941055115281) (lf 26941055115281)) (node (lf 9003002017000365523092) (lf 8412679184486756958292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3383707) (lf 8781541966586139164680) (lf 3383707) (lf 3383707))) (node (node (lf 7896026205551422750854) (lf 117656804900950) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 102816351084699) (lf 102263037575208) (lf 102816351084699) (lf 102816351084699)) (node (lf 122060556353690) (lf 134702523580428) (lf 122060556353690) (lf 122060556353690)) (node (lf 3162431) (lf 7010456383720266088468) (lf 3162431) (lf 3162431))) (node (node (lf 87046201075363972919820304) (lf 126450682724376) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235375299) (lf 954863182198259764) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 134702523875376) (lf 61029808136231) (lf 61029808136231)) (node (lf 3482023) (lf 7969786155846221561878) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 9328361479) (lf 7305631313796454940698) (lf 286739)) (node (lf 15235063971) (lf 1026926274868150296) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 1026926274868150324) (lf 1630279) (lf 1630279)) (node (lf 8121098341) (lf 1103500669115629636) (lf 8121098341) (lf 8121098341))) (node (node (lf 614411) (lf 3489988619) (lf 7453376409769309945894) (lf 614411)) (node (lf 26941055131661) (lf 100059182432284) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 9150548933142830039098) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 6272631650169745866760) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 864791193073483830) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 125351439925276) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 8855446079352376918102) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326229) (lf 7969669056758351577100) (lf 3326229) (lf 3326229))) (node (node (lf 10671579283) (lf 136348502573176) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956087) (lf 1117010363385823272) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025162959) (lf 1103472078725873686) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293515) (lf 6272640663966070390804) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335443) (lf 117656804573208) (lf 7305676353091263610912) (lf 1335443)) (node (lf 125355869642914) (lf 1035945568885194776) (lf 125355869642914) (lf 125355869642914)) (node (lf 1777863) (lf 1035944469373550644) (lf 1777863) (lf 1777863)) (node (lf 16175177933) (lf 6493884492663606050824) (lf 16175177933) (lf 16175177933))) (node (node (lf 774698310208405636) (lf 126452897726504) (lf 7969885246033140170794) (lf 774698310208405636)) (node (lf 1062946280693907620) (lf 1026920777309929500) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 954868682575216704) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 8191102041038283653128) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122309) (lf 1116994971229945914) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015777091735) (lf 1008900880973791272) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348761) (lf 1117019159479009382) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178785) (lf 828753600296828940) (lf 3178785) (lf 3178785))) (node (node (lf 6375612447) (lf 136347495137304) (lf 6375612447) (lf 6375612447)) (node (lf 864796144299327662) (lf 819749693805723692) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101272225) (lf 1103492970118201376) (lf 15101272225) (lf 15101272225)) (node (lf 3277145) (lf 1071957876316946452) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000343173) (lf 3489890315) (lf 8781397866791225835556) (lf 10000343173)) (node (lf 819750800901554310) (lf 1117024657037197336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679437) (lf 1035953265466703924) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332567638062) (lf 7969660047360073564168) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695889) (lf 963864884028997643) (lf 999903583229689918) (lf 1695889)) (node (lf 11879702695) (lf 954868679756480540) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522516036) (lf 8265105227498765598796) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16376496348) (lf 882806691161735176) (lf 16376496348) (lf 16376496348))) (node (node (lf 84023517438318590189256710) (lf 1026937272601968724) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136902151184567) (lf 8456142888) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711950553) (lf 1103490769484300296) (lf 16711950553) (lf 16711950553)) (node (lf 3326251) (lf 5903633724897170210836) (lf 3326251) (lf 3326251))) (node (node (lf 14966841503) (lf 1008900880973791256) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 8265096202707324796972) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260036) (lf 1103478676869480486) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342697) (lf 828752501456273430) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1237127) (lf 125353386082332) (lf 7969903257133114802212) (lf 1237127)) (node (lf 58827831877675) (lf 136347495235612) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 9150422830154240180278) (lf 1695823) (lf 1695823)) (node (lf 16175194289) (lf 5903651732698609958920) (lf 16175194289) (lf 16175194289))) (node (node (lf 3288473609) (lf 117653515960331) (lf 8781560015069509140550) (lf 3288473609)) (node (lf 62125695639569) (lf 116555346771996) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232775720983) (lf 8412724220483030745172) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260681) (lf 5534689831825006821388) (lf 3260681) (lf 3260681))) (node (node (lf 18143619768329) (lf 1080989262411497483) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816283967642) (lf 105560230330408) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843421) (lf 1103492968776024076) (lf 1843421) (lf 1843421)) (node (lf 3309887) (lf 6051252713483388846100) (lf 3309887) (lf 3309887))) (node (node (lf 123708011454609) (lf 8456142872) (lf 123708011454609) (lf 123708011454609)) (node (lf 11953868503918561476612) (lf 100062672109620) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805726941383) (lf 1103492971191943216) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506547) (lf 999900282413105174) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1106053) (lf 9328361496) (lf 7969759136447480545306) (lf 1106053)) (node (lf 12013887651) (lf 105561572507672) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 1116998268757737524) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621357445350457384) (lf 1103500669249847366) (lf 1621357445350457384) (lf 1621357445350457384))) (node (node (lf 1663115) (lf 100064886702120) (lf 7969903258232626429990) (lf 1663115)) (node (lf 26941055082509) (lf 116553870114844) (lf 26941055082509) (lf 26941055082509)) (node (lf 16175079631) (lf 1026922978078392378) (lf 16175079631) (lf 16175079631)) (node (lf 2007269) (lf 7305649318299359805448) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 1035927978913873974) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 126450951569436) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 1035945570495938646) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277079) (lf 7010456379322219577356) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 3489890328) (lf 18143888236565) (lf 18143888236565)) (node (lf 96111964126363120197550110) (lf 1035953265466703912) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 1103489670912180246) (lf 1843297) (lf 1843297)) (node (lf 3457357) (lf 7969741118750436147220) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1089541) (lf 9060565016) (lf 972878685319921696) (lf 1089541)) (node (lf 125355869642884) (lf 1026943867054456856) (lf 125355869642884) (lf 125355869642884)) (node (lf 1613961) (lf 116556688949300) (lf 1613961) (lf 1613961)) (node (lf 15906480301) (lf 7453115184498247565320) (lf 15906480301) (lf 15906480301))) (node (node (lf 253969) (lf 131950724382760) (lf 972878686393663536) (lf 253969)) (node (lf 1433647) (lf 100064014286876) (lf 1433647) (lf 1433647)) (node (lf 1745107) (lf 8486511185782886891584) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 7305676339897124077576) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558232961156) (lf 963875882433953856) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015642841255) (lf 94566456066088) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865689) (lf 136347898544234) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195173) (lf 7969786150348663422988) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 102258474024984) (lf 4228112407) (lf 4228112407)) (node (lf 860289795624386718) (lf 954857684640104492) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181492323) (lf 1103473179177041956) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 8781541973183208931348) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 102263641554972) (lf 828759099465662500) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 3489988636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495237412451287052) (lf 125352782102580) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192058031) (lf 6051207670890045292552) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302663) (lf 1116987273641295883) (lf 972886383511928902) (lf 1302663)) (node (lf 12819226795) (lf 1035933474257109020) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522401300) (lf 8486529206778466173004) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1720444884563509310) (lf 1071957875511640072) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 100615985488019) (lf 1117009265149542484) (lf 100615985488019) (lf 100615985488019)) (node (lf 16644513974) (lf 1008906378532012072) (lf 16644513974) (lf 16644513974)) (node (lf 14832787659) (lf 1103512759717183496) (lf 14832787659) (lf 14832787659)) (node (lf 3260721) (lf 828744804740546580) (lf 3260721) (lf 3260721))) (node (node (lf 35736342732825) (lf 1116987273641295896) (lf 35736342732825) (lf 35736342732825)) (node (lf 13356277955) (lf 8486466138791496826924) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820014244) (lf 1103490771497566246) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3457387) (lf 828753600967917590) (lf 3457387) (lf 3457387)))) (node (node (node (lf 22541666164741) (lf 9060565020) (lf 7305676356389798494246) (lf 22541666164741)) (node (lf 90068884478223274941366282) (lf 837764092583575580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 8855401025763917086774) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 7010456377123196321800) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 126452897726516) (lf 8191327257303536304202) (lf 11879456909)) (node (lf 106114751783085) (lf 1026938369496236060) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151174) (lf 1008922873220038740) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195149) (lf 6124985642184786214924) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233365) (lf 125353654730852) (lf 48930482233365) (lf 48930482233365)) (node (lf 483373) (lf 1026932871938015272) (lf 483373) (lf 483373)) (node (lf 15101305037) (lf 1103469879568367636) (lf 15101305037) (lf 15101305037)) (node (lf 3195205) (lf 828750302298767380) (lf 3195205) (lf 3195205))) (node (node (lf 1008911880453079184) (lf 963870381587218456) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14295802051) (lf 954865381221548084) (lf 14295802051) (lf 14295802051)) (node (lf 1108016365720846534) (lf 134703329247300) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424633) (lf 8191210135125922136086) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597573) (lf 9060122648) (lf 8781541976481743814682) (lf 1597573)) (node (lf 29140078370853) (lf 1026937269984591896) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503777987) (lf 1008918473160097844) (lf 15503777987) (lf 15503777987)) (node (lf 61030076801067) (lf 1103503968992739416) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 42333143932933) (lf 112155286634507) (lf 7305703380186586021930) (lf 42333143932933)) (node (lf 97318390292621) (lf 126450682724380) (lf 97318390292621) (lf 97318390292621)) (node (lf 16175079629) (lf 9150666026733141884986) (lf 16175079629) (lf 16175079629)) (node (lf 8121147495) (lf 8781388844198808289288) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 1116992772475125814) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 8456585244) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 8855464099248444571744) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3490073) (lf 828750301761896460) (lf 3490073) (lf 3490073))) (node (node (lf 2214830101) (lf 112155286536216) (lf 2214830101) (lf 2214830101)) (node (lf 106115691405495) (lf 126450951569448) (lf 106115691405495) (lf 106115691405495)) (node (lf 193520556769312) (lf 1103472079396962336) (lf 193520556769312) (lf 193520556769312)) (node (lf 3424597) (lf 828759098391920660) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630585349) (lf 136348770959384) (lf 8781541979780278698016) (lf 4630585349)) (node (lf 56628540153895) (lf 123153758814232) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 117654858416180) (lf 1663051) (lf 1663051)) (node (lf 69826572574823) (lf 5903624711100845686792) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385055) (lf 8456044555) (lf 8781541988576371720240) (lf 385055)) (node (lf 7449485359) (lf 1008908577555300380) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 1026926276613275712) (lf 14430134467) (lf 14430134467)) (node (lf 136905775325369) (lf 8781415865796572561416) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14228299908) (lf 1116998270033264704) (lf 14228299908) (lf 14228299908)) (node (lf 135802505322647) (lf 116553870114856) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509781) (lf 1103464381204840456) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260711) (lf 1071957875780075532) (lf 3260711) (lf 3260711))) (node (node (lf 10805829783) (lf 123151745089560) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389089) (lf 1035922479140732972) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007363) (lf 1103486373316771876) (lf 15504007363) (lf 15504007363)) (node (lf 3490145) (lf 7010456384819777716246) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221798021) (lf 105562444922908) (lf 7969786163542802956324) (lf 13221798021)) (node (lf 26940786663433) (lf 112155286634524) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906480331) (lf 131948912394292) (lf 15906480331) (lf 15906480331)) (node (lf 131957436039342) (lf 828744803935240200) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1695903) (lf 105562176487476) (lf 999917876880851032) (lf 1695903)) (node (lf 16040583343) (lf 105561572507676) (lf 16040583343) (lf 16040583343)) (node (lf 121510330671253) (lf 9150621000632472748108) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 7305793433487435923464) (lf 3318163) (lf 3318163))) (node (node (lf 819742003734659206) (lf 1035945571368353878) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576050203) (lf 100064014286888) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967005339) (lf 1103472078054785036) (lf 14967005339) (lf 14967005339)) (node (lf 3506485) (lf 5903651739295679725588) (lf 3506485) (lf 3506485))) (node (node (lf 53328528744465) (lf 116553870114840) (lf 53328528744465) (lf 53328528744465)) (node (lf 13624729795) (lf 8486529189186280128556) (lf 13624729795) (lf 13624729795)) (node (lf 7449927719) (lf 1103478677137915946) (lf 7449927719) (lf 7449927719)) (node (lf 3285391) (lf 8781397859094644441110) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740061023700435124228) (lf 136348502523932) (lf 8191147093527231856678) (lf 9740061023700435124228)) (node (lf 102815948431523) (lf 963864884028997660) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695943) (lf 1116992771602710582) (lf 1695943) (lf 1695943)) (node (lf 2023669) (lf 6051252706886319079432) (lf 2023669) (lf 2023669))) (node (node (lf 1187977) (lf 9329000500) (lf 1187977) (lf 1187977)) (node (lf 132504104607917) (lf 1117010363385823260) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441748119) (lf 9150611997831264501844) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162383) (lf 7010429357724455305228) (lf 3162383) (lf 3162383))) (node (node (lf 10330573011789929414664) (lf 1117019160754192486) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 532509) (lf 1008922871206674472) (lf 532509) (lf 532509)) (node (lf 69825498701903) (lf 134702523645972) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211591) (lf 8191075026037589147668) (lf 3211591) (lf 3211591))) (node (node (lf 2617548835) (lf 954865381221548056) (lf 2617548835) (lf 2617548835)) (node (lf 14295867589) (lf 102261695397940) (lf 14295867589) (lf 14295867589)) (node (lf 1108016365720617126) (lf 134705074077790) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3219847) (lf 7969903249436533407766) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p34046 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x489c0a652558776078a929c40f0bed49463be86e8a49f1c943bf512980ca44a2380c0c50f161c028f0d1e103d149361ea9228a34b4694062524b858245da924c77f0f171ffc3c55247812a0b3407146ff80ca031437f87fd0dd201fc002921ca48b0c0407151a78da216223c0c0c5234e053a03ec0c50dfe1c0c3fe87f10dd21e0403e80070829490e19e83b697572e845d386451755490603882cf01c5482e16e920aa47f0c848c4523d8642470a91dc49d01c548e6067830aa46f171411852358072029a912c0ef08e24892894c25f05ea44a48bb523381de11dc2f09224a4630b64917c5fd0cc51c2638480c4a45b1b441ce522b80ca05bc0a752298c42111a913c31f049d489613586dd80ca1b72911c4f508ee1b7c20d52218dfe031290fc0c50dfe1ff4374807ea43b08dc1214b51871a2d4290dc16f01da020e0328082a433016c09a521780ca096c01e807aa42b0d7c1cb52138dda1d52908d1710105483e0b780ed04be0aec8c4520d80ca01f2905c5f30cc54826032803f00f9481e1dd82f4a40b069c06580dd0da219441cd866507720c2a8c4c06523621edc3a08241001e00148c451b180ca1bc438c91b0a34b469412352038da20e6a3b6c7df0ed948068d48726a323005406291910db51d363db874c8ef31fc43bc51ff84160ac23c3c7710f0d47f63db872a8dc31b8406251fb841608b28fcc701018947de8e381e2a3eb0ef41a651f3865a0f2a8ccc2092331473e02d91cea3e31aec1ab51ef821e01bc0e5815ea3db019407380a300fa47ae37686f8a3d304340a6427586be09d28f3c35b068d45ae038916aa3cb0b441d951e3811a09d2642c37506f632128f0d1a90e65477e036804f07613376036804f19b91bf63a687b70df9477607b82a506092b161ba8ac4a37f024407b82a5237d26ae4d589e91862288e0948aa0935726ac093812b15dd26ae511812d1355476e167824ea3b3032c06b91aea3af19bc32f46e58dca1e8a8b5c2cf22d544d62ce91350d791fde3fc87f68e0f1c1c06247ab8f561f04406479d90021e728eac6a70afa1b5a8e9c1c7076d45be07a916e90072014401915c8e171c2c3ff86eaa3a3120c07151cf841208b253bc37514ed2f2e1bc8bcaa2f301bc0e591788e8f09dc06291910e8d1d163fe8744a39b0ee417a51cb8406179c12451c98fe21cf28e3c7330ddb1fc437651c582de078a8e1c067018a469c0aa51c1820616bc0fc46f78ffe1bda8b9d17305e5460633e91810f8546fe02b80aea36b02340348203236a09dc39d91bd8ffe1d1a8d2d1a50e79468603491b48e7306a40cc80c5014a1b8637f87fd0de91b7e3c380c50dc21c2236cc7390e821b6436f86e90f0a46828ddc70301891b7606286ff0e061b6436e86e90f0246868d0807ea3731fc43c051b78e821edc3c251b58406090a8d9c3d509ea10728d8c07b000605323a9c0a305e21bdc3ff8752a35f013c04251ad812e11f407151aba34e03128d1d1a3018946a63f88714a34f1c548d2c7f10e05468e382912302991d6636f8758a343001c20b519f8c8a2efa8b7c09122dd1c463fe8710a33b019c01e80ed02de466e03d9171818a45c4374519985b601c4196824e8e531f7c3945185a30a1ce28cbc1b1029946563fe87388e4b1ffc392477d8ffa1df28c9c0c50e4a46463ff8700a31f032c182518d81e602128c5c10f02bd1c5e38b87df0e7d46260a6807b230f1c448c2c7fd0dd1460e3ff870aa30320143f5517f8dbe1d028bec62322f7201c3e9c8010fa545e6197815e846f1d0406286df0e0d08be117801d046d45de1018240a2eb0bc48b9c0c50ea245c63fe86fea2df0154057516d80e20b6c8b5c209049d45a600f803304590ec607d8084875f0ec406e83aea2cf1a641ff857909c1459610982150d25458e11f8fda8d831a542a686c0a2c31e8c35e86e58dca1fea373c6e71005457e0ec859ca2bb1a7436b475b90021d6a373c6e70fe61af28adc0e10b2945663598695069e1b128abc69d0d79455688f8034a2a7167425887bd0f3e13428a8c6a90dad1d8e4028762a29f1e7440087baa29b0e0c541514b8ae61b3a192c14b0649452635886950a8e1b023f6c7ed0cf91e7e3fc879ea28f040c1e6471f8dca1c7a3b2c6950d811b8e3718765064913de27b91458f361e9e40287a6a2870f2c8a0c30305f6038a89fc21905b20a0a89ec6ad0a5e052c27c513b85ae0a0289cc2d5050544de2cd91358fee1fe43de51338d2e173c36684e0a26312c4267512f8a26142c0904cdf80da337607e808499b3043c09a4cd799ae3364301860f19bd3366670860519b9335e66d8cd90c12335a896c135005e08ca895c2f322531ce43fe87508ecf1ff43b35127819e037c0f951258f06448e3ef8716a243035406d8034a23f08341078692a23b01cc36086af0d62109a88dc1bf03e1446624780e29f6b3eec7ae84f11f69445e07d9115837e07ca889c0fb03f701b404241f583f6032c0fa46c78a9e1b1a888c6370d9d443e34a86c6a21b0f0c185452185a6198228dc5210d12146a2d0c5a10d9d442e35185390d791f1640087c4a21318dc2bb86cea20f124c25380e2a20b1b543f99103900a200a880c6a10a621af2687c68d0d1217f42fb82dd049d33ae6758cf30a52343a675c52d0a6633aa87fc6a30d7943f625c84bb006943ee10882d504ad) (ReplayFast.packedGroup 6 0x3f0e02d82329f7f3efc0d88ff69f7f3f0c7df81b920353f0e0db81b303763f0a98fc10303ed3fde0da81b31fed4c7637b877ea63709ac98cc3d5262f105c98ad25100fd4c4e0e1810324b14c4603384f50ffa44940aa530f833a028a986c2bd07760e5a985c69704654c2601f80ef260f09ac03f5305857a0eec383876f072d4c0e0758451008a029a980c03f082e4bfe928920ca5fb013405852fb85a619bc97cc4830cb916462c884bd0ac94bde0e2811703294bd606780cd0cbd4bce0e2815ea5e306dc190814ca5df12f42b7858b0ac94bb608881bd032916ae2d586ce8b5316a436752eb807a01fa974c2d325c94b9e2f485ef0d254b96337830aa2df170c34942a9820245bc02a82a9016204fc926c5790d321b3a1f1c3e307c21a4a8c2d185048547a619091e90e2e090290bc2a9249946de0ff9217230a0902122d1b704894b8e0cc81e2a5c301bc0e580e2a5bf483496ed1eb01494b6e02d8cd8a5b307340af52d7803607ea934c06f24d107de2d381f6a5ab0c441b752d3860a4b46185863105654b3e1d180e2a59b0b440e7925aa597073c88c52c98a8212d48b352c787a21052962c4eb02c14a160e5806f25094b0e0098416a583123c95452bf863e091a19fc33f06721a4a95ec2bb0bbe199c326511985be44628dbd1b7083543e638686f8a1ef43e423d90f6a5770e0405152b9806608ca95bc71704914ad607c92b388d602c2958c7c10e121ba43c3807f000e1052957c6950d9d44ae15d85df0cce44ac12152ad84861cec3a187770f0e1f3c1f984190a521862955c4f502a94aa616f8660a54f133409852a587ae109a951c35d07594a8627585d9084d4a7e2bc86ce846b447c11a529d80fe4a6e8c2924aa5331a541aa529780a207ea94ac31f06a14a4e2f083d1082d4a4623f8426a4bb0efc1a8524d88da02ca91ac2df24671234071522b85be0ed2914c711232d489e0d48197007647da912c0f908d202ca1eec10303e50f6e1ee83db0d25488603d9187232d487602781faa41f1efc2cd475381d6010c14b875286970d2c0b0520782de465a1a5c6b906890d0e1a1868b0695481612391eda36e105a381c0710e05472e23d92048ea702243a951b58112489a8d9c0692439469603491a48e7303a439c51af811e48928d3c2bb246544a615d91288db301ac36c519d8356467213ac08d04e944b615e9206a23b023c9144805811e4932400c47b234d1ffe03591ca8ffb11cc8d947f9811247b23f8c69522391fbe02d912c8fdb01cc92e47eb835648aa3f3c1ab241d1f8e04492348fc30b048da46c78d2a1b1a03fc06500fd01ee032807a81030194040418581160612120c0690481029e04480a684ef023413b41878116061a0c5c08b031510660358418882f01ac20b40a38112028a222c08f088910560358414883b01ac20e441b80d6106a0c4c08b031109160348244849301a4124424380d2090a123c069048d05560338154829f019c0a7415180ce05420a9c06702a50536033814c8887023c22140a58112029213dc08d04f5111e047844684f3023413c47df80de46ba3edc7f90fd91ea63fc87a88e3b1fe438e47c78ff21f1a3cac8010f291c363f8870c8f831ff491047898ffa1f6a3b9c7fd0f111d863b987608e431dcc39047bf8f821efa3d1c7c10f451e663e087988faf1f9c3eb47978fce1e5a3e4c7e70f911b6e40286da8fa320143e847718ee21f8a3e7c7710f9d1ec63b887b08ef71dc43bd47b78f6e1f823e6c7b70f991ed63ef87b48f5f1f7c3d747358fbe1cd200ac7ff00291dde3ff87768e6f1ffc39b467d8fde19f236dc7eb0cf9005636d8014a3ef03b403291f6a51f0d7c0d982c3072d4a3603281a901de05d412f803b032e47da925c0692495465e0868067232d49fe0d4927ea3b701c48ed528b8d5e1b0289fc095227d44e604a9138a277025489d40b3812202ca2e8c6970ba1093e038824e889b025c226425780e2095a129c07104a50946038825084ab01c412a4289812a0a22140c09505010a0e04a8282850b02541424287812a0a1a271c69909c5057e037815e82cb01bc0b2416780de059a058c091016102be04880ae816b024405a416380de058a0b0c06f02c1173e34b85ce8baf1a5c2eb45d38d2e174a2eac6970ba913a634c84e889cb1a6427244e18d321382273c69909cd1b0e34a86c28d8b1a54362419581260652944c6af0ec943ee03890faa50f11b4367528585be4742941c17b03c947de8fb807a9c9b39340cd8e36a50306fc8c5c06f231549fe045810b032e061293ec6330d9d49ee03781bf02bd49e631b82aea4ef0af407883bb05e10ec603781bf076147a60d98069064247a293ac1c30b4a07ca939c5a503e9109e0398426a42b46a43b551fd8b2a12f42b55177a3621dbe3db876e8e7b0b1c03481b3242a1cf48bb4741a3fa1d0239ec73d0fe21daa3c8c7710f211c8e3fe8722a4e3022407582970086028a937c031081949b604981c924b549ae03881bf0662057a934c1bf01c5499e019840ca4cb08241195263841208c2905c48d2415498616c86628e0b122c30040c58e0a03128c6c04d00da463292fc0512225337e0288cdea4bb041423f80e2a4b7041492cc48101c5495e07e8085804a007404252278dc2029a38acaa9071e2ae21d8c15f00360ec2381c065018a019438187f10e2a)) (q (ReplayFast.packedGroup 6 0x1ee2419c07321b120a62928831108220cc9b78823105251141c39150a88b035c06481f3079120a6411883110821494414838f22a320dc8a84833908220c435f8525288a20a41a788230d5220cc3698837a41e2032419c07300e218e42ff88330c8a20daa29c91503c2243aa28c5e11c85513e11f8832a89b3a041308e82a053098c1359028a89701c4036902d04c63a2a412c81f06ea2092a0ad41328295126038806d1ee2098c71f54479c8a098c7c8544586f6207aa21c311069940d6039806f00da3fac768816f2069224e40c88a50296224aa20c25f04b6415aa1fc6350bad50f62dc85fca87701cc0368ed104be42d2a1cc025046545162589437228a44f29fac6372295226e44d88a51152036c06c80d70d861acc44988bd076a16541c793f4a86f04ac9bc543583f650ce00e824ea61b06b49865431857646ca36cc6d9048550be144831106d550b60ff942b8592090aa14c01f004e00b401990fd09c9490e16d9242a84f033c0668662a84b042c0cd8186a8470afc07591baa8434594127541f888a19343db878ea45b06ec165922c9e3b06c408681548fc30efc1b4474f897e0f9c349459185820922177c1b702a90bae2b984490b210b9e047862104060b9c8d982430fc21d0c17587710c990b9e17382770e9e46f43b891f905de1932173c2e905ce3c74326541d8a864e9c883541b89120f9c226541982c20d32a0bd4172832269c0958aeaa833049c0968a1ea82f279454e812918595056409882b025a207aa09d413109a04ac43054138252049c4734f8b9f163e342788f50a8231ae43495291a52210f2a07c54d22cd50360e0939c899719dc26585caa81716e42e754098f321f2aa03c3f9080e00d2937c01b24dd4fd62be90cea30b41d4843862121193d9e8c2807e91934fd47b388c8a80b1e6c3d384f8a80704a49f954018d5e1b0a9ffc14b1fdd4ff606993fb8056093a9fcc0d501a2025c04986890b2a15b29fac37727e94fde33e87a3099d3d967bb8f6503323bf29fac375118d4fb6048809505620ab431a8f209ee715242704f638122025417f8f629ecf0e0446e453f8aea14fc9a64f1d8f6e1c1a789c0951e263c740cc819b1ee53c767898091012a3be40cb8f1c90cb025c049857127d920b64328f67104204b44164f678252049c4754865902e2144095886490b33d9c9f588589ecf0de47b343258d5a0c929f9c4b10a5613429f3d3e712614fc6356814b0a5604a427c914509a14fbe3b087a4a7db12dc2b553df803200ac11653198c2222ea788c0910126401c7b0819d1e21402698582b29ec718c41584f13812202540498f13201206747b1500d88e24c627bcc2b31e43006401582329e2f3c5c9ef8f7903363c82371c6e310113c5e78b900c802b0f5400a53eb86ea21423f1c039241a47ac3f153e986e624fa9f3c37512114f9601480d102bd4f8e491837b11b94f8635886c49ecf0e0c46e4f179ece067478b53df832e066477f4f2583363c929eec2d5042209429edd20927b3461c0a653d7859e4f429eac21704321a4a9e9c08d05721c1a9e8c20904a14f3e2ca80cb0959492623883d5083a492422353cd8b4a16529e5c10509594f2608083c306094f1e2f3841aa78b11342b9936ca787023c23987c0a7830b1c0dd91baa77f143c1f08426a77b05cc0a953bb838e0d940ca53b98d4a1b529dbc101276b070407153b3859a0a0a9d8c2cd276148de1459236a7630a749d7c20b0501200e40187f2a74f01bc9d353ad8b6a172a9d4c3590d6207049d452ffa5fe10529d5cf0702e63bba9d4c1f90a8a0d4436253a780e6146a94ac3bf25294e9602d813aa74717cc12b4185836204340c253a185a20c129cfd1eb01454a9e02492a6a73b025416b80e2a7370b6c1275399899a14ea385c4cd0e1648329cbc109021a3bc2385c70b026111b6367846d26c9005600a86ea8f03019c3c0539580be00d29c9c2010526478a9c8c5bf271f1adc34940ab85fa18dc05582b0a71b0ae4100828d04ed4e2e23c85dd082d4e260e2811702cd46ae0d591ab02a50eb60e3836505ae0eb289dc365227502ce07b80b2a70f0e7c1888368a7074e0c9c2d385169a184462a53858c2a183c5a2538398ca2d2c3098c52a70302c4158537fa6f215f43cd937da2061b4a9bdc52722a54de6258852709a14dce2589372a6ef149c9bac57d23aa16743df880ca6e7149c8ea84d10f3e20229b8c57509c14dbe35986c2a6db12f42b3413f8222065209cc13f003604e29b5c68d0b9d4da625b9166a6cf0b5c1da454b8a964d829b2c0f901654d8e3b286870ba14d862b884b709c54d7e258879d099d4d7625b84e6a6b715bc9acc6970d9d4d5e16e8662a6ab1ae429153538d720d1a9a8c40309d14d3e3cf84cea69b12d4271534b8c7a189a3c9c7d10f2544ce2019132a69316f401a5347896e15c4270534585ae0eca9a1c7f50d7919d63dd87bd0f3a1fdc26886750d794d062de85bb00694cfe25b8564a48b0be4922533d8cfe1b3a99dc10103e123e617f83ca90e721cc1c188f8a6730b6499bc20b05054cd6047808d26554cce3fb87d4a663074c1e5532f8fee1af2996c4810956038a995c5b50c51474e16b836523a54ca60348785237245fc8dd800b04854c9e04784750f814c9604880f501c54c8e00d822ca64315cc2b5501b80b202c27fbc35f0739) (ReplayFast.packedGroup 6 0x21e64c2863111a521261b283ca88ab223c22a838310f11156444808f01120e041c188490c6a232c3ec879908a9232e047808d266a4d2c4ba489f8412093a444c8890c6a18cc46548899112250c31b838111a12226444889f128a18bc1c088d4928b227c465c3811195227e3188637128922261c088890c6e184444f48898c222222a6cc31106894dc609593f29203150427048f58a924dc2462c6890ec9223e44788f5120223129b8c4b726e124061c2884e91eb18d431888f50c222402a6bc2cf04a94bfe017801b046501f603e8001001a4bfaa6ac32904a5534e1048252a6674ccc35e54d18d1e17f2a67c16f2905533607786d8a7530efc9d454cb87864ceaa64c3d1083102d607c80b4a4ef0a3493b531789120b6432e46d9a62e1b622c8c2030b2140461f693ac9e4b0e0c1c28bc49e373c6c7929010a98f15d427146ab8d561a843538d32a98b1adc2dc85f6a98704b49b9539f8d72144c1a4511980724e7a079c06d01e6446297ec0f325f953061058230a97f12dc2b354bd8b8200d2a4fc36f076d44e61089138a73f039c9cf807aa8c3518412f949ea977045c8bc54b9a97252ec5398223150552ee10f8221153952e652a8a67044a295aa5bc3050c620c2a32dc5fb0bee0d0435a81668cb31964070865aa96b0b3c1285201a402062a4adc52b0a5e14c467a494b92b6252c296894892b714cc294895a906320c4039806f0a4e14cc417883d0a3615ec330542b8bce50aaa51c19d294552ce341867f0a451b9e37386d291e307fc47854b1835603c43c054af845a1752a56c31f07593c6e0ce81971e3552ae330883ca9530c8448954a78372529627a814ea9470a5c05154a1836e520aa4fc25b20b504c6020819b0261403e02080e9201d527619087e6a9371ad42915499852e029aa4bc68b0a45525635086bca9270e0c4335491840646ca8d0c2c1234146de12d91b6925f18c436748f184b250c2435c375125d081e435838311e1081610382050db5523e3c191b9224646ec004814ea91b13ac2ca548b8b721742a44c68d0d0e147a39cc08b0e71521e99386e8a90b1e2c39d5483858e48faa40c9050bff0e0c43f45fb8bfe1a1c2fd50f9a1460a3c85a500f833a43e278ccf19201e066c7914f19833a065c78c547f8d3a1b4aa3ec3bf03f151ee06d802728e939be2b886ce9c7b066471e4e29a8f638a40cd8e6ea8f706740cb8e26a8f31fec0e994778f7e167287cc0a521f204c2a3ac62f089951ce2a6813aa62f004c0029316a8e318b42e743f187e251be3bb86eaa8db0bfc1e6537d80de01b49be51918296397a4a8c9511141050e0a3814323214c7698e80a480ef01dc8c8546b8d660d3c36154698466519e31a86cea8cb04ac26b546389e23f2a980c3d126015186825826520f5243e1bd890ea8bf096412d8ec6a8bb484c179493781b6035c039806f126e1652a2ccfd31d3605bc813545584be05e47c2544f9cba05b472253e180e201bc03693e11cb205e47a953e180e201b40b9816d1c8525a6039806f096a147a4a8c951047e2442454c0db01ae1ac42ca46619152198406d80d70b2a01bc03986b1126f12f428f4915a2921652454d3e10cc201cc038806f0a3624dc4ae88a92006426ca2a8661115201bc801893712ba035c06481f9208605bc0388915213522a6330893728b222a44ae806f00e23f7406b80c903f23f240bd891584c62062454c07100de51647ee8661126e4f841a79289104614bc48a8969047e22a2411c819289e208aa2cc93709e219844ae8173103201c4039826321252576039806f00da3bb473584f11dc924de33093e128b201bc039851b126e0d3c4528913047e4a244ae493780de1984039851b126e0dec476545980de01cc28d807100da426c7578fdd02e620ba9f0c66127c201bc039851b00e2437c86c8fef211613c436286af0d66515e4ae8913047e22929f0c0db01ae4f842ca54539da605c472f537d9f324df4723806f00da512e0b48e5ea6fb01bc7cc806d1d093e667cc816f02ea3d5a7cccf7702d63f12745c2490e2e055244dc023002e04ea414c06f00da39aca2c8e8a8cc320a406d80d7019201cc03785470a9a16547cc866128a6226c0fc83c3069e5174a2b944b1ff617849be545d80de01b47358ec904c2224aa29c0d701b616540118017027601bc03694531cd651660b48e50a8a701bca2b81751eb9512e1318f98913701bc0368e8b28ae3f22330c6611052153406b80db0a8e16547cc807326de5004a2c94450cde51741e6889b047e514ca25545d81ae03240f9545981ae036c2ca806f28b9198641480d701b6151c2ca806f0cc251649b7940128bb245c9ff895ca8b3035c06d85470b2a20a4330854d1f3201b4064806f0046005ca2c8e6b04c64df40fc8fc902ea04ec7ae537d8d7e20a42a3854d0a4a0d3c45288a911424df48a2888ca8b31afc06b80db0a8e165441486610a9a14940368023002e515ca2c834f26fa04ec0a58e511292516e09588eca8b3035c06d8595019201b4011801703f23a2c0b4813b1ca1515e7cc80d70192008c00b816b02de51540fc813b1efd51561a7826311253e66038806f00da008c00b8eaf1fba05ac09d8f988cc3036c06c807300e21764330909da88a424c2ee909ca88b17842ef90f4a6fb01cc03889151226248448b86a70bfe166c31c9151a6fa))) (q (q (ReplayFast.packedGroup 6 0x4d3e1f6932b096214a49a75497887e011413694ff1ad2525c6038c0f181a2a4c60983ed265614cc3ea87d90f3e1e64a74c4d70346115aa4bd4ff11be127c1bf869d152a2a7454d83ed0a6653a2a1cc31127214d66a8d8c6290ff184c52b481d87be121422644498ace1a441b540ad86ca21fa055c0ab038e072ca4b836e81570da41b6868b038a148a022c57326b2025c02284490ae62074055819110b6491423082b0815715cc22480970d9e0bfc05586830d0a0abc158856706d202b40c883a12872038aa9dc1dd03ae28daa9cc6b50c015456a8a94fe9197025c01a81351195539ea738ad4aa6f007c1ec9536a65f1a74997553789ce54d608881349463149429a85270a3228c2644c375191154ce0958a4eaa630c3c18e552f86b636f2a96c6a9071e1b52a95c031003e04eaa94c6b50a311f6e2db86a50fb5549e3d187caaa4b0f9c1ec85ceaa47086410585d098232a7c1bf8c10aa4316e4a8fc6b50bed21de3eb838710ed5476200940aaa370e3c5f7551987d6502aa8bc67b09a154561c1837b15b953fe552837f182d21eea7f887aaa270e0c5785511873e50baa87c4890cbd54361c18b1ca9fb53f424f550b8b722b62a84c3831645541e352863f0da55416a35824f0bf5540e35885470a315406082830a95b31abc2fb48df95b2237aa7fc38306f62b6aa7ec38306f62b7aa7dc23f064d53e62e78232a9ef0e0c57a54f5825a04ac4d8474f87ca00c434a86b10a461d3c188815ea9e700d418c93f189821a4a9e7cad50c2629729bbc12d025626729a5c05f0465458613e80e3281a06fca4b836a982b007c1194c05a2c2135a560c37318091f6e3ed862a9007200c35e462b8b6e19143154045808a2b02562cac527e12b062b9887f8ace1a0c367487b95460dfc60a487790161b520cfcc49154230c4631819f187d18a66068a931816067e9b9819f26ed127e553837f1831011624f804489433e8c7d786d11f59127e31484a10ae6127c36786970d2a0dd41c18ac1158e183c56444a186ca15cc367867f06ce18a42b1844904da025c21f84a129be01bc0388073069a148c24d86970d2a536c1c1887710de221443d887f10ce214c2da934b0d3a12c418787db8fb61f525fec1bd03e123ce0de80e28c5318a42b986cf0d2a1a5c5fe93cf0936183c60046298ac615cc224826d012e10fc36786290942537a314c6970cfe1a54037807311e623f448288e71216148c2da869d11da18a42949332a9e30e0c1bd8ad29ab72a6c1bf8c0c808b01146ad94e0a9df30ac1c18ae89ab701142248097040e356a8d5c067235553b6095812d134953ae1c18aeea9d34d0c3ce87d3099e19dc3144bf595722fd2a73c1d9141d5376607837f153935a66b4942387060dec5674d69952e0dfc60448df95420dfc609485b90b6237a022c04508c235a2907c1e1132d35a604b8449241e53742b9849b1ad24abc9ac8ab92845539610882d50511504e21785fa9ad3504c90792f70d9e1a54342867f0d2e35a41668289004a0844923834d037a538e1ab83c8980330041bc8aa2a827007400d828901ba0652907c0cd01960a2401781949b1314b450d499b86ea266a6b4c2b5041608ca022c4610ac615cc224826d012e0a2c0c9836706ca1b3c0228d5b893a537a022c6970cfe1a5421f844f002e01bc0388073027a0d34291845b241e01141c18860808b01cc038806d00c6356c0229413025a538a022cd891b02360c6bd8d851a7a06ec02282c708ee039c8da4d5b80e201bc6b48d591ab63584096832110a5483e47388f31216526447e88ed0b6a18a42be920f0fb1538e038806f00da1fe44298d4b1a8a0c8469f534fa69e1f52a70d4e1157f0e0c1ba8abea9c32fec1bc8a9aa9bf09f40c880e295770dd41c18abaa9bb0b5c9dd81c70046038aa6dc8610706239a562c3831589216e1c1837b10b52ae61bd838306ea2ae256cc37b07062b62a6ac2d90cbd528e0f983ca97fb2ff41bc8a9c97eb50d45fa54998a66149c6215423a84650d61bf83731521508e60b8c0f0c1e3052a0fc61316794fe61a98dfca7e32ffc1bc8aa0a79f2a941bc8c0297eb2a4c1bc8bf4a79b06f40f948df909a0dfc46f53c788ea507a98dc47126354f0624493c4a76f03c4a5150098d9240229d1c08928454dfe03493c0a50703b494153358d4e4dfa98fc481279d4c460dc93109fef0b0c7fb51e9858e47a2895c261225544a60779128a61f1a3c1b540f3812203ca098c10b02614bce0219498a56b0b3ca1a52b3836a062a921c479278d48ae16893b6a44f12c49f8521783864f32896c041261d44760ba922684eb0b0c13a4f7381e244b24c5c475223920162388804900306ec40047ff858a1ffa3fec06b0ff91fe601c87f8930b15d47b94975842653524b7c6b127f125860df816092a7072c921494585ba4e8a4a1c1cf2455235e08b92f291ab070c98f48d381f2485a468c0f52565233e02a92b4919b113425b88cb87b2139a447c01d003e222614180e1089921e62f386d8903b159c348836e88ab115440e888e9077123c16c80e2903b0e0443c88890d9a023c044883b11aa18b446893350faa1f643fb879908ae0fac1f688cd096e138440e85410a9a233c88088d690772224366808f011218d4318896f266a1f543ec87f70f32115c1f583ed12a612dc270883b0a8215344b091011315) (ReplayFast.packedGroup 6 0x3c9260bc105060922260228888981b45f436a474f870a2ef222bc37f0e9d02b602280ad08ae2c7e54b8629870229f222bc383008a02b41c28bb6815b011431480ad04da10fc58f8be508ae2f0499587d507021f1c53d8799a972404222bca9514e62a741f6932b05371f543ec87c70f32404414d845697cb2a84543c381150d2f061c08a82963f011431480ad04da0e0c473843f070a2ef45da932b07da1f64574c79908a52b76188839f06d5239e1c28bc091130e143cacbbd0c262c9a3a7c385176518a60178031111102b644780ad0066187e1f383d9295d02b62269523224102ae02b80b0808b011405680ab255e156c1b6836f0d1e0c5c188861f1f023db41da461f8196037c226801f07b202c4a7c82b2815702ac02280ad1eda35a2055c0ab008a02b47b6861f0c522b74569862b0d2e4f3a314cc0d0c561a5c1bd8b171549187e02280ad1eda0dfc30f862b0d2e0e0c57d8c168c3f0dfc0558045015a3db458f40ab808a02b47b688df015a01147b6859715d23e045f2881d0c521e5456f8add1526297434e85330d7a1fcc881876311ce2aac1a9830f0c3e2b4405583b506d21a2c18b83190a461d3c0a094fb15ad3e0606680e105f21134158801f0161187e881869d096215f436d947f0c3e429a7b6c2ff18470abc1588c2180ae2c525f2c6910ac60dba473cadd0d3a0c441b783690ac60e1c8ea86d515a218e432288e715ad1e563ca837b15491e56299837b0f292c3e25e93548f2b2a9c34e86bd0fe6440c3ca8a8f071e54b48ea86390c8a2a64a908a9e8f2b0c441b783690ac60e1c8ea86d5153218e432288e7153d18a60568ae9008a20741bf8b0f070614cc34b843f1832301c59e862917ca43fc3fa879507d6502c610462986220dbc2b18629184318346084c0d95a60dec54d4b1f87063032574cae92a292c3e1c18c1695d32c3c5748b1790fe2a7258ac0f901612c3e1bf838315f7507c6074ae986f64f3a572c7a309ad2b86808940908ad18a618886b706d21a4c1c3941b0c52239e35b8523067a17ea2e1c3e70b8502b6056827f008a239c9a7829d0ba228c61f393b891cf1d3c01893b891cb3db47c081991e151f6e1bd8ad68e9f16e42e885cf04560f64890844c8e3b2a541bf8c068c5715bc3674627a80e173a0cfc4c50326159a056c27f04fa011405682ff0e3a011431594db0c4e02b40cf94eb05fe09f4136881d012e10fc99583830fae2bd4579880b0d3a12943398ae908fa12a431c844d01c6537c36983e5074615f41e5916115cd18ae05682ff04fe09f4022862b0e3b4abc2ad95110e9e4d3a315c627015a067c17f826d008a207421f862b0e3a0fb43ed8b1d163e1a743028b1711ca1af43fa879d09ae0c6c26548e58a4a14a49a18afa89971af43fa87c50f3a132c26747db8706067a38ec38315c118ae99583830faa1f643e3879918421fdc5718ae50d3a1af429b899e8c4f067c3138383161d189e0cf862707062baa313c0ad033e0bfc13f827d04da011440e843f0c4e4abc2b785570ab654443a78383162a2c0c5578b0d061e1aa4322862b0fb61f543eb84b10e3a202c57b86d50d62148c1c39417134e05041e5853503a605f23a7c81d1461189e056819f05fe09b4022881d087e0e0c5898b150d3a1d3c58686270a4a14a49a18af68c4f1af43fa87d311ce189a3a7c69d0c561f543fb86bd0a661294581419f815a0bfc13f827d04da011440e843f2666067c6188c3726561f5c405874f186a4abc2b785570ab630aca8888e511cf18e433948e597ce1aa436a86d3070e15f41e5836b292e30a23a7c43f04da30c499587d71016239c17f827d103a025c34e84a50ce630ac23e84a90c72113407194df0da60f941d1857d07964584614419f84fe09f4022881d11ca2a846318c2307da4cc463092af0ade155c2ad8c492a221d3c0cf4a318d5e48c4a82474f9462149c3588c3e833f31246118c6315420bfc40e843f0f2a1eec0cf83cb06d6074c34583190b3a49ec2be8523187d067e40e83870746067c3a793b988fa1132998c3ed0d3a181462c93310a4a14a461f9343897a54a2998c43f26861e563ca879d29d1239617f826d087e4cac3ea87d90f8e1e644728c2187da404422b821d01320ad2472c43f04da4cac3eb880b05fe09fc13e881d184e239461292af0ade155c2ad8c1f266253fc610533184fe09f432286a527721b4c1c3857d079650bc1b594971839239621f932b0fb21efc4728097094a307c23e84a90a66038c2cf83a326614cce21f8045015a0bfc13f827d103a30b462b933318aa4abc2b785570ab63114a6e8c4f29ff1abca82946b24631224a0d824f24615376628827f04fa09b4322862b0d4a1f5c40593b90da60e1c2be83cb285e0dac61d94978d160c6493d8522a667315c62882ff04da1a7421f84a50ce6311431c85332666189a9a7c67308fa4982056cd69015a09b4022843f11be0dec1c18ad5159a4cac3ea87c72022088c52e51538afa454a24fcd210a4e344a056c26d008a207421f8d69015a4abc2ab855b2a06237c24f94dd26561f543eb879f10164d3c29292891822191435286d5070e0dac3458764a69f4d3c1bf8c070892302a9a7ca95153211261f69130815b10fc022826d1ad209f404b94ff292e15bc05684490322507446f951b06fe301c607934f1815546e54a8a9d1532)) (q (ReplayFast.packedGroup 6 0x1a7488242e785920b9a373c69d0dcd31d6643839318e955e613282591d4955de88795758d660d4250ac9590a4e259a505ca0b142955ce35c84c1062a1a4aab8c37b16e555be3488344aadb433485b83bb206d281e1c48a069d8341e4a208ec080fb01ac03e556b80ba04ea637c38f071a31ba9aac15d26a932266448c188227044c08a8692aad3070c2ca52cfa59e41e41318ec0aacf0d6c1a2492986ea24a2ab2c37b1281558e03780d707660d0a34fc69f1a2d4b3e130826b1d4932b61d092ce942b28546564a0b941614a450585371419558600b802700da01cc206843caabf0b341834cb38a622892505cca90a62282a50accb30a562852aaec45f0d9d556e28f92d90a31346e34e86a11a355566302860f18b5555e1ad8342aaab033406583b4aaa70d6c1a455518846150c21e554f85a20ed2aa6c6b70bf1552e1a886c28a8b1ac42a28764aa931acc05655478d4e13e436955458d5e02b2aa1c539143d55062968ce6aa7f10942fb54e38d6a1a4ca5ec5bf29791eae29b89be89f31eac27c532f8d7a45763f987fb22061efc8ae859d070e074ca7148038d3a200a404d1d5265e2022a9ec541269954de1da82df05b617ea229c3ed08a64042a94c7730de928ae29b8529145519f6356830f0cf9548ea93901082ff096c0bf5521818a1ed42c24ae197c60e0462b47978f2e0e0457047978f2e2f1aa8ec5270891546e0b58fe6a2a31a9c31e91510b3916d62da8624aa2308844da5507a84217ea91dc491247548ce039923287c70f8c213550587d651c2a81c055027553fe16e9420a9f7173c02f822ca80b12c4a0254f9819e1652882d1050d7953ae08d8162a9d31eeca6e54df897e1a4aa6ec57d0b35536e2be9506a95f0cb41b4536786de4d9c1b55497880e174a354c63d0d521b4a3f2c7e50cd151fe243844ca79f1ad49e7547baa3e0b7412749d78a6a275aa1cc5b90ba5507e211951ea83318b4a4554098c5a175a9e7c4230bf94e3e89b86bca69f1a5c2dc938e99ef33dc29c8a28a6930c5c1b44323861e1a8c1915343a33e0da28a2c57d22894cce34e86a30d3e31f2998c5b70c76189295ac6150c1a316a918c36b06da02548cf522f812602541b6519f862e0c6401a518181c2033c183517da27e1a4a8bdc3d90899240625a8900a2c30e7c1889418a2a70b742fe514d8c665472890c2dd0cbd429e29391529e4b15f48af4be58c5e4aba473c8e71541011602284b70ae2159c5f295372771342e1c08a7e97cb2cb40224b2f844a088c5974bdf859e19ca5e0c22504462cd25dac38316352e461b7836b166f0b5c1414b2d8c5e4932572cf2515491b561c186d495c308845a74a7b8c5a502a53cc21f1721223e18883a906d1222634585fc8f970c441b8455b911245ec26544578ab6115a2abc22504462cb222bc4570aad156e1bd83830ab51f1e1c18bc08f431edc3c2479987022f7a268c12b09a1132e32286a50da5132609489ee833f19fc34085f6808b1324022819f099618c4314479589ea3c22311c21f1701132e1c184c9808a18c40cf83e5976e0e1454b429181fa4ad20cfc0450c62067c5f286311a15067e1488381033d0a6e3e68784833f0a4402286310536188c1f28795151a0fb4022862d0c62067c54592890a4a52e44ca90110256114e57287ca833f011431886c928f618bc366819f06f629e42298a750d520c3c1f685b5103a132426587c30f961b6c3d184af0962135c53f85252a51132e02286310c5a1e62264c3ed0b6a0c6c2659011099246023cac38305210f9602286310c5e0f941484623808a18c4148862d22990a6e3168631087e0a6c3118383150a1e54546479784462cda311c62f0c620f961c18a7a853718b4318914c85230114316843f07ca28c431183ed05364cac14a829115c10a6e1f6829a8f2b22243ea87c70f31188e31783851529187e1c28a8e88a71adc04b8add270e158c44793d5287200d21f2c0450c6218bc316843f177a2ed45e383e514e60fb4354861f0c462f149448525139204a426b87a10f2e114a311c0450c6218b43ca461f8c6218b45de85b5178e187c5df86230fae202c3028bc5094a45245dd8bb91f0315f43694a31870a2a721f2c62f0c621b245d783111f021adc5188489283611341f2869294631adc317881d146217da7c0c6310c5a2ef45df8607164d10262eb85d108124d227b6c3110d6e0d2258fc6b10ec92c5e1bd8a9c950f04e46bc4045893601120c0c7a50e420602541c14b0f4a1c840be474f8d6a108c28c461fa33e2f1a2adc38114f1155e539837d152502b62a78764808b0114056874f163d02b605680450e9e155c54380450c3e156a36ac3811515156e02280ad0e9e155c40e8f6d0aae20741c08a7b15062a2c546837b255e29e42ad9387162e0dbc1b68a75100e1a3c1c386a90daa18e43228ad915093db61c08a7b15062a3434e8605150a2c5c3fa86bd0a4a14a49a18a7e962f1f143cc455794e6187c58b8aa50d2a20741be92af1526155c2ad938706de0db4345868f07421b0c1de942108fa48bc339474f808a1d3c685c38311cd1d3e1c1874e981b14a42998d0a8e9f01143a7861fa77200cc00f861e911316dc32286228e9f02b440e8045087e22247b6855b06da0dbc1c3868f06221d3c2da83851e4a2f1c5d786a9181a18e43228ad9177d3db64448045255e) (q (ReplayFast.packedGroup 6 0x24f2209c311069105260a48206840b036c06b859500c6081c037806d11520814209869b1062052641e81490cc120c629795ae8d371b144b1441380de01b4209882f0a7256ba209c06f00da14b4ad7814921bd081645480db01ae1654103807300e201bc48988310d3a104c8ab87f3220624cc2be91d512ba43c484d90031f6a1a6c16384f30bc204240db816b029a081495b4933882622a406b80c900de01b4ae7882e8827104c418c207122624cc418857d0a5e52aa418c933040e22a49b089490a6a20c2499c9131152036c06b859500de01b449988ed12c64d844a4882f02563d6cac580d7019201c441781f902560efc1a78fb129523e5a499c20700e601bc2be866112ba400c7da816b1079244e45480631216259c10388410a5e1d944c794950fea1e74a1b936112b11046208908a9153008c00b81348bff524c476406380c6216a209c8a9040d018e10380630bfe22a4209469b80e201bc84d83212005104e209820700c61a6c9c748b987020e0c423485786ea0e0c42b48a98a5a14e441744138bfe22a4a4984129153081c2be841307062212408c52d292a1fec38f8811024e2212419c375126520460be81d91109104e10385ff11da036c06b807300e201bc0368595121615f42098ffb1dca424c40f883302de40f444683c304be42f2209c2070bfe23b4485857d01b6035c2ca80630a5a01c403784131fba23b4485857d0a5a207c0a588db0dce1adc2ee88f6882701cc03885e111ee17ec31c86e6882301bc1908fee80c717fc1038063120a23b411ec6610afa242a0a2c0ed03c6471c90640638bfe018c0a2820710e2036c06b859512c6252c4aa8023002e20f409d855102563eea0a2c5ff040e035c0648023002e19840a286bf0276052411dc1f326f90526420857d105d0516359886f0d5e01c40118017028a2524a2b813b105e14d40958f96828b01c4037857d028a28544c091631179018e34480631152503c34480db004e15c42268564828b01cc038857d09ea13bc4c088bd047e4242031c5ff01b6035c038806f12c610440318fd70b2a5722031c411117220f42ff806f00da018c03bc2631cbd018e4b18811040e036c06b807300da018c0a581450292247435b897d0b2a21c411d823d1daa01dc86c44118bfe22e4489820701b6035c038806d082220f42ca88711d5e05bc76483c3205910462ff820701b6036406b807306ae1adc4be859510e2198ca2240778822104c03c8076a2170c7c1ab491386ae081c06d80d700e601c403786b712fa16544388fdd0bc23fea44dc40328e121c64c7857d12c521be489857d124117fe358886f120a1ac42ff486f91361ac435a86b9221621c444d86b10d72442c2a09347080618141c1886ea217081c48588db103e14e48858541274e15ec8ae489bab96081c44d9479274e15ec35c86b10d3620ac4208533265d44d62999134a8f3081c44d95cb274e15ec34d806f00da008c00b853902761af4a3c958a9137035cae586b1040e0324037806d12aa226c41e85352b9f07ccac555cb8d625204292869b2b961af43fd87bf103e081c42695cd83b2167aae5c6b10d720e0c0118017027a035c06481f310260d5c9be4871870621c24b4c54112d157260398071210a13d484555c78c620bfc3394b0f80de01cc58755c5a2ae4d7c3fa55c380e601c403786b72b3a1a3c1a655c18c5a25ae201940a929713ac4a589550a4e25aaa17c2d927aa50baadfc5f32af54ede02093b69fef06cc7fb55bb82d256ea079c1cf01e550d61bd9434a5e703ac979512d81d244b29b6c56f26d9537e31a94deab7b043c4b0414380ce050a8e5c2cb2395468e03391a2a60b06b4982548f80ce523aa2ac25b28a9011e02383d10b9213341f951ed8bce47b4a1555bb8356563aadcc73f0dde01ec0028242ab6f0bf417b80e2ab6b15242d855b382064742ad8c1ef079556be7d58ed302d63fb2ad6c2b505660bdc14455ab81ba037c32f55a98126025c2b5557fa0fe55faad3c6890d1604821fec5bb07fa173aad2c17502d23972ad1c68f0d0e0d1aad0c7250dd5567e2f8869293e30e344f8559d8d6e17f2accd0672b3241caa6fc5bd04521742663c657051131fe63f8cc6a14316f485043e9897e0fa2355c6b929bd1a7e355869ea8970cd4349536d8b164db27cccf991d0a512c72353f18d6a4fc2acdc093012a0dba850c62d0ba13cde0e7836a9e6b3cd48508f370526417a79ad59b051a0a5c79a559b9e560a3c82a55998da241c2acbc4810b29565606380d306094f1e1ea86210bce4f1aa08c4bd2821564e8fe8568a9f707140b0532380be173a8c7c0dd231d0836347820d29f5425e01793229dd3425c774825f2181562eac58f7d1c9e05bc7ad559180121f02ac7c109029d563617f82b493ff14cc4ff558b9d1239a40ba8fc69d1305a40b58e88ab130b5c14442778c4209daac3c349068a072c0b04c8999120dec560558585b60942a20c2df0cc531fe651838918fd26de1af89b686970d2c1a14c75a8fe15aa637c6b720fe1a4a5b0cc6f18e92d4e31093c696a32d845a88b529d833b0474994412091560e1a4958182361a4aabfc6b927e141fe189907ea44b0164912557d86561a4aabcc50909fe1a4a760d5791d8141fe18a80349d933b2483f826b1d5d3b2613082631d912d861c7839316c155ee16e8250a20b) (ReplayFast.packedGroup 6 0x3c7c0cb8f148deb066c805453f8dea14fc5cd8ba90c062e8a5cccb9b169a089459a46fb843e088462a46f58dea1bec5cc8609172d1d4e3a98beb043e2f223a9c22304422eba37dc6050c1e2e8237ac60d0c261854693453f8a7e34b43058d288a7f181c3088d30861b4fec07141eb807a452a0f3c26b0105068616f865e826710dc09984dd03d614fc2ba81a10772165c34c875305161b3c31a81e70fde0c320f3c0e90086028c37a86fb0e8a1cd40f381a7017e06b40d481ab1cf6044409f835d27263aec0bd8fe306ca3fd275dce612776396a3a9c437026613740f5853f0ea6471c1864847a8a605ec0b78fec8ea7165c1dc80e9086e068409984dd03a615d42d881eb0a7e1d4c021884705260414252917b02de05c4aaf8ebaa2f745ecaaf8e5aa2f70ee40bd8fed04d20ef403f8ff50dde06b48f0484781d2211c42580a3259a1bec39a81e7035a06ac730817b1fe91d4e29f81eb026613740d084370772165c8bd91c7061a099c3a951c78266017484b8134a2f745ec0bd816f1fcd45ee8e38e5c861b45ec0bd830c8ea703a493887530df602fc8f0c73503cd471e0b88ec6a2f73a6c0b88e56a2bb097cadc503d84aa094419991649e9b00bc09a47318072028a2c5c10d029d14fe0d08403094a269c4d68611132507ae2ba813309ba074c2d881cd021e162c0b04133886e074c2ba853f026605dc2a485b122ba562a099c0e9034214fc02084c70b2e0ee40f587330e621c3437b92bb026514fe21b81a103a614fc2ba80392b6a0ee472581d30b46457481e8f5b1e9a05ec0d481449c9706ac0b781448a7f14fc0e991c70b4645748bd84291c95471e2ba95b4a2f7393c71d817109e2268a8aec53f0aea168c0e684e30976058281ec57522b93f0690982f09cf740f473d816f1f8145762d8855f09c5452e132807aa1e3178436c50d989e214ea85ec3d508e2105a849c039241940f60bd81711ca540b623e917a9fbb07240ca4fc9839a0592209c4132b4a39127dac7591ee53ec60d591e102993dfe0b48efc9ebb0ae417a4ed5a10a0c848644ec980a208cc1168eaf8c6a173a582cb051352078456b4d1d837e07e25eec21105aa093a5e7c89f00a2285606681fa941b045ca7d49d7809e04ea4c7cd1d19f214cc6944981890a0f7c213497d8bbe50b43a187cf0c2d259e994841712bb003400991b292b309a472147a18afa1e840f081dd13451e8650681d915a119363d0864c929718c41574941821e058a49ec2dd04a924ce0e58164925303bca2e807e924344c43729494901314b4404491d8252135a48bc5bf084a17f2489c68d0ace15ac1f3947e8303060426b490b9216273c29989ca921f2f544eb8bdc921714e429b8bce920b160406248f78be610f245ec7bb0b3522a629495c4914b0aeca66487180ca487a336c0450cda1a0c36585668cdb19b416c8489051200cc8a5844c90df00ec085819701da061cad0920c90d725d421383e300660ccc1294867837213bcac7484188ee4b1a419c0ff00da073c92c4831812a0b54071482988e20f5420a481188a24b7a385c599035e4a0a36dc47d08c21a6e058801f0899198601d870a8bff06c40a745e583724aaa265c3d1099a0fba209c17502de3d52208c571297d0c360b78fd2847b035c064947c840b03bc03f414983c2167206dc063040e01cc038806f040a14940a485ff292a1fcc881823d121615f48ea86e7070e18e406d88db069a1a3c30088f7099623f206dc23d040e036c06b8595040a05242ff890b0a4a52543f991030826104211ec30d00c608140a485ff047a149410394950fe6440c35d80d700e601c4037802306b60d5c8b088330afa475437383870c720d343478601125113ce201863528150c360318205029217fc11e82070d76036c06b859500e2008c1ad835722c220cc29294950fe6440c350807300e201bc2be91d50dce0e1c31c834d061a511427945e38dde4832279c07300e201bc8498fdd0bc613cc36d441382920c7c8f8423d8a4a081ca4a87f32206036c06b8595047a1044420814b102108f6292823d040e036c06b859500e2008c209892122c220ca209d4950fe6440c039807100de15f48ea86e721b2422c1c386390bc20d0c2fd8916847b036c06b8595047a243c10394950fe6440cab2841180e215f420891d4847b0364038806f0826558a0a4c2050292258c11e8023002e51ca11ec149105e05244b188ed040a08f4095854d129108f60a488a501ae03240f98207289207644334149840e052411e890482931a6c0a4820500c6081c039807100de20a4356830f029620c4330857d0a9a2564258812b286e3d647a9879b0db616cc2f285fd130120c60a488290296036c06b8595040e01bc438910b1fdd20a634d8149040a036c06b859500c6081c4188871123a21ac414807100de244c1df88a9069920a6037882910de3dfc0b78f5c90df05ac0ba8fc890d7081c06b80c900de07e449e882903c23dfc0b58fc89063035c10380c90cc215f4437883103f225040f088bd2892153409589589063081c330857d069e20c234dc205040e008c00b813b0d361534438469b8292036c06b859500c6198448289132216247443580d700e2008c8b0869a8dc71a9c37191d4922701bc48993ff1239244e482807100de0d24454c31110d520c6038806f06920c44419469b86f6))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae41af82c30836024c04b8e79012a3ae40488e370efe46f43929393030a3a643f78e4c813b176404880930ffa1dfc3928271013a389c1af810d256509c63fe87830f6a448c27a8477036e02540498e73021a3c7445b83930b1102762ec87fd237211dc0db806b01aa034c0438093058602748dd80eb1cea4ff48eb85fa8287176404b8091010e02540498e331db239dc759809f1cc2027476d409faa8a03540688914813b06c408683d508e213d498887fd24921dfc3c187250f16448c95981870886053c1388273013a027c0a147cb812602543e5946b01a2031c00c802b046638d44868935124e226441388dd1246088caa2892503f2078473f4935803200ac119809501260e3449c88e312e22272486c019005608cc04a809312ee24d4460890d12e3088c4b84e35803200ac1198093012a1f2c7388e35113139c604a80911d2a034c063826725a63b0a71ac3731139263691794be923f26444848973003202540158093123e1f2c49888bb0466088c74a89719ce20d7c747491f92e60064015891f245e24c445d82330726088c74a48a7914e25ca45bc095012639cc72d8ebd115b1ff492792b2914f4c644c6489781aa031c2b785730959222e44b888b114e261a455c0d301a20254049832d293d229e04a8eb7012e3b843108ee701aa034c76f84a50cbd222e04880d3018e006404a802b114e51ac1198e9711164b44156488b812238d404a8eb70526565444582671d89229e35780d3012a00ac049824f0bfa1a3c1b78858912f559477288b7115a181c06880292292129445388ab02ce225c732814b103522ae45580d1018e51ac44e881b03f2078474348ad81a600640159563115922de4b886070c0622da4b8c9710c1622b2772c9730c0e22ea76fc99112e603540688097005a0064049896d1dca47f42b98865128e10344ab83ed1dbd3b9604980971dca15f44b2957f897a15b2ab7cee70bbe3aa2ab2c8b101a60064015956384a23aa412e82331d2d557e06a80d32512198aaacc0951d6e025c7708ee70c42261ca85897a881318cc20455438c66173aa9cd53904fe4d0aa9cc035032648c2424c849056154ce15994fb81ee02c2a33c69728cd27d666f83cc93b327644fa812d1331533636591fd0126038a934c48d24d152fe7b188c898a75564627860918a552ae08481b9029d52a610495bea9271a14015809500320244acd9009119151f692085f8a8f304240a8542da85a30b2a39ccff04462e1aa29c27d06d12f6e1bf8a98965f2d0c6228221177529e65978a7917b551161e583528f5b1df43d6542d84422edaa0ec6970d3233bc5bf82231855503e9288828a7ff07fc15d8242a7f71ba403d446388c610329e3c43d274f03e4234901a929f1a5c34a894ea2a706dcac74dad98720dec6584d1f9b5a36d46d18da1278e36ba525c6970d2a1a64525458f8b1e50724e3c6971a3e14dc8a984a5138e29049c7c6091485454e29b85331a06181451b4d1f8d2e1a6445184a51a0a1814aa18cee9a0b33c429c8a209a0714cc29b8a3899fb2bcc0958aa4938f228c3078605138d33e629985371475292e67f8d070c0634124e3c5371491228e34b8699114618243078cf891471a5c34c8cfd0c0a340a450c8a11496271c4514a4b8d2a1a649c78cec938f1a5c34a89c7188604ac51a49c78c26253629b8a2c91471a5434c89bd16fa14dc5c748a18a4a1a5c450894d138e14dc4e0860f0c0a271445189c2938f253429288a10d2a2d3409589c6929b149445086970d2a253430386130c22292c45195332705228e33f8681084617dc3418519091e147c0e686570952228a525c695149604ac62e498f8cae56ca4aac6570ce5253629288a10d2e1a544a6894f98aa04ac522494d8a4a2284299860d0c2a253429288a10a6e183434b842314812536341867f0a4a146428f81cd0d2e1a044a684811146454c34b86950d32263c252853e929b12a42538d1e914701bc34c882d01c5228634b86810cfe1a5434c86831142228c4a78cff129a183430a8cf9274e4fec67e48a38d0219fc34a86990d06181c30986111a0a25544ab93ff1a0d228634b86810cfe1a5434c868311422e044518b870c1e18145c28b8327ff108c9fdc51f0bee14640e6848f0cae12a407153a78d2e1a642118cf8a71f1a5c34c8ce70c262df2997c9e1134604b450d44cb8092132a974c6b706994b7e2119538a57724f4a6b8672a56f2f7430052aba7aa0a0a941c6930c02459494149cf8702273a8a9d1530bed4a0e16d921f866e093a902c6350ba147c607d81f2a3c355fc01a4f3783923cda8e3c06500ce01ac732517b89fe50827e1c2091f853f060f582651f8139be34c8e6e89f31a9c27c86d6a29712c435391d50afa149c27c509980ae4d927b4c05d09c113de89884b109ed2e8624781a08deb3da437a8ba0a01718cc2eb4ff588c201549b24f7b822204542b34f6b812a0b64ad94f69833a2e8278fd0c90bc2420278ac2c7048d330e344956e99071784163920498e7330c641839318e53aee0fe828290f311e443c4e7b87864ba21f8c03f07a611441f88d2d81ce01fa694c2d9051115e62bc84e89a4f349c84785dd2131349e2f085df21dd2ebe5d78f0297532ea477b4bc99e0e3dac0cc8f7c975f3dec0cc8f6897533d840cc8f7097473c0477b8f0308f207fc1e891ec9743) (ReplayFast.packedGroup 6 0x9747494859a09209a4752485186de071c1b4484b93522bb40958a9e908b211471782611c592116131826b1e5920fe4f889f2906b40a4a2644c9a9ea1324553482d841a08ba40dc25d04c63a7a186c81b06192086410902304c639fa410c26904ba3a0240dc81b03c2076452e481b96d2075c532430d937e26e40ee8992860b0c3407141f183e2511a137c11d032907c618282611c85050e137814303e209bc0a18e9086ab2cf42ab8b6a84df099c134825d1d4507c61308e8c813710a42e74021804209bc0f8809b04de00844328851105a0d544718f63070a231a1aac7f110ca23ac41086bb0772075c7bb8355103609c446e481b83ae0ee43f88f1306ba1fc406980d10122024c0948f5f06be0ecc78b47fd9e362f22137c38304de0dec1c0885f1ec6212a137c0210ffa1854137481788064dac4c247fd870621f23e5c403120116262ba854926a107c648186151121027e2a494c68137034406381f10126025c0f9856f0ad61a0c014936d02c20354069809f0d9e3d8c31a865f27da3d8c348868907820f0c1a3809a813f031c06881f30ade024c04b856b0d22566c464409b8d1a1a2401086bb01a600ac12785f90a7d008606880c70042026c04f896d0b1207cc41f886512ae14d43f887cb03b2220a3f8c8650052006409d47cb9efa04a4441458990ca025c049855109fa14042b6430d81aa034404b80932b250c16131826b1f2109be1c18844813f008406a802d085e1fc204dc02101aa00b404f85452a8a109a043c68b0d1e17da010c09b01a6034406380910052006404a802b0126027c010826f0d6616241318271010e4fb4a5b82b30d8608cc99d8135060a4f8c18687cb105a3e3c5d48f7106be205c7ca816f065e3d4a3e5c26f0d661b02186c093200e3c447b08175102d0c1606380d3061600ac4458250810f16241378021018e034c182826904d6019404b8091010e006404a802b012608b4186905720ba404c82d8f2920a20944198832d08e20f5407385d91f9a416420b81b105861b7a2c4c021113a0dec448426f84de00841a8430d81a6031c00c802b060a08b40a1426f8b121b0a010c8590042034406a80c701a651ac18680910052006404a802b012648bca4f868b104e1b0c1de83bf0cc604d49f6822d028622cc46088b11122206c4228645024e23920a1c26304d609a4823409f91060e0c484409b813e026c0a1827127cd050e13880d100520064a3586b302861d948e093e3026a1f2c43a88fb127620d4093826e8f97006401481350056034c12893eb0122024c71494511111026e04f809b01a6031c04994c50ffa225c185946b0f95225e04d809f298a1ff4445c66f29891ff604880950ffa18b4a0c82b127bd1ff606a80d30cbd1f2e56e93e6813f026c04f80d501a6034401080c7061a50f42fd88970d5e197c3fe87ca84df075c71f409f84de050c04a8093013e2164917836f077a222c34586c312fd027e04d814301aa034c453954b013e198c4459558915738f471f48a792120dec49f426f828609ba44cd0f91e75222678c8bae84df2264444809b01aa034c0688091012a024c1da949f2882222c345955912fe09bc36183bf1162098443a8e2f1cea066474148999112034c015824f112f034c06880950126209ca4f488b81a60354331802b04ae222cab748899112026a445c5e104dd22260488095245e232431a82b0904f1a2ca6847fd812a024c1b8930f11111f2e06980d1076e24c44c693e88f1f3bd42e48f008b13025c049868904e625ba2a9c59504e715bc2b5409b8136050e063801903f5026e0a1809b01a60344139855312fe260c495946b076624ec1c680d3003200ac12888b104663a9c12e8e948aa709cc0a1809b111617842a986071176034c068802b28d60ecc12888c1113224d4753455381a60344015897312ee249ca3583b312720e341288ea684e7050c138c09501264b520a1c09b111603440148019005609bc2f0897f123220d40af88b10466050c0a5825d1cad09be06980d50cc6034c0158257012e3aac04a826f1d6217744bd41438bc245244af409f8d16034c015825701a20254049949f06e2027c48d897b131224b42f083931d4d027e9f280d30056095c06a80950cc6027c0a1826f0bc224644c18393125509be75086211d61050e75986211db9027e069802b04ae025c76c8e671d56349c19089188137026c1c38097012621940a1809f0ada1a243468691097a17f445586c3132225944b689571106530c484409f8136050c04f886501aa034c0688021018e025c04991fd0b2a53342a985730d6a225c06980d1012a024c138868f293e566c1d9946b1ec625cc4ab8947130e24c446c83ed04de3ad2138c0d3005617f490f86928287025c049856f0ad61a2434686910bfa22ac25286c3114d027e43280d501a2025c01680190126103499085730d121a3425e85690bee16542528ba0813b06640f2409b911601ac04b8091010e0254049891f0f964f940a1809f1f7e02747298e251cb639ac733847707aa026c40284431cda1144aaf84351cc5026e161835f0f1e1e343c8874d0e521c2495981890136003c13a409d8f964f940a185d9012200a404a8093013a38e473e8ebd06be0b0c138877f237a1c949c981851d3a066c90c8e5084e3025c85e8eea813b176404b8095012611dc27a809d1cf2)) (q (ReplayFast.packedGroup 6 0xbd40d383911dfe160c3e78f0923da12041ea939d04723c12492c5e708f246e48e48417002650aa11ccefb1df20b0411c8e2301de21e248fc45b205908e623e8efb1df20b0410185e7048647243aa87430ee211e431c8239012e01b407f86670ca2247c77f82e11ee61b440718ef303863c2248fc7870bce11e448f8f0908763c1c276841a923f11f40e7893b123e2494779491f8f0e247a49dc2b90406178413082430e861e1c0e7808d0cce11e449d80f109023bcc48fc5a7123d248e2b08f048c9702dc2ef826123421d0c3b8864b0c42248c7824583857609842ef87cf04861d0c3c3866708f624fc3288583083620ce2188f028f9f199c2ef826100420aec0fe800b000a080c77c82d705060a24145836505e63bc43aa86ed00fe388c3e78f0908f606d449d47cf85ae20ca325c3870cce177c130802105764af4325847908f63c0c7848073039e251c00282031df20b5c98988331de6388c3e7807f048e1bc418f8759239a0ed24a3c6670bbe098415d912b048647243aa837d05e91f3e3a191950f9e1ba430d81e702f6200a49fc6670bbe098449d808d0116002c77c8ef122560d9416b828b050924ee15d8069236645cc0fe820305162cdc77c48c98bbe24b44644923834e24ec0818ef3035206bc491493b890a01cc2ef8261273a3be48d091950dd2207422d89399e024c2449ac4311c45248e4918f08926352ec77e492d8002002c7b3492b836e3bbc2898a0c924f3bbc9d5923e924b06a4491c5611de1247ea4692429237246c77e44a388f23c2c965941b09464bd248dc1a712363bcc93d811702ca3bc40d98eff077e55549d4491b8352235c778491984ba337c77a49158a6e14e4677490f991a14d464946f58dea3d92486cc7319360e2463e490b98f632fc1c48c969207240c63883931901240e1c7838d18d51416639838f071a31b227ec50509fa1a4a288c50b0a224592472c8e5107d23ee2f9893c91d705dc0b88f5691cb281c50b483f907e27ea471d0371d0a05cc7e248dd96c231fa46cc17302f205ec7a748c781da4712460c90b121d22de2648a28913b227445b8a7d025629ca45bc12702522eda44ec9cb132a04b44e4488b82de054a180c3d127150186180806105fe10ec43a430191160bfc180869913ae1a541ad8cdf116237f4252889d1b79217e0d584f102a50c0603082ff10e9018634a82ff06b61294180806111161a6417f950311622274460430180c21a5434c82ff06020d6c09c88b1116e05e46fe43018d2a1a6418082ff05160d6c42f8139116121961bf8a6690bf359c3fc819d0336369c5fe8d9c9023017c20640619022219414e885f0d2e1a64030805f093610323f1c0e70fc501864088865053a217c03088d9118e35bc24d93b8918f19bc6b9829d0d02358c34b8f210cfe0be431088dd0fda35b42fb85dd12f2125446348dd8d961a0c0de81c30acd236617f888b00c2219446e828b01ce23643f148dd8d2a1a641ad93a5116205e40b58dfd1176365246cc81105fe236434a835b1acd2366227881110ca0a7442f869505fe4ee446c845106b637da46cc69506b637ea231c0590d2e1a64231406185f20bfc03080ed01ce367c8ee8d5c88c70f64231486585fe1d1a408c2ff054a1d1e34a952e80c30194340867f05f20bfc332866f11b201846cf8dab1b6a477414e803f1aba217c6d182c50e8e36c424d842f277217dc6d793d708a2347a3a3c66f1b6a0b146ae8dab0a4a19bc6da86970d320a2c24d8495277255844638daf034e11d422891b480c32364337888b0d0219fc17c82ff0c620a2c3a385f90bee01c423f88c70936107c21780611b82383c8ee8209261605ec6b5805b0ff206746c14061834e019401f8061053e0a946dc8dcb1b8e0b14432817b1b8a521c90640618d2a0184104930b00b64ee41ad88b11bf6359c0ba803f033a2042030c0d100e201d434c82b3042200d409c80608e8f019417c88dd00e24f5c12893dd006607f46dc866f1b960b14046828b093612549dc88c71b8a069c31084750e8d237646c866f11ba238c01280172615238e33788d911ba0a7417f82f923ba217c34286650936125422688c7034e214434a88e51c2637746b98e1d04c60fc422888e30c0a2dea472c8e511c6098c6ea8d611b9a376416283d308a22d4a472c0651122177c2178ddb1ac237346ec817b21260b14a4348e3968e0dd45b148dd8d2e1a646e58db71b82177c1318b971706126c1f68b7891b319bc34b86810cfe0be424d84290bee2364128934b1b96370c6db82c904c621e246cc6970d32007493348c98592098c37f48c78d2e0c043189245248e02447bc488b9116229e34c81389117222c17f869506b622c434b92ff1b7a229c460cdfd116f0bfc34a835b04d222dc0b581751b2a369c45dc1bf238122de34b89c10b9210d46fb48b38d2a4fe2458c69506b635fa453c88b0d2e4bfc34a869905fe0d6c6de8d7f04d205e44da89bb025a264a44ec8891141222e00d830105fe222a444c6950d32227444485270a5a30d2444c89d0d2a2224a0e489d8d2e1a5444e941d0a5234841118b94913b1a5c34a86990a4e14b4a3948978a522e2a448c8910bbe178470c48919bba17746eb488b83f621d2444c529189921f623d919c90eb1a541ad8d4890cb118440e485f8066007c80440118022105242cc85904c6) (q (ReplayFast.packedGroup 6 0x4eac10a8efc87c705ec77e8f07042b24f431c80dd0ee23bdc1f18eef0662093c12a83b1042a141ca8f493d88f222fa3b8c5df04c60b240d387711dde06fc77980ed11911dc616481a702de3bcc0de81c303823bc47848eff01160c8412391a50e7e1d0c077876d0ee213f68e58efa87c705bc77981c31e1211ec77e814127560f8c27e87dd237221f445fc42f1e0521f627a841a89fb070477f82cb03863c24368847b019603741f186510cca199c8868efa87c7037c06e8d590bb217741288975207a3c0c10a84fd07c5074618f80cb01ba093c5ee82091df23bd404682c503a221f40428e2283a30c7c06e824f003a032c0fd807c801b069c1658479001a13d478481c91de24e5c04591a2801b523c8d5808d001a3be420e85d927b901f671180ed1dfe069c06e80d701a235640e88f0b117e24f41348ef51dfa082444f93d719020ccc194831f0bd63c0c349807d1e1207249cb93db1e0213141ed493d917e07447858e2301da3bfc0d380dd00ca3564639831f22d63bd401e893d049e2f7403d85d90be217cc77c86ed22ca3c0c4c1900d08ee3c142aec55d1e1131ce71180ed034e31cc77a803d244201ec77886e903921c44784888b09ea13bc7818d1f885e3c1a639c1d11e16388c0768eff19023c0c03e80831e121ba40e48711240e3bc245fc1d11e16388c0768eff034e037c06e8efb057a0eec13581eb063e46c43ac82f50cca197a0f5ce231dfe0eec15e80ed113e3bd47e0828b051a3be4108828283a3388c0768eff034e037463981d11de2072478486d1117e3bec333826b1a3e3dcc18f8755113e1bb40f58ef4917f388c07681d11de20724784847b18e63bfc0d380dd01ae03440328d59117e09a477a8efd0412227c03e93d7063e0ccc1948f030bda1a4c08f83db1e0248249ed95910dd122fe784847b117e0c7c8b58ef5233a349e5ee808d1df122fe77f8f090da211ec07681a723621dbc3db91cb0bb24f5c45f919d1de9347e07683bb04d645dc1cd4c8181ba17cc9e8407d81da069c06580dd09ea11dc03e82cb057a0b0c7858efb1df219bc638c29d060d074663981a71c46022c0e88f030bba11e436e8c7b04d2082477a41d183a605040c181d1011631cc06f8e231ab231c401982090a223bd421382690bea46748b284750aba3c12638c10d01ba388c6408c709a2b199c17a4c81834e0374711889f063e4f6c63fc4291e0131ee086808b034e03743814c7381be032c06e80d71c4602e416282cb057e3be477f8efb042250340e581c71de63bbc778816f16f231c677a803d04d24884636c31f049d2de68b583ab2761192e039802101c64e7416d82d11df23bdc77d808d04062de4077864b286121f60e081cf1de621f4784479583f6388a015c2111df2082477a802b004a31b42f982270f2a3c0a636c4eb00662ff478184f509e23c24783897f839e25fa5fec48d084d2e8615c81051df5255e0108ba11dfe2ff44ab8ef898d708445ee895f17152e8615e82cb17412ff615c82c517433bec7858105090649025cbcbdd1df12e2e07e82cf04a207ec77780531e02176407d8ef3063e10ec783817108623c0c278885f224a53221d8c24f005e058a14dc33d079103ee07d84311e062e84010806d08763c1c21b8f0107a23bf492f91130f1e007400d926b1dde13c41d88b8b04a255ec1678f0b05363bea5c5c24d28724c4c28d8b8a8763444c00e843724be1e3c5d08bdd0522094ca1c896c81f73bf41d88eef08623c0c5d08b971dfe008407d806d24be444c21b8ef50f1e00741338efb059e0a4473d843b262609447858f070a363c24a6284f10da234521d8cba112be0ec25e4c2dd24d12ebe190924b0e861e1c27894c897433bdc07d8ba11e162ebc77d8cdf03f63bd4029825d08622e8a5d7cbaf1e06199c130925f085a25f677a878f12f92e8677b8ba11df620cc5d7c26108763c1c21b8f0107a2178415d80fb03f6497c01b8ef50f1e07fc9564ba185a603ec4b292e4972f2e5c77e429b8cce0a6a5cbc2db065a50cc8894b79804217842ef8f03246a3c2a5b1c5d905aa3be404682cf1df60b747858067056e4f4c3e087b70e5e2d8c333865096c7038406e86d11e1216542cb85a70b463bcc78383bb02e207a25b0c35f03152d4e0db806706422cdc8dd91c32392003c1244b378012002c74542e788ea0b9a598c9f103d1281e0d581ad0e6f3bbc19e8efe844f089c07f8e22844f080410e85f31e06176407280cf007a09a403f900d0dd63c1408287371df60a34113878f07b2116c22649fb823256024f9c3bd128527c60b7815f1ddd25c627584f512e1275e072810301fe10bc7798e231e0e05ec0f349cba7aa0a224dfc36529c9264677e91991de9263603680fd01c526261ae8194930f06b415e87c09307023416191ba92ff120c2d1859487b70f6c9ca497b9dfa25e61988eee92ef07340b049738bc2105a4b8c1671ddd25be1048ef512de02124b6cef91dea3bec156828d12d925be10a82111df2087407e8efb055a0a3421685d30f1e25b61338b308f2b4b2c3ca496587863bf24afc3311df90a6e2ee878f27160a6c30b43e38d221a246ac85d90bba0f8c781495797ba251e1968efc92770234a4847cf9df20eb47784583822e4eea11cc23901e2497c77942398cce0b2423c85e704c224943ee86510eaa03fc03682e312ce) (ReplayFast.packedGroup 6 0x84e1228efb0056388c1cd800d1dee072c66f8eff1dea0b1c0ff821304850f8e015843b1c450e6e3a181d18f0e00ac711800d1dee10ec21884371e0e3c0c78085e1299213b427881d11e1109160158e2301f63bcc0068ef7034e098415d80f1087610c421b8f071e063c042f083d112ce25bc23b87431e121e1c0e6841909e23bba109c5e1106507460e68eee8057003477b8263042603b477981bf037a07047778ef11dfe0c840e8802b23d2448c00286ef010107460068ef703a2084c0768ef3037e3bbc0e18f0903823bfc1228b791e05091619082630bc213d464180130489084e0e8800d1dee098c0d3839b1e0617844b382c71dfe0f8c109808487c707040e58ef302de3bba1cdc3f51e0a023c0068ef704c60e6c78481d1085e3c1c1f180830dd21bb4388937f1dfe072c0e38eef1de213bc9cb85fe87eb003477b8263073607440d3842f08520f8c7808083007e1ba437586f10e461ddc3e688c91e1626dc16082bb1df23bec1fa92fa936f0f8c0068ef700d2069c8cd808b1de207140e389b69193098c16488c887eb108c2ec84291e0210bc783881d089e126422e914d1716082c3c78619181a0fd25c5c1a701ba0a241ae81911de2159c0c58691021a0dac0e58eee83a3003477b826301760e6c78484771e060744374808316f310bc1f1439b801a3bdc0d381cd039e070c777839b1dfd26de4938efe92df030c0068ef70bc211dc1238f09039a073c77785f186423bfa0e8d1950e461c44061800d1dee07442ec91a10486091c77c81fd001e17c477783211dfe07040e78ef31e121fac2778d1e8be3069c06e81c51de21576144821586ba062a0e8c7110176003477b81a7042a3bfc0e88f09039a070c777839ba99e3bca10ac1c10396071c0e78ef31dde4e5c78487eb08e613ac4c08f0483a302ec061800d1dee069c06f857b08e63c141ef8981085e249c0e293c482a703c40778ef301f6388a042c1a70396071c0e78eef272e5294784407d857e3452015c1bf037a3bbc8cb8ef0801b00340158e2312be358a015c00d01ba3564015821507c63c2c77e833104aa0ec42f8917a805700ac00681bf1de603b403281cd1e12071477881cb1dfe35740d380cb01ba01ec37486f10dda1d143ac807d049e2f740fe82091df23bd493b898304ea3bec23d828b060e19bc785407d92be0032015c00d01ba035c0688d59007a00fc77a8f010412094412786b70676055c1ed400d9aba3bbc0a98f0b001a388c015821503a201f2006c0851e0626dc00640859ac6054c7858eef00ce03744b7825117161adc2f68efb0cce3bf478582bf01f63bcc078831f1aba069c6ac832d06523bfc34983bb1ee61d443b3932707363c14368855c801b358c18f80fb1de6054c7858eef010a2e2c77d80f1001a13f64a38efe8057054c7858eef1aba069c711821500fa03b40158f071ac24ef4109d1230dde020a0a9ceef1aba0374109824f02a656fc18f8f03136e388c0b78ef31dfa06f40e181c11de24e5c7848eff09fa17924dbceef01f63bcc0b8843b1e0d084e065801d03f6084c7118eef02de00ac6408f06842708241088ef9042635740658ef3037a070477883711dfe3bf41af8e7b1df23bd477d82ad051a2caa27ec7130e3646f43c384fd03fa08241088ef51df209d4145828d27923bea27ec2512b7e1764781847710f901f677981c11dfe070c78481bd1de2357406e807d04a2093c0a985d9063e3c2c8cb847b05961c6463d876f0f6e03bc27e407d9de6070477f81bd1de235741098211136e3be2015ce231aba03b40b78b791e16054c1048ef5007a01ec374871100fa069c0e3802b272e053a5bcce2302de03b46ae81a7127a07446b38001000600f48d18ef5057e0b1403e8efb16f23be26b3c16f1aba074407681a71ace01ec00493d89acf08540328d5d034e03b40e8922123363bc416581c71dfd35867118f0707c613bc6b08f089ac703741278085819602126aecd5d1dde032c06e8d631c4607ec00e895f049d358e6ae8eef01ba3bf46398331113d357606e8d67063e358c7118d5d042a05bc7858ef318e606f40e1820927a24e5c78495bf0bb23c0c2f284f508ee1c6c3c3841a9acf032c06e824f003a08240fd8c731c45358e6b180cb049605045c58efb04ce4a5c77a4d638196037404282509abb388c0d380dd04d209ac77a8efd1df6227c198832d063e3bbc77f807d1de606f49e48ef1272e0a748cb8ef90e260d7c3b8c7250315054e06e82512b7e3c0c127831f0bb2069c06587711aba3584784847712be3bbc27a81529ac307340e781c31dde01f47794d5d83f610e402894390f1e27023b8d5bf1e0603741288f07049e0c7c2ec80cb1aba1dc478481cd03863bbc779807d09e2217c0fd871b00a61e1ca648f008ee356fc78180dd049e11dc2768771137a05747774d5d9e0e072c0e78eef0a363c2427789bc9903388c0d382091dea00f46398c811dfe07040e581c7039e3bcc77793971e1203b4277807b230e053a640ce23041231cc1088ef904260e1c6408ef3037a3bc44dbc371136d32061088ef905860e1c711820918e6023477a803d00ca069c076919b19023c240e6807d1ddd320623b920b1e0531ce1348ef48ee313bc0d380dd04a2093cadf85d9063e3c0c0a9c1530e361e1c43e43e39e0e4eac0bd81bf1de508561f18ef3037e)))) (q (q (ReplayFast.packedGroup 6 0x89c0838031005e109c27591c30aa70c7c12942f38e4e1bb4214893883b71cac3b7874d0e4e4724101832104ea0904172928e80f3089c0838031022e3bc404581db0aa601e478582d305be0b6416e8efb1dfe3be477b815306be01a417985551e061d5c784878d1e0a4acc23991928aab076c03c8f0b05ba3bdc2aa82d91df2080c113801b019a0b4c77d85870bc2090a2c3c25f0f2915560ed80791e16045c77882df1dfe0b6477c835f0aa6041c1b8c7710e750bce0ed80791e160b7477b82d91df2080c1698efb05be3bfc08b8ef1044e17641308b610e82090a03cc1db05e63bec16682cf1df23bdc2aa873b00f217648d0891904c6388a03cc5550e76076c1798efb059e3bdc03481171de20b4477f82cd1df20d7c101811906e2154c0458227132247e42c38f030bce50ac48c8e2300f2280a2c3c1db05e63bec1678ef7022e3bc41688eff059a3be41af811906e203840188427225e3c2436885df1935155608b8ef103b60bcc77d82d11dfe0b3477c835f0aa6041c3b842f383b6038408d8119006200bc6ac82f31dee155478185f5084e056c129455585e63bdc0a985551c4609ac77e81171de2046408d8227005e0cc448d82528aab076c06692d685e709840a9855303b6045c778808b044e0bcc784847b0aaa388c2ef80fb1de601a40a987070eb224ec77c82d70b0e3bfa2aec1530bce23c411c8ef48aab154c46442f382a6089c00d802f0aaa11e44c88f030bb210a42188f011c46199c984897d0de21d643e682f3246e185a2aac06902a6154c08b8ef10116089c38387590aaa3bfc2ae8e2301f63bcc2c3c6671ee515762a98069022e3bc404582272376076c07080310aba2494781455d8a26109c2ec86fe8aab054c49f455383b6038406681171de2089c0118029016e03040da81a903663c247798eff259603ec91582db1e16388c77d8ef704be154c43c8f028aa7003432541db804600a4006858701c6076c1a0c1031de5076e0ed8f051716045c77881a90aa635740148023001a161c07180e506823bdc034808b044e041c01780c50e5224ec2ae8ef88aa7155478583410bbe3bda0edc5551e1611d40148023001a161c07180e503b63bfc1a08ef700d2045c778808b0232089c08389671e06154c0ad912f076e3c241ae81b523264aca2a9c9671e0615547858475087e35740148023001a161c07180e503b63bfc1a08ef7022e3bc408d8227020e00c421385d91906154c78449678aaa3c2c1a08ef70bce259a2aac58703b63bfc08d8119022e00c46ac94410cbe17649738f0312ce3c144eb94750aaa1b3a4b3cd5d0052008c006858701c603941a08ef7022e3bc4113847112ce06a477980fb0db2388a641c069011606d48d280c5063e1ca46414d5d8052161c1a08d1f1ded161e08b811b090211f42b641db83b61ca408b8ef1070e0464017858716c306cc0838b609a3f003413082631df6263471149d7889a15cc2b3478da7822ff23abc51317f9076e08c81db0dde045c77881b30116089c1a08ef700d21d2c06280290046003423780e30f1a3c243ab873f070e00bc081925b01fe3bcc77d8e230776097c17a86650cba17648d085868f1b11dc781810513ae3bea3a5c0230052003407291d083b7045c77881b3070e04640838023005200bc0068f0b0e960394071847f090211f47818f091e0a1b440ed878d100a161e4b98ef883b7120478480bb0e521ed40c385870b2e076c8938ef2900313ac28988011e11264608c811708f611e423a8f091e063c1489789808e973c2c08b8ef103660e1c1a08ef700d2022c08c8227020e00bc4b98ef904060d7c3a5827b0c423c145c5899101892e2e018802300520034237923b08991d2e083874b13231ca40c5497386d60a221a0c95f068117d62f685f50d25254e1ae82889237356468a8f0b08f21764045891b0db913f60178250868300bc127422792e60adc017824f12e6089c78582cb09f9089e4b982b7020e00bc113848d091e12247818f091e0a254c12b831f06823bbc27a85e5224a20a21a0c02f12e60adc4a982571ab2045c08d8341067a3bfca178b8a92a7089c2468f0309123c141ea848f1e1225cc06181070062006c01180291ab2176420b877f0e4a254c1ae919f2566345408f8ef092a7089c2ec84891e0a123c784848d1e0625cc15b8107005e00341448ef905863bfc1db8953063e4c44777422792e60adc0118029005e00340718d1f05123be41618eff04a2089c4c84d1f80520adc01189730062006c0178d59233e13141288d158bd6567a4b9c2b7004600a4017800d1dee0b2415d82c11e163bec77c89730506491432f49739dee0b0477c82b7005e0a241648f0b09123c142468f0307aa123c78482c11df20b1c77f80c3020e0d741b28ef125661c9c8dc897299074acc1ae83b6926306e40da81bb1dde3bc44988efe990300340b04c7b88f211d47818f05012e1fb25c5c2c31df12de612f8204936f0c5408d944a92df123400682d30042263242fc2df0bff00342f8c3bd07690fd616991d087c703b40bd920c87371d0c8ca87870dd2105c003808084ef49ac77e4245858a09da109d2091e0107460b88f06810b082c14e8282805710e49498f00801b003477b802b1c46091477d89190056388c07d8ef307c63c1c0e8871b04263bbc4198171001a3bdc42f80850be1) (ReplayFast.packedGroup 6 0xc84240847d1dfe3bf47848f05077a4a8c4564617818a3c0c23c811d1dee179c03c8eef0362022c03382270e0e1c248bf87870aa6185c77d82610aba50ac7118013000a10740a5919a8c2f01e4777811d1dee154c77e83211dfe13f42ff4553818a3c0c23c80791dde06c4113808b00ce1c243c3870722fe047477b85e7049113f60628f0308f2047477b85e700f23bbc0d8808b00ce089c18f82570e0e1c248bf878704934b0c1244257818a3c0c03c8eef020e008c014800d01ca038c240847d1e124c44782411d805e047412b8153296a3bea12bc183023a095c01784fd05aa0b6c1678ef91dfe3bec2a9821289fb047427e4257818a3c0c03c802f08f23c2c16e8257062a12162628120829f031478180791dde022c0d88107044e470c2788f0709ea3c2403387070ede4c140a783968427031478180791dde022c0d88107044e470c2788f0709ea3c2403387070ede0d7c9479305029f0ee49398ef2823b01e40628183023a0b742f580310036008c014802f1ab21314637824e823b569c04385f70d1a0482062c4311c46084c2ec811d063e01e47778227004600a40628ef706423bfc77e814f016e06e40d581b1028e3c247798ef109160efc1d6922b1df23bec101825f048646543748082829f01e4777811d018a3bdc77e83211dfe10c4711814f0426176418f8227001a0b9424285f58be23bea242c4311c46053c10985d9044e054c12f839d925a1bfa172c2d105ae3bec77c815304be24ea062c4311c46053c109811d063e01e47778067005e17cc8ed8bdd049e3c2c77d8ef905b6199c0a9826b1dfe06dc06293d307121d647ae414f926a11bc08e831f00f23bbc0118029005e0034172814f275605bc49e8ef31e16251477b83211dfe0b7c08180e285cb11bc08e831f005200bc00682e5019a09ac1318efb24823bda172c24f05c9053e0a780bb0105053e2378107018201e477786e90e22053c275811d001a10bc78384ef1e1209e477d826b073a129c2ca439d8de21d643749195017611bc109811d004600a400680e3073a3bdc2f982db10623c2c77f8ef900fa0e24062439d8426176408e80791dde008c006832123423bfc9ce8ef884f301e4777802300520034242421380f23bbc083803108fe109c275842f0862388c9d58279018202ec0a79187042509e6018847f0862388c2148f01007e10bc03c93ab084e13ac7778107004600a4006839d1e1206e40a782792246039407786ef01c63bec04082cf05c90e7623f811d00f23bbc0118029001a0e7477d8485a59a041477f924106423bda1cec47f0862388c03c8eef004600a4006815304d609e40d581b71de63bfc08192cb0c2d0b961318ef684f300c423f842709d601e47778227020e09e40a782e50f0109e608e831f00f23bbc0b78efd1de609e477b8321252a3bfa13cc02f04a505460b78ef2823b11fc03c811d22461bbc2188e2302a23bdc13c8efb073a4eac21593091e010e760a981e6842710bc214821284f300bc0068485059e0e720a8c4311c46047489186ef0e3245fc11381d102a23bec05d848482a3089c131815084274eac109415182a201fa0e8c25f16f205460028240823b01e47778031001a35642fa8eff03a203040dc81ab036212147848ef31de23bec07d811d023e388c13c8ef704be054421392e70206185e3258f0a82a301e4777810709d614049d5815084f30b6c13c41d180f23bbc08381d08beb01e47778107036e07460a681d11c4610bc9d545e384c624b48d241d181f610cc0e88ef2890b01e47778107090a0b4c16782d1059a3c2c77b8eff1df210bc2ef859122fe10c438c8e2327564bc22c0c7170b21121603c8eef044e041c0118029001a038c4c680e50202388c779816f035605348d182e5a24600042f1427980f23bbc0178d59037206c47848ef10abe04742fa8250818b023403c8eef044e041c014802f001a06dc13c8efb05ca3bdc16780c5248226340808e231de605bc17991a3073b31ec78585f304a10bce167802f18d9031613c8efb05ca3bdc16780791dde06dc0468067044e00bc237848b090a123406287071e123c14785876d0f6e188491686d1063e194c2ec825685cb01e477781b7011a019c113832105ca11bc245848d018a3c24785876d24590b9603c8eef0642080c13c8efb036e02340338227020e00c40118029001a185c3a4876b237609ec1ce86491e160b4c4b780e31c460404779816f1a3e462213cc0791dde06dc0468067044e041c01882e51e0a09e477b832105e6185c3b591bb072e4c3423983b91de6155646a8f0885e711bc245848d27a63c242aa8f0a84f30bcc778811f023a01e477781b700ce00bc6ac85f504f20384237848b091a095c9e98f091e160c7c2aac76f245909e66ac82f31de2047408f85f505ca3c140468031005e109c2aa84eb08ea09e4785831f12890b961798ef1023e04740468031005e356424285811dee17d4213855509d6154c13cc0791dde06dc113810705de1c4c38c9123237a1dbc3778397073a4c3477980fb1c461cac13d8279000a0b9403f472b8c924d5c7854581890a0bcc77880791dde06dc0468067044e041c01882030642185c3a4876b2376478c1cb839d05ca15849258f090e7e160489182ee8c2f46a48e4815525421642179c0791dde06dc08382f30315155603c8eef036e)) (q (ReplayFast.packedGroup 6 0xc7c77983bb1c4601e4060846f001a35642ca814f09d61ae425e93971de2222c8b287130e321c943b7818b251e13f20aace2300f205bc0f5414f88de00346ac81550b2904767798e23018a3bdc237800d00f2356408e8595029e05562b08f0508e23c0c2f9851104a1053e0068079272e3bc4083835d128e0eda08ec00d220d031603c816f01760304061802b001a1f9ca4e831f1dfe250c1db83b906ba03149cb8ef1020e165c9968b3125821cd42ec915c820f0304237859509d648043f540c588de00340718d5906c6158478284711e0603142ca850b25ce509a062d32d2582157c973407985ba0b7c77b949d1dfd00ae0628f03023a3bc4015847708e2248c784402b823a3bc403c8eef044e041c0118029001a00ac78481ff02aa053c78581db091e038c081926d01fe3bcc77d8e2302de52c20a7c02b1e12055408e8ef10046053c9368efa829f031478182571dee179c0158f0902aa08540ff80791dde089c011802904c2053c0d593131de505560ff82571dee00ac784811d1de201e47778227020e1584782808f02aa080c78582df1dfe06dc91e420382aa0474778802b1e12158478281ff04ae3bdc0628f0300f23bbc11385e716a6492477f862105ae3be20aac0e103fe00ac78480791dde041c05b81531df609e416982cd02aa3c2c77c87130f1610720ffc2571dee00ac78480c51e0607fc0a982151df6038413c82d3059a3c2c77c85e70b22521420e41ff818a3c0c03c8eef09e23c1c275802b1e12008c01481ff03563bcc98980e1242d07fe12b8ef7018a3c0c1238eff03fe0b4416b82df1df63be4785808d0406179c130943083ff0bcc12b8ef7046e3bf418f82471dfe0314781800d0bc207fc13085f483ff095c77b811d1de201e47778067044e00bc49d91b31df207fc1b2913b075a3bd49d8828b077245d477d4237818a3c0c12b82371ded091e0628f0300f23bbc12b8ef7064208de11b81db0bc201e4777822700ce46ec8e491b904ae3bdc06282491e0508de0158f09023a3bc417282371df6033412b8ef700f23bbc0338227003646ec8e482471e160b6477c85872495091e0628f03044e179c1308246846f095c77b80c51e0601e47778067044e0b4c1668f0b1df2179c04682370b21095e0158f0904ae0b5477c82dd1e16023411382cf1df6054c03c8eef00ce0b6c77f81b70e121e4420ec11d1de203147818561100a3c12179c02b1e12047477882e5811e248a12bc02b1e12085408e8ef100f23bbc1138107004600a4017800d2626120477980e3035603fc711816f0ac23c140478702842b008c014800d01ca4962015c02f00563bdc10a82db18da00ac77b821505b601e477781b9018a3c0c27a811d1de2089c0838257238602344df8ef884af00bc12b421580563bdc0178eff042a0b940a98efb059e095e12b85d904a10b9677f80c51e06041c03c8eef042a17948d4802b1dee06e427a8067044e470c4c18ef905aa076a10ac02b1dee0bcc77d8153063e01e477781b9018a15ec08e8ef1023e00bc129824f29362d8a015c0791dde00ac190841d1dfd00ae0158efb018a3c0c10a8f0b0bce0b9403c8eef037213d4113810704ae2cdc8e1441d80563bec0628f03042a3c2c2f382e5001a0c7c2f88efc85cb031478180791dde041c16682d11df23bfc19085810bc908560158efb00f23bbc0dc80c51e0613d41138107001a0b4c3a581db238608541908ef31dfe0f0499d41db823a3bc4017808d03b63be210ac02b1df60b4c3a580791dde06e40628f0309ea089c083878123863dfc18f832110be3bfa015c0791dde06e40628f0309ea019c113810702a6085471180fb1de6107478582e50f021c240b8878700563c1a172c02f011a3be41728d28883b054c03c8eef0372031478184f5044e0dc62f38261029d0b9608e8ef1018a3c0c03c8eef020e0d741b28eff0642179490a930c842b054c03c8eef0372031478184f5044e097c109c5e1029d076e0c98288829f4ca44ae841c823b031478180791dde019c113808b03620b9477d821302a6176408e92231e1104760a78eff00520b940118213023a01e40c195a7018a3c0c0ed84711e0a128c2fe41db829e3bfc1728efb03b600340a980791dde06c40458067044e041c8fc872506e20c7c10a83b686e3022c08e8ef700f23bbc0d882e51df6054c10985d9044e09848d2414f85ca3bec08e8ef700f23bbc190814e85cb0b94785802300520034169874b06e20414071437185ca3c2c03c8eef0362022c0628f0300ce089c2378489091e1c247828f090f0e154a109c2e51e1601e477781b1011603147818067044e3bec0a983710e121e1c1098489091e3c14784855387aa13d420a4213801a0b947858efb03b600a4011821286e33bec0ed82e51e16008c014800d08de084ea1380e2829f076c0a9811d1dee00bc1b88213029e13f64a98ef886e301e477780230052003423780e301fe040c711949d1de5076e1728f0b023a3bdc03c8eef0362089c08382df05b23bfc77c835f03b6062a172c11d1dee01e477781b10116031478182270bce11e427e83711df6054c2ae85531c460c841728efe86e313f40628f03023a3bdc03c8eef0362041c16682d11df23bfc1af832106e21ffa27ec0c51e06047477b85e700f23bbc08380230052003427e861701ca054c12b80e31df6) (q (ReplayFast.packedGroup 6 0x470493593aa848f02340a980fb1c4601943a287730f121f0432781bb03660e547848ef104f61584009898b1e09091615b82dd1e160b6c77f80fb1c46054c23c847b1e063c242148f0126121bc43ac8f7305ea3bcc0fbc3b911a907ae07d8e2302a60234032802b0c423c1448f8f01007e01fc37486f10eb2199c7b982f51dfa3bcc1dc926b1dde06dc3e0847b0aa9076e038800d235a3c140f581db1e0507ae038800d08fe07aa0edc071001a076c784848103d7008407141db80e2053c07d8e23001a008407184831e16177415f8931235d053e0a78efa83730b34638415597ba45ac159415193e23bca0a7c0fb1c4600ac0068021029e176412281511dee095c9eb82771dea00f423f8f030bba3c2c03f8489091e1ba47828f090efa20a477e84f512f225c20a8c14f004200342ef85e11e163c0c1699232829f03ec711814f00e23bdc13188af01f6388c0a7807300e23bdc131806f104e055435b834900de3bbc07d8e23001a054440c41559dfa053c0aa80d90bfd055607d8e2300e23bdc131806f03d63bbc015800d1dfe570c1638215036e520c4f88efd1de60f0c8e0414f804203ec711802b001a35640a7826304d2091477b8ef51dfa49048b5820906660cc4237832903d60f6c78084211e064c0412394cb1de5053e1728f0b004203ec711800d05e606e477b85fb0592053c92380e31df2055416891a11dfe1cfc8ca87b50dd2020c0ed8eef275606dc190893d0bc506e617982e51e16008407d8e2300560034920846f08423c0c23e848112ae3c1478481b922d63bd41d6815f03d506e607d8e2307aa4e2c3c1876d011e003418f81b90dba03b40f58ef3067a07dc99d42f3804200341cd8ef704ae0b3c9eb8ef504ee0eb4179427781f6388c01580ed03d609dc77943b7a2ca09421d6c0fb1c4600f4237802b001a403403f8f050dd2121c3be8f09083621f44bd897087370b94785802101f6388c00682c9029e491c0718ef902aa0b448d08eff0e7e46543da86e907363c0c23c86d8873703ec711808300fe00fc0ed8f0108564eaa0a7c2c9004203ec711800d01c211bc0a786d905e71fb4781414f81f6388c015800d03d6053c3c2917f257e057a172c02105c9091607d8e2304c609a477b93d71de90546a65815081f703ec1798efa81f703fc12285d908623c0c07d8f0b004201b4015800d090610dc0718f0105ba0b6416f83d11dee3be477f843b04c246847838743175e1e1c77792c50831091607f84311e06091477b85e101f63c2c010806d005600341798efb04c2120c21b80e31e020b6416f8ef91dfe10ec8d08f070e862ebc3c38eef258a5322179c0fb1e16008403682e5801a0312029c05303f5091607d8f0b2af6007407f81fa847301448fd40fb81f6177441940fb886210dc07d8ef704723bd412e8ba2847310c47818479086e3c041e884170f0a45fc07d8ef701fe01b400682391df6091477c89192341091692382cd053a125418340fb85ca21cc2188f0308f210dc78083d1082e1e1c07f806b004203ec779800d27ba3be416282f3140e1c240a98efb24820b3c9eb849504a20914a6f830685e74f7477c94d729a63bec1568ef504ce0a3459942e588623c0c23c84371e020f4420b91b900d618e401080fb1de601b4015800d0bf60b940288209006a16fc2fb865b0d6e3bbc8b58bdd22da06ac77d8ef91dfe054c4c142e58c7210c42fd8f0308f210dc78083d1082e46e407f806b01f63bcc036800d1dea50e41228c6b17ba20c477d849502a6199c13388b5140e0afc8dd4245886e1e3c77a84311e0611e478083d1082e1dfc8de80ff0042003477c896d04024904167847d092a3c14183828b04890926124819484f300ac64041b9837206ec39b4257801a0414920424986ba4c32123c16f12f508de01e80e507c601fc779826502023bea113c25f0576054c015800d0dda472404181d127560c7c0af42159dde06dc493420382c2057c27f85092af907fe9dd8ef083ef3bfc1dc920283d707ac777802102a63bec006807502aa1fb478180ed1de603940ff81f703f24704784851b09ea20bc88341ff82a63bec07689651de507ae0768ef302a63bec00693ab12ca47020aace2302a63bec05d802b001a0b4c16782cd1e163bdc77c85df04c646843a1878702aa3c0c9c5924307360f442758f0102c210d49d541559c46054c77d82cf1dee098c1698f0b0bbe0b3477c91a10e7e1ed41688eff02aa076e015800d100205820aac0ed1de6054c77d800d1dde3bf41e1815523824eaa0aac1531df60b3c77b82d11dfe0c8413182d31e16177c1668ef923424654374873f224602dc0a680030101053e00680e50042054c77d83f51e161fb40718f0308fa4e2c1ea8f04823b06bc9e14107804201cc006923b1039031608283f480f33bcc711816f0176030406180c500e201e477b8efb0cde3bf40838eff04c627cc18f9188820f01cc78184711e0a02ec06180711dee0364064846f1ab20c848db8ef5060e0a9c36785a108ba12b2062c021001a0314169925a80f301e40b780bb018200ac006807100e63bdc78187e7293a097c238831f1dfe3c1404189430dde0ee42b083b70e6a4e5c778835d1662165c08340c59de6388c77d816f017603040628ef7023a3bfc1dd8155063e053c2cb85a31f6207a4783800303171ccc37683e2829f) (ReplayFast.packedGroup 6 0x54662c860918bd053e03881da829b211c471410787fe15e207dc6350ba902f63438689226502166488375188901f63098b8880f314a4224402b839e1652009c0f9015d003616f93b4801704e47cc4009907e23941c7839313f90016169866f0611000e2309365003e4ee2000c009063e000c77b8001000a2e845cb400980263bbc07d8e2300163bcc0b78001000a0394015807d1df60ae415e8ef91dfe079c9dd86e924523bc2001cefd00263bbc07d8e2300163bcc0b7800501ca002477a803d00020b1c77f82bb1df60ef41608ef9000600ac1a8831f244207fa004c00105763bec1608ef9000a03340424001800a040c000800500123c140068f03019a041a004c0131dde03ec23a8473001100360098eef000a03ec23c84770206002678580791e11000e07d8e2300fa09ac77d40018002002477b8003128e03ec711916d18e5000e0048ef70002004c77780fb1c46000c0b78efd1de60cb492e400380263bbc001823d0017040c00240038002002477b800b00263bbc00280e501f6388c032919b000600f48d18ef5063e0032005c08d01163be44df8ef08013004c777800501f6388c0a780090002004c777800501ca03ec711814d1df6002c1dc81510dde1bc405e87350eb23bcc17881ab070a231a0a8c00902a102f61df8efc8017002400080131dde001405e800b03560d020a8c00501ca03ec0418e22801700240058004817b004c777800501ca03ec711808d011602f477c8ef1295a46220a6c0090002004c777800501ca03ec71181011de606ac8c48efd063e0ef40a6808d01161f3a0a6c0131dde00140808ef30356002e07280fb1c4601949084009800a033c06680c71a3d0006000807d1df5000600280e501f6388c03280131dde3bfc0db8001237647243e086e900123bdc19081d08013002407d8e23001600f477a800d84120014066824e801700240098eef1dfe06dc07d8e2300ca001407280010f821ba4066889f029a3bd2000c0091dfe004c7778005019a0234000800b1df207ac77a820b02a2003437491950426227c77b4213864209020a8c005019a03ec711825f049e3bda006c00501ca03ec711802b001a01ec081815083d700240098eef1dfe03ec711826503d63bdc190889483d7349c004c0091dfd053607d8e2304ca0014072807e801307ac0048001063e004c77781b7000a039407d8e23029a3bec0808ef302de4f64906414d83d6022c7788009063e004c77781b7000a03ec711802b001a040c779816f029a1c643b7824883d70c7c0098eef036e001407280fb1c4601948dd91a900263bbc00280e501f6388c032802b001a040c0828ef31df6481c98289891de1076e10483da82a71bbc904414f82de0d0203ec1050009004e002810504f2004c781850701f6388c77d807d1dee089c399827900263c0c2898f090a0e3c1c77d80fb1c46001407281031de605ec0d7859903d23bf41dc83bb1dfe0cbcaaa40139df601f477b82bb01f6388c12f827909d6053c374877d232a178412180130831053e015800d02be03ec7118efb00fa3bdc12f827909d6001407280c9018e00ac6ac86b9029e3c2428685031e0e08dc03f8ef5007e085488f83db1e01053e15d80fb1c46097c0028477029e06bc1a0414f800a0394109407d805600344af815e804f14b42998ca8800b07ac0028f0300e6053c0ed8ef7057603ec711815300ca003423f807d0042038c16c8ef9011a09148dd86ed004d091603e80051e0601cc23f800d0042038c16f8eff037606cc784892b1de108f60d58ef280fb3c2c0028f0308fe07ac0a781db1dee0aec07d8e2304be054c006842f044e23243aa87dd0cce177c325807d0ca20e4477f4215805600340af832b1df907ae0028f0300e6053c0ed8ef7057603ec711825f02a6003423781eb047a08549d58eff273a3be41228f0b08523c0401f807b0dd246542ef91a0848b0914784814f03b63bdc15d815301f6388c12f81eb047a085477f80051e0601cc01092ca848b053c0ed8ef70576054c07d8e2304be07ac11e82151dfe00147818073001a11ec2398f0b1e0a0b7c8d6423d800a22fa0f5c0051e0601cc07d8e23029e076c77b825f005600340af8161063e144c784847b08e63c2c78291ad05b23be492591950dd2009e9848c7e800b00ac006802701820012013c0fb1c46053c0a981db1dee001e15d825f21e1001600292c5000a01bc0138471000e3c12013c14f03b63bdc15d80fb1c46097c0a98212800f00348d6814f03b63bdc15d80fb1c46097c0a988791e160b642f08ef923421d0c8ca87870dd210640038b78800b053c0ed8ef7057603ec711825f02a63bbc77e80050bb2009c78580210db211dc78480790b4e07ac1228eff047a4b2a122c25f06423c5439f919522461ba4177800316f107ae27892751e0d009e07d8e23029e076c77b82bb04be054c43c40059dde053c0ed8ef7057603ec711825f02a601940138f0b0bce11e41b88873236646943e0800502964fea013ceef029e076c77b82bb01f6388c12f8153001a178443988a5235e469c7828f0900f2009c77c91a1232a1ba40419309275610d478040279ed64c5c013849b28fd076e0ed814f01f6388c13582dd1e16199c15b82dd1e160b5477c82db1dfe07ac0a980fb1c4600ac0068245048e1ba43a880831ee60bd477e8ef30772)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f3c08a842c901b0f64200844c885b285412841158d6e045421c842d00a2531440685f724c61b3431b868d0b7e138c2064115979e206c08a8315041201440fd80cd10624f4240dc05103f60144104806d018e206a418d34f0465206ea038232901b20340289264901b5314216940a8e3b015c11942c78e3a0dec163480586f20dd4552480199d6348c68c85271a0d1ffe2948cb28fef01c401a8251049e13149a747eb89121132242c19309090d8e04a883a84df071c1b1826e8e2b03bc135945d26110e3638a838d15951f9e3f38a6f0c0a29a23f3c6070c262c6a3eec383070229da3e7c0011f3a0a3c7d047bd846e26b409689ea8f730e0c53f4417882e2b241bb8a8a8f6f342429a8d248f6b3cc483d828f20ed1ea60e581bf0792463a3cac03b01da05d403d4791811a0ae48dd45e596ae2d742998b548bc717942f147818c6a1e04a6f94068f1f1a2c34785f88f1b1b742268789847a233225dc4bb02691e160b88e3a8f031e042e744c9899222dc57a8127186d1e069a0822b0bad189ea6f86268e2b1c541c6c38d15be0e4c55547718ee233f4094812718691dc651389af025a27b21c6c38d07122ada3b6c68f062a189a3b5cd230a6a341a163c38315990b0e16382c320e90ede1ad83b68eaf28ec50981dd13591d3621a842929111d2e481890a8e931a2c342869113951d0e600837507062b1a3a0c68f0d161a449ea94e51a5217e21ffc3ff0ad51cee39d873f97f20de454c473b87060dd455e46a38d461a7463c409d835202722f8c1030be1092618a8248883b06a420e418b807e062a109c2c704251cde3538f808e6303e436d42458d6a0912002c10500091cae4518a4a8e33039c849471785fe252a385c0391a591c1e35a89168e0705b443346ff89da2102330c6bb0cc11b7e318958c8dbb15c499f46d9862a560a173c211269101a603482e68da303bc98d469f82da3a22330c69d0d3d194e02d9154813b03a404e458b826a04e402e9346836306c42c5464f851e1cc230bc067036e1c1a2ffc1c7273917d616d825482a312bc3469505099d052646f85f5189217fc61f815118c6052463085f5189217fc61f857d0ca5052630b8c630bfe30fc0a48c5f0bea31242be859b0f72440ca6d8c590f7a1ea44f4913d09624a2c618461797de45642ff8c3f18c617d4624857d0cc117fe0a485ff0c2d167612893d70b7a17420a4c5f5029230fc6248aa10da217d447386d903a223e40e98149187e193c624859d0f7a1fdca4a8c61069e2fbc4f4922705e630c236cc149187e193c2fa8c49070e2a84631857d23aa20343df915f13d1142e31882ff0a1656320a4d14918c217d447388fd11fe571c24184a902922b14656804511f24f34abf46d38d5e542ca1e948b05ba227a368c57d18c505262bd8c630d3a052232dc54d26d1193e2fa8c4902a314bc4f441498bea054427588fd11fe19840a48c5f0ca6318432d8c31096e15c49b0934726d2017420183f718a251fc2b586030392044462c8595297a123c2458ad8829305442fa84eb0cc231244f4852f029231843b286b317de3f240a58aa103b23f1c0edc1c303b505262fa8c490a5e440432787fb18261efc0a446618bea31244f4852f0cc2153463091010ff61efc8af8aa08c9f318c37386390c9d1986618865b8bea31244f4852f0b361eec3ce8a2326f1194e2fa8c490a5a44dca4a415182a227a2327d5c711cd05460a885f51892318c32788e70c62571c31c86d31cde203461887bf0a6a166a327cc3f0c9e31448a48c130bea31240f08c6318c20d6c29c9135100630c41c39359071a12d435c8bff062253649a793dd06d1193e5a491490c26318228fc55f0a3d054661f864f18a2452463081510d6a108c27ec5b9287a17dc16e84fc8c9f317c3088b488437092c10d45f5894a317c2fa854f0c9d194631a862a8c9f129462f864f0beb17d4630464f894a317c3b286af1692182c62c464ba21e55d43b246498772237a30bd14918c117fe62f85f58c2a2d222f8c4830019179e1f688a88bcb179469886451a69179631e863f1a5d178e6998d390c7634da2ead0391fe205bc76b434b8d6a147a0afc34b02bd164625285508b0f1004a3845818a3e043caad432782960c9a2bcc25505b60da21dbc34706920b6c1db455d875e43322aad02b1fae05bc752455382562f4213dc06b04f5144629694948a1708bc119863123fd13f6247865e8947123ca20444382ee4a9a20ec17510dd106e34783150626501ca3844198802402a20bc38517950ffe0ca81c90ac90fd642583f5025204b44f343f59442049c61743ad8c7a16d211cc29d04710e6e23b859909da10543d6853a872b09a42e4808128de0fca0c5c18b0e150e46085866086e311cc2214341a62a20a2199d26128820da2179c6311cdd0bbe02a8b1485cb03d416ac055016109ee18084790dbd09e63538f812a8e4cd4406816928ed09de9a085d284af206c7588269209d092656e9387073e045c9ee834c848f16e4a4b42458b7e54fa120c423287908f6018801f026908de11b812902562a8a11bcaf1024e30ca10ac95b042a14dc29c8ce4844f340c682421592b634444ad853519d9079e0f38a3d144e149c51a41ff81da4f6a0f5d5af03d63d5c0bc8e5e83d705cc0b68e4683cf079c5158a1c83cf14cc6c441dba24e16520e8c2ff078d) (ReplayFast.packedGroup 6 0x233608787fc91971adc2fc959d0842197a36cc6d92b0d23261c1938291871aec9c183831622185453348b9997622361bf8b0c897f12fc44646e382961b8a3c4c78928fd22b69ea8286915703d41e547d18632556a3e1c7c30fa216d2452c6cd0569228e7bd858a907f34a415846e5837e059207bc0f706151446a1b86e50a21005e00b883e86c7005c1b1484b802e212a40dc017103510b600b842c842b005c10a4653802e194a3c0c0170f01189e00b86268edb005c3b645f1802e17c22ffc0170bfd09de00b82768837005c20d4893802e52f2446c01729c5221600b914290c3005c8d643db802e0f6a062c0170189003600b800c90b7005ca9c4857802e31ba429c01726810c1600b8304909b005ca794843802e263a41ec0171ed520e600b9342905f005cadb482b802e56ca412c0171959208e00b907e903f005c91d4819802e467a409c0172461102600b84089007005c465471f802e501a37ec017281919d600b92468b4b005c9ce4545802e48aa259c01724890a2600b932484eb005c989423b802e4b2a100c017259907ae00b914081c7005c07140db802e441a01ac0170069036600b90fc80ef005c6874073941a0d1a038c32f126501be31b92ae80db549c224404380860a4c10080a30dfa09d2031c24b2a9900960878160804727ec0b0401781b2018c2a280d9004a018c42d807100de01b40f5834f002e20bc40c95451046008c03984f11f9609a472c407390b6018c0f5834f002e0364aa288231032036c012807100da3ab4134904c80470094039807100da412c1348ea8802f036c42d806303d60d3c01180170eca1abc11d813b119201dc47694570256233211dc06301b61d9434480d90046005c09a94c680ef036c42d806303d60d3c012807100de01b40118017098e14ac09d8077028650544498f5a83d7036c887806281b722b403140d981b2018a012c063004a03668a480da81af4fbca9840258ade0092064c3d107dd01de42d806f00da07ac1e1958a80c7018c44680630706210a031c0c900ee018c06d835712d201dc06c8b0e819301dc03180d70192008c00b88e301b625a409d823a840f41c4776825b213504de12c8d4481b3032406b81f30af6081c49b85252902505406c8023002e04dc430882b03b2512206cc07100de19d406c884d110a200c42b8387288503661c1915f103d009600b80250b4a08b203bc4a50ade01dc038806d004a005c11680d901920c1c0a1407780ee216c259807100de01b42d282890d9e1a1433f834d077a050a2d5c16f02d234f2144c85b00ee0a242d582a1270e215c42645ab8b4a01c403681428b4b005c012930b28d112ce25980770512204c2d5871e89670364064807100da005c0128307045a3b0203bc07710a60a2603b8839107a1694412885b1146194400b8023026a01bc03688a5051212cc7a88e41078605bc7b748a5824e4e0a144c017004604d4064807100da15bc14480b10c6e1b3c69e825b1af50a2642d80230ade035c038806d11560a240ca93870542050a144c01710b6008c09a800101b201c4036802515ba0a2445282ac9157216c038806f0d9e0ad4342867f23e922961e188a48ca31a5c32848a59752096c45548a3802e1694012930b0ca208ca412c85b00e201bc4528343073e209445185a50b57009400b930b00de01b4011813504663e640f586350b55229603b8838914701dc38f88398706236a38fc8a300da01c442d806f0046005c1a183c1073e04d47cc88248b4b22e41c288c2896701c40368f831c82097c7c241479f22391412d8f8480ef442c038806f00da20e42a1854911c612cc0a3807712c5051e2a485430a4a01c4037806d21fe051c03bc14b00ee3f5a259c023002e169409d937c828f1fec38f87f50f3a165c039806f12922394a2d814709663fac19088a4828f051c7f781af02f912ce2cb8023002e12cc09b8fac914b216c81a88a5078250ea472c07300e201bc0368fd7210a3a94845814702d612ce23b84b291c7204c41ec383103d20e641e88e30c2a20e241ec83d11c7005c037806d03d6008c09a48c992a225244648910919b01c49f08f96919301c40378023002e052c7ed813527c1231e2b8935c917f546c7d047b39cb2096472b458584b63f52259c5850f6646e496384150966134a45bc4f51fb502de05b920c916b14a449048af89ba55aa452c07300e201bc45248ad8a8e153c06d48a59daa3fca451c07100da3b0244ac2651d591f1e3e38a311779222e97b8117271207148b0487d95120e0c5e148798d1e1a2c34885fd29fe021a3a4c2d70e911006200954290e71d942e9c6870ba521be34386890a9a44ca433c5bd0412174242fca79165d212e04988f290770e0c53e46a38c1a20ea350c6a10d45211e2a488418aea13a241fd0fd09cd085635591e083cf08540f3483b99320dd462d483390663fe42398ffa906711dc23890008ed313341cd472583663fdc1af87690e4a0622418c35f190d0fce266804907e5206e349842d898a130c01a411580a207ec06693d1022a082421685eb1d9110b640d8bcf00a207ec066842d27a1206e02881fb019a4f4408a82090bda3b223fbc5290a662e22216c209298a08ca046c08d011e42ca08ac051041208cc08a8051018e07ea08ac5cd022a0b7444f820900a201b43b683f905ba1fda08ac0510412)) (q (ReplayFast.packedGroup 6 0x19565a385ed870629a22f5c0cd0b7b02ac15844fb804213eca38805f104614c41a644fb8c5a1a3c27d440b8042175c2e8840b10a50836347820c8b273b4c7d58175206d14c631688672af6571c11644fb8b7a0d34abd93d70ce50d261ad81f502723eac81b83f50c1a0c32106c20d0ba10746a3680212b8e17c40e8434786920d1c4339584829f16e435b869700424d3cab9814f09f6554a24bc531129a339a042c42d0ad901a60348085092e0ea42c9860d1119164e0348497010a164a24bc069010a125a2c9c865075112ae1bd8b46892f1aec30286130fce0dfc5b643a9997618345b542318066007c1184085875202149c388c315ba0e7c16c841f890619bc254884b07950ea603488c32b8e12ac3e343a5874a107a042c8c3094a230c010834b010a230c1798496810b01a446183a911f2074c1a184ab083e455c3fd87bf0b3e0212255c6bb0c0a184c3f38383168d125e03483a8883f2e743068d2a875316fc309860d0f32313a1d2c6050c262e921a1c2270c1a181448a89c0850f1e9c09a4069918612941438139118601a41d282f306850e9646183a5050e2cb409c43a5850e04e4143823d277212dc2b8831587fe04442b542879186126c1434295804207ac4aa80e2850f01a435b88c3050e0c441cf8add270e0c542558497052a44e41a68a0d0e0e4ee49774315850e01a4461831506874e1c56e839f06221adc2549139069a28340ae91150bd90c569c3839f062218c413f84a906850a1e46184a5050d0b861d283ca852b0084ae3865701c60e9c0f688f8850f0a54461806908460ea42c9802106960a1c2f64295918601a42f5841f07520c5414380dd050a0a52143c0210696125435b83ab03d6210c12682e10bf217041434315918601a41d48021069617b406e8285083e17ac14ac0b5045e1aec0f387c7062a17247c68f2b20aa0a5444e45ed892a008444243a980420d2c25482ff0c620ea434283130e821c722f5c41f11861aec0108551085e17ac1d58593897a164c9aa45eb849a195ca0945bf8b7e0dd41c08b2a8b7f2cec1bb8b2689cf032ca7c44e59d9a09a4831441f918e10d49b04315862a455c3e38ac50fea184c3e293ad29720de41c28b2a875323e41a181f3037e092c974434b874e0e941d5434385fe571c38e88f90cae4f344b94315848a184c570424594e20e0c5a741138ae2139a034c6bb118601a412283150caa0d2c08981cf0685044e35b81130b290d2e46183150caa01a424d85710f190c5635d835b118601a4122834b0d6e0084252849500560ea42ca824b096e15c40e695a3068e17dc18a841f085e1e9c01a434b8686230c03486bb048a0d6c1a5824d00420eac0e3841086971adc2fc85fb0f1e1a341a481cb02c2043ca09842909c90d0e46186bb06b601a412286b700e60cea122c4b50a820d6c3a782450cae0d0a122c4b50a821d3c211834b048a20221d5c49511e50e769af8806867750d447643378aca1b2c34941ff83220daa03ec07d029a184c0dbd54119dd05365be852d16fd04361b98bf680fb3034294853300f901a6461849500d215ec47286b711861aec18f839d0756079c2a885bf0d1e0cec19483371fda16540e181c9203204348668fed036e05342fb86390cde1b9cab688e6829b40dc7f6843108523b4c0a681ff21a516fe47286bb07560e7412680690d6e230c01084a90056038c0e691e687570e74034857b08460eac34883110676021c1a586390a4a1b9c64443ab873a093403486b711861aec01084a901c605740e791e6873b01a447286bb073a00ac1d4c595039a555a1cec8c30042108c2fd86570b2623ca034c8c3092a01a219ec3a9075501a6461833d11ca1aec0f3855106b6437c254849b0d6e199401088f100d20e7412594e5214a16fc335866f0e3a115a2dfd0e10bee207486e8621190a05221cec4a909361adc2ec80210bf2567484486570cde10c440e80e3216e3b4c96790dd034e03bc15d8473073901a62ec868f0b7e4ee486e847300d253942f685eb214a435c87082c50c42193485e40698d6e17641a28349211228340e59285203247949a290e1036a42dc03490a491e31adc478824d00e60eae1d580e291e30c441a2834907524b8219ec8c3092a108c35b88f1067a1a4419d8522867b23c4461833d11fa093447f85250c721aec1ad88c3004212a4071815d26a60e1c8828c8891ff108c01088ff0a3523f6478824d11fa230a478c8c30846209c478433d892a0c4421186b70d760d6c4788903067a12f42914903849a0c44010935311ff057447948fd88460084a8f868d26aa23ce25480e291e31aec1ad86b7004217ec1a283490cae12a497048ed95722bea473cb750c2632fa472c4a5118523260e4856a80e70c44039471d855e1c7415843b380c2463a1a1c699096a0ecc1ad8342876717cc2f5834b067650421a1c4b50686073c1d9857126c23db43d3815b026909161258245096a00840ad80350ae21e9a404c5fb0f1e4e7a3d3cf6909c50d0e35b83450686144c413469d8d9a19ca27dc68d0a1e5672207d1570fe61e9c881869d10121cdc2be83870c721e3c2fd840f25d2050427d48c39186183c30986bb119229b2298c5310a52287a089c56f0d3215249b493610b160444489811280e701cc1b548e386220dac506834c917b15f49f9879d1179236e1bf8383181d) (q (ReplayFast.packedGroup 6 0x184c52a8383164d16fe1c087c7070a21fa2dec3810c3d04562de82ae8227044c08a451181ea0ac2143c511050e4d822c4c637249914460c98575096e10442b5858d0f110c6e09c800085c30c6c602424790fa0b8412344d787062972269c35703a112e65a2838314cd12be087897687f70fecaa1432d865a0d2222bc82f2b61100e4dc860d14210ff601a88530d550ede186860d03b90d2695a8808865b0dec3d586150c1a3302170c38110f904565df8385153d044e1c08383150901a667c8cf30a722892031c06905c2018c08a81130b12100c2a4898509724a44125c4a72439044e034811300c60b8408a824b0c6a1624201898528721a448e783b6849725ac03441158aea1f2c03440638226018c3c780630c2a044c03483490c6a04545e18247870a2a8a08ac615022604541c08bd2822b01a408982e1022a091c10e83471a361d04095838113a9091e089806905c204541a385b90d2e0084a1c824707d60fe4196882310ae04ac1db84af0496134c38f87a3023e1fec5c8837522ae32821a4c06926b60b82196c3fd1152294208ac6b708465314a1e84932241018e170811300d2018c40483490fce14dc09581150b6619643a684570b7e198435e87f50f3a1f4c3a0821d065a189413684d7270e14442eb47418d7a1fd43ce875b2a2e0c722dfc54302723ef222bc4570e990456089806310120d243f3812b0a6e01a408a86610b7e18d427e45bf8d7a1fd43ce85cf09af0fac26b44fd87060e0452a411580d2045434b941088af2eac31e874086932e0c3048b84865b210c4044215879208042d8411580d2008418983110f321db2031c2e100d2085403185cd02261adc2dc81152aa218d422b8349065a0ede2dc86b70d2e50f42fc8421076d0cb603480630c6a0d2419691390a61115e03480630c6a13f422b82e100d2085403185cd02261adc2dc81152aa201a403186350d6e16e434b85bf0db113f603480630c6a0d221a3c5290a6e0ff2031c6b7042a01a4a05805f0d2e00841fc88230b72044c03194df1035018ea05805f0b721adc34b822d10ce018c1a3943d08460eda10ac0690b721adc17081130d2e1aec0109439240a212c1ad824707f2208c10a84fd077e07b401192e90b7f44e49c385be89fb50e421a84fc842b16e435b86970042108c10a824b2879212e03494390b72481408986970042091c1fc88571046212c38f811f172216fa27ed48b0d9a50e42d8842909f9212e35b824b00c6232c16f834490870dec3d54809968e18245a5414f8066053a3d5c7ab16e1201e31a86268fef037406583068fcf270c30489c48f5718245b6474d8e9a2e9a3ccc6350b7d0b8608982e10e0f1c1c3c7c6150c1a1d3e58c838318b5144631a85108e9b18245cf47418c122e920a7c031003e45a431a814e8e0f13ec30486548d470b3c2f5c105060d14c61b485be8a2316fc30a86a289f72d2c20dc38314d9102e06680e109590ff6519861513790ede35b95ab0342008c974434b99d618540a6c7f70299045602881fb022a4bd42fc4349862216fa1a3c5b90d6e219c031848d28790b8603485b902260d1c1708635229a026c25692f529890b8603483470b72044c8a684ad019a232c22b84ad02064f2c8f982e0868f11fc24194c485c34f2c8a384ac822701a408982498c5a4d6a113c5711201056e2998529199d055e50688cc829f008438f88530b9d044e0ab80690806226c346862d0d76053c1fe94090d0e056c205811282b7008420d869709f60eda0abc495029e1aec24d802102b6154412484a902ae02ac1708a0d15ba089cae382ff250a44541e54227941a1aec2a882270272425c0b081bf0ffa0d1c3068ac306ea2a7a1a3ca6314ca298452b851113250b860a786bb02b61544124815700d2126c25480ab0272008420d862d05c2571c17f87810bd60d2c15883cb069a0b6442595a685c3053c35d815b0aa209240ab8069044e45a427d868728e2101c21b853123f64e1c2df81390c1a0fd472782631f2d092611386bb0691055e034862d0ba21a1c2eb840709360b84850814f0042106c2548249203607ecad6834b049a0d340ab81eb028616fa126c2512af62f7a0adc14f0d7601a4010841b0c5a1ae4126835b068e056c3c0845685c318b401085d721421c7a126c6b9029e01a424d8021083618b4383824d0f0217ac1a5815b06990936034814f0e0e12a435c802122d213ec0ae81f303d60b840714227844e18343a0824d0a7226ea3a0c5330f5513ee010834b09f51c1e31680210bae1744203885302b61d320a8c70702a214b412647078a6614a4686860d17111b9e35e87f50f3a44c455c8c0b06e62fe22f5d3d127ba4f5c2f5440f8d7a1fd43ce84d71ad10936678860d16fd0546674860d16f9053e034862d28161adca0c84070b72008420d86970d7605441ad814f0db2092c40d415180d216e4126862d2816101c24a94190d6e570435d849b0042106c254829520360e9c207822d02a2219c12081e6881f18b4ae382ff29be107c4b982b082a318b4a05934f0952406cae08139080e506435b822d23f6219c9c3943d25d2108c215888b222a1ff40a889b115ea2a9c58085111615054635b943d084657048ab87f529c21e74207815115cd093635b8657049a17e2013c027196214a465541dd960a075c0ee8a388817043c09a805b0815) (ReplayFast.packedGroup 6 0x5cc7eb45758aea177c2f090da8aeb42142ee908c8abb476c9cd83ca8aaf155ca2f8e9b04be417a2abd07d112a4132164c2c904be22fa164cf9702d63f6a160c2c105923afa296d0491e5e0a4c83a452988ba4ee203dc2f5242601ea291c0cd01ba07ca282c03b0072000227ec0ed03d113ce24085b0895720d4099884487b312dc25583d90ad513a69c8889310ad036e13e80da89cb19dc26a44c1999614b4664418d831a30a42968c2a896b0e0c56740fb8e3e03ea255c4b718ea1042242c05b2981075e0eb834888374ddc6b4440f86fe295a204c383297110161c089d08807155c1aa8221176508de3de823714490fee605838315a10ede61d838315ed0d2656d81e1160d05661a4953b29ce32d2014c02902b10ebe073864e86b31a341ac43a5881216ec1fd436186c21d221cac4db02710e4603592b0871b00f41ca4389859e16721bbc17907210dce078898686b30f9c4eb434ba45e20e21a4cad5134e0784581434786fe483c54d433b80ba1032196d25f13e90c8e507837b13c902ce15280b285c3059449981bf0791091e3128a7306ee2a42120c38314c101de1c18628801301dc004861509fa1854330861514ad048616e8120831b14cc2948c3882a30e0c2de8a74801300241238077831a0b8431a881700ee124c25380630482182430a832d064605442f6432d8c2a182431a8021168e295c2dc862706f22cec412815886470e0c5308a6314e229a4a8c88a8848306341708635102e0024031832302a20902191c0090646310461983492a3222d2191c00907062bc457e8b2314da22a430683eb28162c62179c38315f90b9e1c189ac85c300240c682e1229a1c1a170c009031a018c205812105c21c1a120c3490e9e183420d418d8012230a043c383155d01e660883830fb501de004832d00ee1a6403c8637253d01e603b84f30d3200240318079096a1ad421180870aea1602043c40b0242541a03cc0770d76018c1a985d9001206342a48087075e0e242ae8079085210c440e8847218e432c17787ef1e72139483184510b922dda03cc549094e4324120901b086e3ce4766807902f605cc819911b1fd109062a48847243a10f2043c493094e021c21488f480f31aac76690cb0e32494485e407780c6002403c842302a201dc248849d064501de031807900ee054621194df0b7251ec120407780f2108c031800900ee129c249832280ef01e4211800900c6102c19d812100ee17eca9b82e7049d01e635d806306a6002403c8491093212748a6834b0676021c0a88431085e04e40fa859282a31274248844f0516021c218842f11663b4c88887e308d63cf203cc06300120bcc253849300f216e431a92050b9e026c05583eb086a021c03186a1001205441a38d6882a30ebc35d8353219a3cf420781a3071901e6004815100f10c8e19d808787520c8cad5808686470084a9b945301c50bce004806308160d2c090807905c3537c2dc8635049e026c2fd418f91b62c5c56a418d80124c7c2b886dd08fa1e320a8c6bb1416125c30787ff06f6310203cc00900c61a8435e87f50f3a1f14a7e8d69058e237c0a8860f00f240441f682e11881054646d8a9d06f6179a090c4830cbd044e202805b09d1002608982f30011005e09a803507ee005a03bc42300ed00262548495001101f6010885a804f064404240098012044c031802100fa1e0409c802702b20c644998484804f044c03e8063024200240a884a5004d01f6004818d094a018c35d835900fa15440fa9037061a184c09c94171f55063603181130d76134a0acc031003620e4409827d031a038a0a8c4a502a253f403186a102261af43f9910300421e0401894df0036056488286d70c7215ec216818f0d3a126c9dc8564831f00843c0801b29be10b401884b30936063c226856c82b3018c255860d16a1009e53d83eb02b250d401341598d421b9c6b4412180421e04018801b29be18c417f95c7093602c415892611a520a54412818d1025002608980630d7600841918781094a04e41ab81d100120c64090819326cd048618c84c102b20634090400980c61aec1ab81d103ea18c4010878100360e940fd813929be094c004800b25ee056424d84b301624b3c37a8a5b06e62972004c063075e07d42018009076e40ca255c50512190e96a6f8241229a2f748ed93808647044c03186bb06ae074419180630d760d5c0e884230e8212941d2807780ee0ea6342887880ef1ad479b885104fe01dc29181cb11ae0daa043c0870bf62f7442843a583ea018c35d835702720e241d790331f460c34309941686474ccc1d284a50752018c1a186bd0fe6440c3b184ab0c1a18141918b5889570ea445c86130955157603183890ab91d0631880210966038c32b951f0bf617045ee871c836f30340db46ab903a247c21e43a9875218143098b6c86470e3ca9686450bbe0c8c0a44113822618342dfc5bf14aa0e0452b45bf87061982089c5bf022519861c28b268b031ad42118541096a1604a9e45e795aa2b3456785e715a10e26031874b0d56184c473866107122d7a355c06316a2184c3a5466196ce184c64b4625870a0de45d8461f87da329a2dfc5bf2b8229eca0c83eb080e08b410482410c3e18945e38bb711522ee2312c83b07062a344548a7e8c3f0e041c28a99154e22a454b42418d6a09022dfc5bf0f8e)))) (q (q (ReplayFast.packedGroup 6 0x31c6e8817b0aaa05d447290891f26009408784eb0a0e140c842887f211606bc17886e90dda1df41b980eb258e1054840907521060f3c19f821900ba00d2178c0e5260d075607f8ea501f23cbc01c8103205603940ea90890a1a422c178920d08f315540ba8503095e3e4a178c8ed210a11e4286908b020a41e415f80ff1d4a019407c8f2f0112040c81580e50dd20bc43e081a9202923b60ea842f211114362869083020a41e407f8ea500ca03e47978103205611ec0d793a30dda4c220eac10520f20afc07f8ea500ca03e479780390112040c81580e507c61ba40ea908b08f606bc3e041d581ca041407f80f91e5e040c815850d21063a9401c83e303aa1bac37b9079019a0bc480a8199075e028c83a828b266d0bc637586f70dd21434841810520f20afc07f8ea500ca03e479780390112040c81580e511da0dcc3e0908103563f5c08b80a708a20bc2053c0a7051e4eec83a48ed88ea0bc62b0908683ab1bc43ac86eb0dee1bb483c82bf1d4a0194760904925e649c414b845103320bc4843901503aa4e8c2b0847b211514360829079057e03fc752806501f23cbc01c8089020640ac0728dd10852421423c843521120f8c37486eb0de20dcc3e086f70eb242040d781a90356422c80a8fd707b64124938829703aa3b0417843db822e031c96c8a0d0d720ce428683da91cf140c7eb48e5a0563a942aa817523163e4a3abca61167e049c4dd4627969a0e0c53741d783ae1d5a0eec1dd0c4d238e5da8c5c856309f415844e58b961e8c27248df80121dc246dc00911b920de1c18b128b0b16142ab47378afa20dc39b45a1809a234c2d048d987a611441b8952901492336295852713c521964328c54917300747a6486f90de2f1237dcb9911721bec5e08bc491732e6c37d8be08dab1b545724425805a109425f43fd8d2e0ff23ded40b0c1b10ac369453786221ef4471407d845601f2114c22b045200d2282c50524190e4e1c98537121e22e2299c5330c19232e4d289a313620e744d048b58c5a22d2373c6e71999230e461826b04c23aa2461cec504c641ea45fcee309de399245ed09109de3f62003c477000d22e65298393140922d6a9293b88f27144447c4791a8e216ec9dc432985ba40f468a83290751100e035808f08e246ea1aac40306aa303c10f8bcc83bb2c140ee81d9196d0d262a3876c83af0d240ec81d71971188e28381628a2b2f443118c2c88b30fb4808821d2b8e1c5c36f863904da02642da879308b109e6293857d096209e2286c50d0a2a447a155d09905561682075c0eb0f2122a609c8f76800f03bc00340118e221df427a84770022529a3b6c16302ca006c06581fa88bb1174aae45858b0a22a445982590eda13c472c48b39d2e13c472b48a9a8c2099412f94628f0b05e4a2a81731ea50c2e06e830a8d3f562c46c87850d3e05dc72a478591b21e1471f48a3a0e2430c12c909a910b14ac2978b7e8b0b22142788fcd0b0a397244dc4f51dd90c2e065830a912b2f740a1488d81c248e22f3c5e713310b260f882c902da05e472e82611cb10b261648ead04c23b1a445cbdd29ae0ab2442c76d20b51b1635986c48db31a2436c4705891e1c1243fd08508ee422a43ec237099218fc1fa421b84fe086a288c511022921e62b9806e8b1f163c071478f8f1e29ba437cbd5025a2a2a3d5d379229e1eaa260c4c110dd0cfe27f833e90df26cc11189c88db31a3434886d890cb31943018c5c900b2014601838315910e761ce873690b73134a4c8c3489830894a88415b82b61302201c5c50805198e06e80df0cc512ee8b384bb020d215e88f803490a747ac38545338a6633da29cc033182914de29c8537191520e613e80e2850f152414344d587da13521bcc83906f117064f28383134d12265dc838515310f662b883d88437170410d435989120d62428c86f0d81212e29788bc88af031c22b402781a2009a0eec3b903b9211e2b888a326c10a1e25b8571050d210e1c18a70907714949a348398706266a41acf370b29208e1ab83cc90370d5c1e3481784aa0b6c1e34813913a0e14a5c4809803a094a3eec57103260f62123c7dd048d086e189821a8fff18d4a45437993b60de44cb47fb87060dd455447f38fe62d0a3fac383160d1fce1c18a648fb71f6c54d407780ee0f923f3c7e707060e044ca47e793920e144cb47db870a0e0c5dd47cb8392038a3e3c6b51099189614b8f3a8a6714cc31247bda7ba52ba3dbc56f0acd1eae2978f248f333e54724825b1f111e3e3088b208f1b463466f82b08f1329bc5bd80a116691db6a308ea904b23b123b5d11f22dd1d6e6498c8d0a4e323a3a7d4d707951d365c38cff0c22341a3a5d181279502ce02b80b28a7314e44ff45378a6e28023a4c631019a0be416b811508d60ac23a0cb65193e184464a4707926605940df88f88dcf1b9c66a449f893e33fa0a6c14d172a2e3c2938b868dcf149c66946d799ea0fb466a4315862a1134a3f80df027e159a35ecbd5199a028457946a199fe14d4690467786d221441da45a98b52168c22f85648cc300c44eb430985a60c22327d533055d18a63018a4e8c4f077450846258a6e28fa306c7b714a518263b58a4e884b10941d445f1859e50822f3c23f135112fe9f884bf006916f672082591c8516761e685f1078d164e13582632186476c84d4581a112) (ReplayFast.packedGroup 6 0x6a60238f93032e042c0119089038e4a9c0c68ea482bf011c7c9810b0352057a0eac02305a60b7c83c80bf2101071e023841d1f25057e3938186827b10c484240bf81e24952023c047017e4d1c09c40c9807e0f8a04ec1c72101011e05f9089004610a484293a71e5e011c84384371d4a057c0644047817e10dc75293a71e5e10a4842805d2112008c38c86e90dde1c4439a87af008e131c09e810f02223f5c80a84f10361011e05f9089008e165c01190d90a763f5c27584ed2b7a422c2b09015013a40aa05fc0bf008d06f621b8ea4832b41d41d79078831b10dc84141898e32039c96e4185831a216a0afc4eb02bd019e240803f210a00840338023014e03b40d58e4b24124c0437485750e461f044bf82b72102038c1c581c9030a40520bbcea50046020438c81768307123c07141779e5e4b3c8df8858808f011c09c415f89da13c484584af1fad016e02d938f1489016e3028628808f057c9a3804709b2136c2a081770db9011e02393b90306422421d8ea50046131c0af9083008e029c23e842f210a0f441c6904900b612b43c892b8830720ec0afc91f02bd05de464959682bf011c0538429210a421c1ea84dd2112137c26380230012057c25684810906422c84684ed27161eb429e415f9ba2057c33586ce82bf443c2fd8575027f00244714047808e4da2072c4f10193503c38c4047889e131c011843b09ba3a94841803f008e10bc84280c90ef61bcc38c920d1e5e03bc1549078808f420c21d8ea5205603b401f8023085e483484286eb0eee0322011c0232056011c75280e50b0242240bc8f932502043c0df80a7027e124c0af817701260cf40ca4177804640ac0238ea501ca160409f908902f23e4c9b695bc82bf008c815813f0b4e011c75280e50b0242240bc8f932502043c0df815f198607543db413f804640ac0238ea501ca1604034c1bf00d103960728f2f008e3a9407380650112008c81580a70b5e07cc93a81a7038206fc84590811fae10bc21a908510fe420c27a83d1082a46e43c391bb0de60b2c15e82c30e16423483c88590cde06e2023c43b004640ac09f85a72116422421b90830862421437f877f0eee477c92f8f93008e412209fc023205604fc8ef8f92827f4224011902b02da445c7eb40e5804640ac053918d1d4a03940f985af211216040bc835f1f2503968c68ea500ca4e9c84180232056069c0de81c3038206fc80a908b21023f5c045816b1f260aa41729079089e118407782bd210e0f4c239870106e102fe2a4813880d3029c0f9404380d21822011c0a700463a940218fd702d248747c9404380463a940218f9302ee10ec844404380463a9405387de804705ec844842f00ea074c0bd908901ca05d47c98023082204e2011c07503a605ec84480e510fe008c84581af02ea3e4c2aa810f01da01940538093038a235c506815f09d602fc7978089008607649dd90752a420b14942908c817f024c09f833d05d60b52021ca0d09d6421408780390086421c45790831052114498e40438112283427581c5021e019405388af21064b1c8dc91bb056e2182011c07503a605ec84480e5211606bc0ba8f930aaa043c07680651ba21a44345868f07b63cbc044803907e20c7c19c83110626420445790830086421443f8023017e4bdc80a40bfa11606bc0768199017d008e06e82b7004646ec27591b9258d02fe0c190810072422c03280bf050241d41618188850302241408d290516423405182cb0dc1010e0878dd10a0e058450680d1202a066446c908707be260432985f9209234a4021907487e30f6c797807503a605ec84480e5211606bc0ba8f930aaa043c07688e523de235c4a0862301ba4054275908510fe066405fc0bf210200e4044908b00ca029c46c92c7210e1dfc8dc86f7130646ec0519075057a0b2c1459079211a19b418343db80ea074c0ba8f930aaa0d7e02a8cd883130d7c04581890e4a1ca448243cf9f260a6620e901483ab42242c0817911ae3e4c18892ec81d7374436740e5a05611e475240c78bb2002430d40bf915e420a053c0e501f203fc7978ea50072031c90686eb0dee1ba43a280ff1d4a03e47978039020640ac082907901ca374407580bf035e06b40d481ab2116420480a8fd725ee160c08b856106ba41d405390872726114482483db210503ae37787350dd61bdc3748723018e03fc7528103205603e4797810520f2039406680eb1f2606749db912d03c60ebc824828b077641d49d7820b21020d7489d927f202903ae07586eb0dee031c0ea908d01fe3a9407c8f2f020a41e414c83cf089e1aaa1e7c7e325e60a2c1479049267241d214cc6eb0dee03fc75280f91e5e041483c90870532421421492cf2106114498183f125e60a2c14785c52092121483a42998dd21df40ea908d217a1764a1340eb83aa4234081902b01f23cbc082907905e20a647c9842f01d50a6637586f7053244b2178c1af035a06ac84590811fae140c4bf40eba10a1bbc39a86e90e22031c0ea908d01fe3a940328103205603e4797810520f2039406580eb08e221fc84382f109d6140c7eb81b1067f158480a42f192fe1584840901507764b8a075c6e90efa02241b9908101d613ac4bf908b002200947eb40eb882a4b1c41483cf2106421c22d87ea818f03fc752806501f23cbc01c8089020640ac08290790196)) (q (ReplayFast.packedGroup 6 0x4212051c005017e028c7528431087642142769088814702e415b80471f2601348418049013a421c00284730046028c90686e90216421498080111fae02cc0ea9079004203142ba410b808e3e4c053842f08fe422438180211fae075407140bf817202fc75280471f2601348418049013a421c00284730046483437486ef0efa1ebc9639085085e42242cc9398817f0274843804d21060f4c00280471f26008c218843b210a1da484440b3814e0af415c82bf210241d484680952509028e89186ef0172011c7c9804d21060124140404d809a405404980a3038a06f404e9087000a11cc0238f930046029c032803b01da4834374877d0ee6047415b80e3090611fc846908507aa42f43238446814700140238f9300463f5c21b8ea5007603b490686e90022071a026c0471f2610740de4005813a421c0028471210a0134033c429210501368458067013a421c0028475211a42240238f93009a3a9401d83e30dd61ddc3748745014e13341e983ef089e11442208f2f083a024480a81c906c6031483a9079271a02ac824404d813a421c002847102790016059908d014642040d680672112422c04e9087011e011c7c980a7009a3a9401d80ed07c6054c37586ef057a0b0c37b873520f20d8c00281c91e5e405414f819706ee4894841404d81664234051908100ce4224845809d210e011c7c980a7009a04c405f82bd058641e41b182390392412480a810b032e10dc84185c907a6110c1f9877b0e1d0136845848f00ce42240238f930046374407480f11e5e41e4026866f11a646fc21b85a12092175c84193cb0b92041c2668a1e817f02cc84680a3210206b40339089013a421c04780471f26029c8dd91f90f821de437b872f000a3cbc02680b1089e10c421b90850996420a002c1ad008e3e4c011819d225a02fc0f1828b20f20ee4002415380ca054a059c0a321020b2c0d6806721120274843808f008e3e4c0598ea500ca00ec0768153a2e20f8a059c18d0146420416581ad00ce422404e9087011e03cc75280b3026301ac09e40b3813a421c04780672112028c84081ad059603cc752813101d203c4797907901661dd43be8301027902ce04e908707a6011c7c984cd00920fcc1f785c9089e02cc8244131813a421c04781ad059603cc75283d3008e3e4c266804923761de41f7844f08a24bf479740f380ca03b48b880c88147019c844908b013a421c0238f93014e073c24085a520ea028c8418049099a0f4c0798ea501921ba437587730eee0fbc2288f2f012208ec4c5908c81e7011c7c980672112028c84184cd211602748438023014e04c484680f304763cbc0498451201e042c80a4131808e3e4c05190830092422c0e780a70902169483a81d3013a421c16281310402024c04890150dea3cbc40784510e7104c683c9075058a027484386212106199c09e83010bba1932051c1bd01da011c7c9803b2116073c05384810b4a019c84483e30dd61bdc9d38f2f033a028c0d9852c80cf019c84540eb9ee60dcc3a84067885e421404e9087008e3e4c21a806709d6140c41481951fad019e04e9087085e4214238806b011e011c7c98023014e420c240843b1d4a03b49809209004215d437482f10f820adc07181c9039a40547eb819700cd0276098842f01d63cbc0a9902b008e3e4c0ce8187210601240988023013a113c21d81891d4903ae075815e832b4494add415f82a640ac098842f0139054e053815f026210ec0ca8099030e420c09880231d4a039c0d185012116066c891815283473a942758187210604c40238f930046421428286e90efa1c4496380c110fe563c47341958262068c21d80970329068e0c39083008e3e4c01181a31fae04242b0908b036a421443f81a8836b10bc09841a9a94e13d438d8787258d068e08b8960830f10d409840eb88ce11940754131814e04c40afc6db1e5d04c6098902b03ca422c19f81312056011c7c9819d02be1c340d44131887e04c40da908b030e3a92098c431210a42240238f93004610dc84184cd03463f5c14c908b09da1bfc3bf878323061ebc098853d202a018c46b42998b4e445a0d1d08507a2011c7c984cd0046042427881a3258e5324060958f0e261c6c3bb87b107e6181429e41a38efe460c0d192a683cb10fc0da80471f26422401180e9035e06742cc81e5086e1ccc84191b90dfe04f20dacea501ce06d484341d5808e3e4c0df81c5053240aa0dac0471f263a9401d802303aa4834374877d123e42240da908283ab374422e41b58dfe207484241b3837a00840238f930082008c05380e703121c643fc844f0dd21bbc145877d0e6a06cc83c81b50906031433783092796069c1dc81ed03c640aa0dad08d123e421c0da81c7885242120dac3d5271506ce145805f051e47ec83a4187812e008c38c8561030e40520cdc0471f26008c275850729563f5a0c3c0471f26066c0858186832b011c7c9901503363a9408580230e32061e37486eb0e461bdc0c380471f26066c05381b50366422c84084870dfa15140ca409d813a10ec752409d838e421423e80471f26029c07682a90dd21bbc3be8735013a067434d8f2e813b11f401180a7086a420c17584ad0602423433782f103aa41e443080bf01390bae01185970b4607940d7908a855303b40238f9300760a06011920c838f10ec7528047079d) (q (ReplayFast.packedGroup 6 0xbbe09380010142182c5ec41e5a21e45248ac816d212e058ca6987650d0e214409c809b00de51c421b81e507861a7c0f141e5827207c442282c9113a268c0508a1882db45240f2910f22b2534c4288139229205b41e186e524be0b220b6c7650d0e18d42e7885122b21a2409c914902da1a7c9c481651f92037c406856c82db18d4343876d0f1a337c04a83cb100e474cad34147867e1d92083c139009e12ea04dc87922920442037d159231a026c03790fb04a6534c12a94d7003a033420e409b8eca4f1c3438401016a18d404d406fa31a01bc3f792ff237e45248ac8163059228bc3038a2c80df46348a4814700de05b40838055097505b68a4910f22b204e405780bf13ee268c5178a2d143608fc111812d1f0502be34f83c302d901be8ac816302ca006c06580af08d601ba0a3d18d028e0164a7d8142828f443c8c6914922b2051c1e18142828f0bbc9488031003e50a40b194fb0d3e4cbc0a3444391ae147c28d4441a1f625d42bc410b93b2042c556812b151d109634f8378883b02bc93c80b088230bfc12344038706179a1e7c3cf18790fce11183ed063a1d743af87c909c905b60b6855687e30e044e943ef8bea1d3a05ec22f212e02f49d243e38a72204494843dba5fe4e921e9c38314c50f3e1c18af8875f0e0c59f439d825a04ac4d1439b825202fa1c6d18d00a2142a088c48907021ee202ec3d90222017409a405b80b62924520838b8c1e238a0b6c1470f0a0e2c0b687b2828f051c2de826504be3e0a1c5c785289d0dde06a88930e090dceabb86c086e3076409e4071865e4ea4038436d8a4e0e721b1c757025204ac52b435f817e0e0c4c9433f8d0e100219ec7a30cf90ce62e786872a9505deacd81768637534c445414f829e14e20d8c11903610c4e0048c64861315dc2d44215842a0f32180c9150d410be6065845685e316e434b863529be068c3e384bf06221092014c2f11ec612a43c095c70906537c0e8863506ae4abca20801b09060bfc47c802911a220fa178c1d10c6a29ec1ab84290da50b2e3ed8d5b0596312c03682eb09a501b63ed8d5b0596312c318946b093645245f480bf0e0e307c61c814b09520bc4623928925161ef40a4852529de3114036845885e32fa45a187db1ab60b2c62582ff0c62176411f92bb1faa181c133826b188a3f2c72c822b03f50b2e16582eb9ab651ac0048c4c85972d0c165861518990b2e3ed82cb188a18d45a182eb0d5e502c306876485d7182c62342cb8c222d0a158c2f905610b16446830b020a540433a888e85872afc5fd40d78256035ca3242b985c23d5a15bd4d7102d0a7e20d8a92853319bc16985ea850318f439b4239801206a20f2c1d51345078e4d18385139907561c180bf8472075405f885113c9075611c81e313d627bc4da91490c160a040ea40bf83c602fc4f541e3893607944f782390532078c4f24299849245240ea41e593de0a6411c89dd10a2079214cc65b047107564ef89e313c223342588299053e279415b81d5099d0ade1f6849b13b90aa631c8736853f278431694e90f3a44c41f5940b13ce05243228736853327ac4ef89e1119a278c0e3873683c7078c4f386071369078e14c89ed0d5e078c36089de83c70a644f686af13ba02b44f289e3053227b494485252292078a14cc6bb04710a06aa289e6847300244f641e593ca26d40f2860713cd07964da89e50c2627b435792890d8255148a4852513be278c0f1c9e12a3a07563ce94e8838f18f40a441bd8dca24cc1e541b5a3ea0d5a0d9c1b308e611ec87741b3a1da11d487a41b18656058a0d4c9af070627b20d1d3230ba1066e12e8e2c832f22f412d88be832b0e8c1e5418d8d72559a0c4c75316722ca41128b58830f1e5c5ce8be3043e315a0c0c6fb1b790276260809c82ef20941b4415f8d9e1a141b441538012545209ec52f0afa4542098d40526e104763b8831a821704a40938be6821309f41d0836c81e715cc93e40e5847e001205fc611136902e60c0826908a502de6298864814f235c7e494eb0acd02764e889e5043e2702034c78f1625019e94d870a809b013413582671d3d0136765826920c1012600486d4808f0d4c47188dd1e3d008e06682d328f900160028067008e3e4c0248ea50076008c37581768047011c7c9804d2112133401180491d4a027484383d300760e3482480a70eee0fbc227845101563cba026c42f000901262188005809201a40268005205606fc04e92ef02c9013603480491ba20134002902b00d2011c2d786c50b5a3e4c9a680630ee101a6002902b00d20122026c6d9013a28341394049a10a001481580a71fae012427a84f1211649d4844404980923f5c04e9087210a013441440b386ca5622026c0471f26042404e908707aa11c401180a70efe1e0c3c59123088a51e4a5381b122a60c7c84590152102024c11d91d3230901260238f931fae042404e9087210a11c4002902b0046113c026908308a23cbc97e8ea50352422c0e185a70092028e2759596811f00245cd404980924b1c3c1878722461bcc05b958e809b3f5c84293a71e5e06f404e9087004610d40729088800b00140d7809d210e011c7c98023009a420c02480a3011e10ec2178ea5210a03b490686ed0805023e844809d210e023c0269083000a11cc0d780a301e63a940238f93099a0f4c01184310736) (ReplayFast.packedGroup 6 0xbfc04e8821244a08f47c5819b0082051202cd10f014604cc055806f09d60f8c937956b22b2058c0ab83b9081a007400c803700b2094c36f819b0286087c1e182fb013a208411e8429028b3e2c1d5819d034e051445940aba2b2443c03784eb0146088409981570eca1a2c1f19291087a00cca9580ab0286087c1de82ff27660da41bc423d9d36098c826422182c600c4948421f82ae443c34f83c3059104ce099884681571a5494480aa8393217c04e81d92971065e4518fd309ea41aa099c571096e04cc05183d909c104ce2af87a72a6a138a06dc139044102d612e8f9709da22f2053c82506d5021e7c5819709ea13b47ad40018ade01bc2759159043e021c27984a704ae029c000822f25fe3c8495782a70796209405a93a5084902d604385b104ae000411792af054e55148ac94d30d2a028c15580a702ae12ac9a34001814e095c05a8001010e129c03784eb094a4564aa280a302ae1d94948868901b6138c1f782d5104204cc0cdc19b1c56098c793419b84d2066a06dc4f322b201bc275821f0146055c206833b003a094c2c2852104b20132053c257016a000404385b10af6129c279915900de13ac10f95450146055c125929703f6152c00c801b0eca1a2434580a728fe09cc2538fdd0392036c0bb40a7844202743a9823d014e52e212bc4a704ae0c5621b929710e5095e043806f09d6519c4289159043e04e434f87e6809b095ca6b804c816b0004253801f03f602d41fc843c816b021c253801f03f64564aa2803304a6000403784eb09e6129410f81570a72161405a83f72a56148412b825990fa3e2c089c25d12b102d600f84a703f610f4000c08700de13ac27984a522b2443c10f95450b2e055c34a83b9062a02ac21884290062007c1f08985026a1a7c05a8539028620841de86cf0a42234c12b887d00021e6407481ad03d21ccc37685051c86097472040b588520c54a33916910e5021eaa2815700de13ac88791590d2a0f0c0439467022602d418a80ab22d2050a05ad10f010e044c3b29467267a0f0c8ac806f09d6087caa2843d07f202d2089c43724be21ca05ad10f02ae01bc2759159252217342c28441048d021e88791592a8a02d40438259022611041bc4259a2b201bc0ab954509d6087c18d80b5010e02fc21b925f1082129411082231486182c5204113a2b2443c03781572a8a13ac10f83c306360c9405a8087077e1614957822f04b20a8c089834b06f10c96019801f0a72094c88985848637443c1e1954502ae01bc27591590d2a02ac18a801f0a72444c0a14315aa8a01bc2758314816b443c1e191592a8a055c12588b90fde094c0a14087a21e456403784eb043e551434a8087015602d418ac493084d02d60ab910f003e14e488980ae81570954070886a810f07bc88783c322b201bc275821f2a8a028c0ab8087231a02ac05888090b09021e2a59545221e456405a831b078601bc275821f02ae096436f8087044219640838bf117d6180c5f641078296041c1fa887d047e3f7a12cc06f09d65514051925f07c5021e8ac831b02ae01bc1108223282e041c0a58086820f3d5412c8f52816b443c1e1915900de13ac10f95450146055c05a822f0a96041c18a8753064a08f40a582ef09da3d62083c22f020e08867c583f5028f181ca0b41078ea6052c110800105de3d542958297176d029e913942c8147126420e8107083a463403784eb22b2029c7e48147017e0b2c297887902ae111405180cb03924a5c02981fb0ffa00749448873151e094c54f833f22c5028e05380a300dd11160e191f0883b01bc2759159014e3f240a380bf083a076c34f441da6d204e2053c445221e15cc8ac806f09d6029c0a380bf059614bc43c8157108e04e434f92af17ca0efc29191270c66197c11782ef083a088644e8221282d11162b9915900de13ac0538147017e0b2c297887902ae211c08392af17ca18cc177823708031844a0b43b79f76400c0b49042862b05b47c5423d844652e404e8753244e145210fc6e51f9216c20a3c49910f2087c0a3822e843f4a2443c8315047a0edc10f849b22b2443ca6b83bd00de102427587f702ca10047c69067209a3f4c190810a883b3e34acc84c8843f21e418a823d093601bc10f8401870a1f9a1dbc63326c5087e0ab83b7043e22741338fa0876f3e3482f889d05d208da1d7d4eb03621a4a1c2c52b0a5e53ba192c21f0446154c04e4315827208f6462916682af0c942df81570b1208f40ab85710b1612dc9a387dd06290c969b0815786be01bc8ac8157064a296452b8a6514c24514538432582ae01bc1af888506c604e48ac838306be13ac59c82cb029607647ad86e51ef9055e1af8363027201bc2759159076e0ebc1928b3914ae052c9138f5b0af6058c0b286e502ad0c968ac910f00de13ac1db83af06be0d8c09c937106ea1e6c3b1838314b2296c0a5830f064a3d6c1c3838482af055c2d8801b019615dc05843b786be01bc29583af875e29821c2d38903620daa19fc14b02820624a2c9027243a05a4177c22f1eb63e340f2c14b0311078e291825480df01bc58f83d3168101be944806e82db0e0444e406f82da45240378607076d05b68a483ce8137181c57b406f8eca1a1c0379149240a0442037c8510272026c037914902da07940f1848905de2be41c28bd685df342c177860b19a1))))) (q (q (q (ReplayFast.packedGroup 6 0x3f9c14782971fc64ce47e941bd85160a620dcc2d9255506ae27f832881ff11dc2bd81b308f6006c08780ff1f6e01047a341a5851e0a34787819b1fa506760ce8fe12672000c7e882971e190676145828f051a3c347e8819b80ae03fa020c1750081026604c8f35051e42ac9a393090dd21c8c0cd87cf021e4e920cdcde5284a03a480b419787be1fac0c1c49b09f5055e14590eb2176055c7a28297051e41ac99c90ae82af0a2c0014147851644fc817903b20620a3ca0d84611e45031e33280c6823b0cc447d40e991ae28341959410819b0cc446b4041835e067488c804106fa47da029c02f0432085c029405b819603341418285005e0c5c10c8053aaf20582021c05b00860d0c180860311c5013e1968147231a00a40e883cd05fa03a402981fb003e013c0ab86370012231c3b8811d1f0e3e949c182232772336c2288fa882af46341e682fd03f6013c074814700520744159843b02ae060c9c1812700d3002403441839eee3e1c7d5825d11d6001414d8bdc82af00a411c414780520d7c0e883cd05fa337c074805303f6013c9c181471f0e3e942e4808e828f049c0a1c00914dd03a617e8cdf00a650fa014c1d10d865004000946b0d621a1c2928143079a0f24a6b82fd070e001407483490d8e337c0fd9205009e00a427d835f0972180c0a3402984ba00a48128fcf02d23e1a074c0010a9e51ac36186b105c2050c1e48387079a0004292940103a2055c074814706bd03a603681d1280251ac36186b102860f3417e82e129ae0014000885904c606e41528e851c62397c32c82c1035603a476b842f086a3b4413d8ece82af535c00285df02ae098c32c8ed682af0d7c32c85d48287000429286c30d0e1ac4a35940103a2051415b8143259e0f1c27d838701120d7c0a38603097218d421a85ce828f2d6c5d28b8d1726052c371857d0cf613e20a1c6c3028a051ca0081d105fa06e432c83c128d60adc00281430d620b840ab85df1dae3fc485490d11e7e098c190806682af500436186b1028a51ac17082b7000a055c5d28c7d1a2e2934131919082af000417e8145028e0a9c34a86cf24ea50040e88659078200042a6839507ea12820a3d40128d60adc36186870d6200040e88859240a13ec04484b90a9a180c1af8ba5171a2e0c5c98b470256212a0a2c43b0001050e8c6946b28020adc0a18859054a4b3a0a1c1d128021b0c27d80890d0e050c0e083c7054a481425c86030ca9050e07a81f282670dd43ad412f89021f2a092d0451f7a06747a540bd96422c7431e8b24813f12dc04f40a1984a2a940508bc480db002403680bd10ba0e0c47040bd86f602f207fc46126c9036e0e7830481174ee426187b680db01b407f80898a9e0002036c0ff00da075440a406da8d60004092806d0a8e0224443884f10d2451442a4089811602240ec8129034a1cb43cf9379070623ba036c0db00d9049609284551cdd0496474838310c5041e1b1835e81ff22041c1890681b70e0c43640bd86fe213a02ec54100ba4d8205ad1ff0569017611392c900b902be31882ff0f2502ae17580bf068e076454940a38b760fa2046c12b06f1021e16e865c80df1a443e84059a3e60f32026cd7f0d9d00560e1818280034a2400a910f010e03f48ac806f02ae00040268133070a0c5466e829119be0f0c02c84eb0eda028c04683b70862036c05a8237282e180c1fa408d89d64c7a043c06f0146000402c84eb263e456400a808703f60074129806f02ae00040268133070a4a5c90e80590146228c275876d0862102c0cb92f9016a041c085408781fe005202cd159002a021c254806f000204cc0268385231a016436f84eb0eda48741778157028e456400a806f000204cc0268385231a021c02c86df09d61db490e83f505dd021e00a862d26c612a494b4059871a08ba026c015231a055c05f804d09524a5c18a86df080a181c1f8404d826602fc8ac806f0002055c0268a391442292452685270502291a026c60b147627e45128a510962149c2be87370b36176c3df867c805300a4303860b148500a652086111491005601481330002028c0ab806f09d6443c8ac801500b20f8c0a1874b028a0bdc98f93cb25f211fc026843d24de55ac057808d0442081c43e8086811b28dc51d86031471005601480010146456400a80598816095200ac06f09d6028c000802901561d2c0cd87650266055c8ac814300b202f48b493df212e02fc0f8929102c61c7c0fe820b0852102c98f9099238e230c97c81bd0442211411e93b9025e0494774808d002a1c620cdc0ab000204cc0ab910f22b201b44e7837500b20b0c2208145027202ba055c7650d0e00a409980010146055c03784eb22b218d490294df0b9e534c0a280ab0852102c98f92f9043e066c110c527144228a42be909c843f087c110823d913639a2110c263116e164a10fd09104c63b8a0deca250c1628820cdca3b0c1628e20a2c0290002028c03784eb22b205940de80df279502ae099819a80b304cc03784eb22b2534c84b8163274a087a014c0590eca1a1c31681a326c61a2c2548495028a02ac8ac802900b105168ac806f02660164316936309d6051495d819b8272087a0a2c1630e0e425a055d1fb02ee0de202cc1330146055c03784eb221e45641dc80ab24de058cab583e300b200cc01683d704a6050c10f83c305f6) (ReplayFast.packedGroup 6 0x151c01380150c5a01f41c4886728165064203822c80fb18b4057940b0b7201f2057c0190d660054316820d004e463c057909702c20d3416893a1284e030a057c0190d6602143b240198c5a006419c40858c5a10d42eb4027804e00b6000864a804f0054316820d0ce6120c21a8a7b0952175c2e7820f049a1a1ca2086632292425c0b0834d0d860d4412494a28033552c21a9576802b00545fa94df002a092434b8027003202bc0138f37005a1a5c124801529be006431a82f1090212cc1998672805b0924013802d1e6e565a016c02704921a5c00a94df015e006604a8019005a034c138808501a203542ca40af86321e02042c6770d1e1a2c426834b01a20ed203ec6af251210ac2fe4027815e3abc2c3863503460114a6f801500fa0214aaa901b0562009c1da4085815e18d40d1804529be09c43c08193010901f675783f90c6a01f42e840af808a1a3cacd868d0ada064c3c04057822a34a400e80b10169005617f8f630c6a1a5c07986cf002a1d243c084a90756537cae384c5022a0e9c1d18cc7002a474c251856d08fa510200ac0570d2e03cc05788f91ec612a445a95c705b2107c00a957e80af1a5c07980af11f23d8c1248781116a571c26282d9083e015c2b640cd896a3022061cc170ce501b603680ea818301b430b40bb80da0e42052c06d10e1028e036937e813301b4384409780da1f02045c06d237500ce0198dfc80cf0fb411183f30cf219ec2e5952709a9015e247956880ab0b6c16783c480a732fc30f8cae80830fac1b64037aa465472019c8a11afd000e145837d032e00dc14c800300a5004e1e59298800711dc2bd846f08e6004c217805500061a2419a850911ae19840b1400388ee15ec2378473002610bc14580550066000c02b8041019a0cc41ac81ab075d01062bd846f08ee11cc009842f00aa0a2c019800300ae01042fe808b075e55e408c8066811726dc033c6630405010623b857b08de11cc009842f051600cc00187b500ea230c48f80bb06b2235c18f808b0082019c84f408b9e663d0401f929c808315ec237847708e6004c1ac81c5022e0f9c346842f00ea0a2c019800300ae230c04b8297051e414c3298f9b0082022c1ee8146811711dc2bd846f08e6004c217941b0d1a0a2c01980030612015e6b68de3051e37b2019c42f227e0b64141913900661fac24d8057262d015614590b500aa4ce4001862520c9015e0b385fc80ab42d414590a311320a340cd90648027004c21790d4802710bc85c80550036046408d8117021e40747d98013066a14240b286e501ba40ec94683b1211d004e70a828b0d2644fc856828f00263d0a02ac42f217201540458057141a25840b1901d20760cc4847928d1f664e9483482971e86233c2b44057885e42e470a828b09fe142404c90ad051e0a347a190690122015c42b4099a2f210bc70a913f00b6080c0ae85472889022e217828b0a8245e48718e15141a06c44b08163203a40ec18f8331066a423c12f928d0e7a3ecc85684d922f901562178e15006600b400f805501b215040d8816102c613a43314055885e0a2c02a84ff0a12022c856913f086a0fa2045c01f1c2a0a2c147828d1e8641a491280a30469015600f8a0d12c2058c80e903b0662423c946813b1f65014e03a847308ee0a2c0ab805321ba386c860808b01323d2404880f900aa4a147dc90e5014a410402d90b3051a41bc02b909911a24a1a052c47301760304061911d02ea1e5481086e90dde1d9c39a92f703d20d742bf839880ab0a2c04c8f491c360154467846c81330a2c14b828f20de4ce4859408b823a3ba202dc1bf1079014e06080531be237f4340828b0006247c6b8829701324ce46e3405388ee11cc0ab8053103a126c32c4053903a117c14580030bde016c34881b900a5016e40e85e90bde1a4c08d850f093656ac0b04053905a3cd201bc47b08ee15ec23981b3034a00dc1ef881d0a52557201bc37d032e00dc145857b08f611dc23981b3000606948798f4721620a3c14990bf020a014c183845d0816150c506808a80a711ec23b906d0ce2014ca92823080a719c429486ce806f11ec23b81a50af611bc06180c1017611ec23b8473036600dc145812521b643cc029803300620f9c14180dd0405014e23d847700063d1c01c80bb22724254131807f0dd61bdc86d805b012e11bc226844f0932029488a903f01fe01040cc8fb7203e48640e280e9074a014c2e14125923e0a2c00183df103a4efc4c085290ace113c2838517093a045c0e28f4b115a17fc33a803906ba04920d9d0f7085e06ca01bc28b02ce00dc0d2ce21085e38620b3c6890d6a1adc9c489d7006600c414180dd02cd00de1459139006e1a342fc4037851644e40ce93d5006e22b20cec3df07ce180201bc28b05060b5c1ae93b3123e000c89c8095089a275c0c9844f006a00dc092941321e504962178f4b21d243148738297261241cc37486eb25b61d9c37b8397014a0c7c93d8124832f11dc23d81971ffa10bc802419788e615ec0cb8fff085e20ca0cbc4770516065c0ce82991fc90676145819c832f06f421792fb1fce06947f1931704d619940cb41a5851606920dec0bb01860a2c2ec85f3037a00ec2178fdb038201fc37491952342073c16c8fe2839f46841218ebb1fc50706131826b05323f520dec28b085e3d6c7fa8f0f037a)) (q (ReplayFast.packedGroup 6 0x172424b861880e3180c1c5403d808603a46e380391c1e172413586970d2a023a01cc0e90072247c70d80e90072354c0118df10086371c01e84291c2e1b442ec8032807300e421480e9278d00e60508071010e010c21480d301ee008401186970d2a1a642278499092211a440f804b034e00e46f68dbb04d200f41a0900d09d62004301802e8073012c13580b51b86357c2388039014a1b441a082bf057a17642768dcb1b7e4b046e440b5807a02dc37586f725e635b436885d90bba19746b94071810e010c01180b5089e116c2348dc51bde01c46b740b5885203a49e380a18d2e1a6493780870086008c34a86c9056a55ac00480b51b7635946be86bd0142036443740b5808600243648023056a1a5c34a80b50df6357a05ac26b00121a543c440878086021c6a8846308b602d207bc6810cfe0b742fb8032810f03a421493c7010e010c05acd430046351c69d82970d920ad434b869924de1a54ab5800910de34f2043c4291a9e0f5405a80431a86008c6a380d3089e11a469d92f30df246e49c590bd1aae176404340f39a8617246a640e9885e034c090842f0d2e1a0433f86950bee14fa073c211025e25ca069c6970d0219fc34a80f2816f099410240b58d0219fc342868308fa120419b407184ca214c979404b804603bc0738d64808f011c6a6804b1a85010e02f804280c3008c13182611a8d010e03086970d0219fc021809d00e200cc2fe8fc3016a35d2038c0610086027421e86970d0219fc03880d31a7901c601180b71bd609ac07480711b0503a634b86810cfe034e7e185fd006503162f088e2816f1a541ab81410d2a018c0d4816b02de02dc01186970d2a1a646c28d7d1aee4c242d786e90aa21df427594c90bb214fa05bc0630d2e1a0433f86850d2a3f0c2fe834d11c6224424192a88087010c34c842f013a04e46c3409d8d2a1a6446f407182d60d7a021c0610d2a1a64292843d0086027446f8d3c80871a5c34c83db018a05ec0bc81730d961a5434c86831b0635d46bb80b5020601c46bd804303ce28342d38566808706fc06986970d0a1a5434c8423008602dc39588e30932177c66b8d8b06ea0fb402d83691929034e03189c708460592062c6950471030e01186951afa05e411c40b580461a5c364820906622f74057c71d045d027634b869907b5017e02f80230d2e1a64364822f0a724c2c20684690169018634b8f211a92008c6f3826b09f6199c700804d0d2a1a5c9c18695001255c2026c0230b39011e01f803d1b81008ea498022805f06dc24f40258d2e1a5434c8185029a222411181b71a25008e004802301a600941e180ae804b1a5434b8699004a018411786fb02721dc46bc402580461a6401281390d2e1a5434c874d03524e0c0958d771aea05c42d5843b1b0d00963658683038a07342b340238d2a009434b802f0df6018401180e30a7e1084241819e805f00bc023802380c21a0433f869501c20b3c17b802306b60272023c02f00c2009407186970d2a14fc21080c5033d00be0128697045e03a43a382fb0755009634a802f0d2e032c06780fd0202011c17e804d001206a437d8d9f1a86030c0ba80251af1011e08080fd01961a540178697008e06a41af86130645011e34a835b1b4e21d40ba8047004a22c2079c5fd0a7d03ae6518c9f0c7a3272074c6970d0219fc34a87f723020c1c011853e81b308944a740d58d0a1a546fa8dff1e6e236a026c6971e4220bc117402f809a035401740c38d2e1a640ba816f1aea0f6c6c74047808e3652026c0d9009a0cc406183c30d2e1a5403181a901d2018411786fb1b3e363c0b781691a8633746bc40e981b20134198802f0d02108ca0f94b3091e1a8c34a80d90d2e018c9c1802101861a144178f3706ea1d02026c0d90d961a5c34a86990d92018c074806127061d340d4812b009903a634b8695045e060206cc69506ae02be36586950d321b2409c80ae81ab1a049e740c381b2030c06a80610d9200bc34082d101ee05549e740d981860354030888d005e1a541a98df50d961a04364800911ba057c5ee94d525bd0356069869506a61a5c1178dbd06aa0624aa78187071e37d2069c3b30615030e33f86850d2a030c16882cf2acd030ea808061182d027633f86850d2a0b4416682d3068a0da446e85e31c15013609c804c805f00bc019c6970065011e6a4816f1b4d00ce34a853e805f008404e80fd005e1b2c33f86850d2a1b24061803301a626340f5867505a20d340af80090862011a069c0e109021fb4a594033813a03f43ef843b0186027401784eb0cfe1a1434a868308621464240820103d6559c1a9803281a31bec6bc40c3813a1b2c34a86990d92030c8ec80ae81870184061918f005e19fc34286950369030e34a815d06ae1ea2057c8df00990276057869500c21a5c117809d0e8d02be34a869700c208bc17d8699015e06a437d8d431b7a4f246cf8175150d02be03080630d2a1a5c11783571b7a027600486fa805f018405793d7059e1a5c34c825504a20074017813b0186350c6a4809d06624f2469f85ab1a81030e03180610d2e1a5437d81a90e8e36f46bc817502d60f0c1988d8c815f495ca5a408582521eaa03ec36905f220e2013c15b0dcd006605f8a950252306a00ac0150c5a083400c8001004e0c0c24a808527be07ac123882503fd006600c86b30eca) (q (ReplayFast.packedGroup 6 0xf2c00980d4804f00cc25280030902008c34286950d3220d4ab4802b0796003c01385911c0d009e34c8695030a0024099400f8d2a236a006c03300461b243398033094a12a400184810d961a1416e8043001a0254073400d8d96000c2408033094a12a402182dd00461a5c34286950d9200e41b482af0042018c13a812f0df601646cf8d9b1b7636e46df83bb1061001e011800d0006122c01986cb0cfe1a1434a86990d9219cc25284a9085e001c0218d531a7e352c0178d45069a018419085e4801b000c24580330cca008c36586c9000e12a4252842f085219cc0068043001e380c6f58d9701de09ac0b980212942020c6ea86f105ba1d6413a8f731b55003e01980230d9219cc013800f04d2098c6dd94a91b9d003e003842f0852003401180271b2605cc3658003091600cc25484a50d9219cc0218de9007e02043748711232a00bc6e792f1001e084a013c03f0d96000c24580330952129401186c90ce6010c077826b004e01fa021c2df01b5009e3788007085e10a40068027005f00cc01186c9241619ca013c759007e00cc0018665004e36446e98173057a3dcc03d81f71b41009e342867f069a1d6407780330cca0aec17a83b9004e05cc94c8d94804f1d64019866501de0aec17a83b90d0a19fc1a68003004e3dcca5088d51b19009e34a802586a637d2006c03300461b2433984a9000619947078df1261203bc010826b0de208ec3ac8e07057a3dcc17a81f71b61001e0018513039a00cc25295968007026403580330cca008c34a86990d9212a4003842f086a19cc0018df31c2203bc984826b0de21d6400694b30b2100360118df30096382415e8f7305ea36cc1dc88ba8007008c3648673086a10bc29284a50952199434a86990b2213aca5981410096000c6f58ded1bd20f4423b84152372003407691151b4900360dd80650046260c0238ddf06622f72001c00308ee09ac0068e03258e4944984400d88ee03bc0dd82bd0175000e07780651c1a381498481bb057a1bb438a80030115001e01986830cfe009c28c8007094a01ac21e80230d2a1a6402f814d004a09ac6dd4007801a009c019849b013201ac032866500461a5c34c8e1f1be2381c70b80ef057a06ec23b80970dd210f4937826b000e01fc05d806d1bb600ec27a8db12ad649ac6ba4011804600cc3648672801b009c0198495095201ac01186c9004219cc942800d005e366470f8df11b62385c135816f0022486a017c02700661a0c33f8519011d004600886e8804f19fc34180430a3a00cc0118429094a01ac34a8699004e37ac02d8e0e804f00cc0358043014219fc341851d0936129401186970d2a1a640518d931be213bc017802707da002467640a380d600cc021867f0d061474365826b26121bc43e680c713021592050c67f0d06147434c84a500461a546f98e1f00b709ac0a640438066008c364867308521294254809900d6199402580431be6384470480ef04d60af498486f10eb20bd47b983b91a3a36ca025c32f27ca4a12021c0330cca01ac25484a500461b243398043009644546d4404b8066199403580990952129401186c90ce6010c0a081bb014200fc0258df101de09ac15e892900060292025c06b007e00cc01186c90ce6126c25284a901321a1434a86990042028c6d281bf00b62f2429980c303f21f846ef8dcf07260b94030804b2539028e01f81bb0cca03bc13582bd2612029437887cd018e1a5c34a86990a660d0c2bf86d70c39028621480230d0a1a5434c8deb1c1e36ac01081bf00b62f240fc85330fc237846ea83b9072644a2021c429004603b40218deb1c1e0084135817b250a020c7018fb50de1010e01180431be209ac0109309250a1bc47da8e068087008c34c859902f603240c594ef05961bbc09687350086229c6be83bb1b020084942409980d600cc33280230d9202646f38dff0142028c6d384a9094a02bc6fe8599016a10a46fb86730192008413586f1250a1d647b98df4816b37f46ff867f0d0637e428c84ed1b5902be25480231bce019433286c9085e19cc6fc802104d611dc942806d1be9028e0198099014206fc08184a503f102862528023079a040c1e381cb03e501ee077807a813319fc34180a101321472050c033011e00cc34a86990b2237f2035c0330cfe1a0c03580a11aa6147404740a180661a5434c859100d6026621794b280d735540118d4700661a5434c86c90142354c2c884eb0a0e353c03584770952125421a86731a9a008496392850f0e352c15e81bb013203c46a088bb037e20ac14a82dd001203146a240a18046351c01986950d321b2404784eb114234f40879503274a34ec15a8d43052e1294460408f8d2a1a6425281e6810f008c6e9825f1bd1011e01181bb0146022c15e8dce808706bc27e403d807a010c6a1825f1b6d010e1328136807b008c6a38dbb04b6373a01cc0230d2e1b2410480ae8067008c02180e9007210f40198d471aa6350c0798267007900ce0748039087a010c01180331be236ec6f582690b9200f634b86950d3214fc5cd8b810846225a019c0e9007210f402180470d2e1a5434c80ef04d601fc3749195007a00cc29f85d90846053424c800917361d345bd83ed1b824ffc6ea4033807a010c01c804701de09ac03f86f10f9a03a421e86970d3200cc2ec88f7084613ec3338dcb1c26) (ReplayFast.packedGroup 6 0x2401d8152807b18d40a1860b027e25aca05804100c500ee02280c4804f054c0228069016a03a40a1401d82a600740c880450196037c053805f012e032405b8611001100760a9801d05ee0e8413e9387103500760a980270ade519c01e8061008a14fc04f801100be007456e9387073e086c0c9826d00fa08e401d858d00b212dc07588030a921e9a02cc009010e016431e808f01a613ea02cc0090b6a1f5403f80c0803b009c02c856f02a6206c00e806f0ad615941b2858d055a0a24411406f887e01bc39882ac80df054c2b7946700c2002402f804504da09fc059932b0ace1f5c2bd80951016024a00ec027007a054c022856f28ce14fc00886890d1a0074a878563103a4adc1b7401d82a6009c02c881b008a007424181a0803b206c022856f28ce14fc008801d01c607bc411401d8d1a1a242b780cf0b1a15a41b282ad0162007412784210c0101660a98493105d00f60a980450ade519c29f80110d221a2c3478311007a20bc01f858d0aca543c40e8600807b0c44345869102a601142b794670a7e0044019881b04de01c42b5950f0339009e0a983b9015e02dc0368153015e0c4403780270d1e011405b80ed10321a2c34883b9006602e401e86cd114a0abc054836701c61c142b6403d82a60ee4022805f015e1a2c34780270622016405b8691006602e4076803d01c2038a076c68b0d220ee4417803f00da1a3c34585f9091a209a070c5650e0a01b205cd50f103a180403640718ad651fc2b3406f80e2007c057869100be054c02c80e1004e00f407180b1089602e4156403d82a6011497a80610d1e1a2c348805f016e002403782ad01ea0f2c137856b0ace10fc40e857b0ab600f409f406f8d2209b41b3856b0ace10fc273932b00ba0e0c3ec809d00de2ba2070c6cd0ae6229432780b106c222aa038c01f02a60114057805f0622016405b80270012018418c868b0d220ee4417844b01c21b34327809701fa01c2070c56501c201b205cc3670ad502de3478317063203ea057c153008a017c04b815300be011405780b70ffe03b400440b780c204fc03880090c6a1a9431e94df083250fc203871f0c9e064c136836b10ee4cc2057c05900bd02461f680b880ff1e7c9f980af0c2201fa037c06307da027201dc025009200ec1389387073e09f415080b7079607b42c7403b8092519c01d853f0d6a0d5c04881ef03da150c211806f08860424acd858e812302442a1821481c30384019837681fb0a84171826d0c7a522c00483ad0fa61f92077c0ef001103e6acd8177014e0a7442440f7845203ea069c06701a503ce21392a50062007c13b4093870603c435480808123024c04880b50fe21bd204fc089013e237a050c0450091023e050863d011d027e091809e81e30c4c04bc383012d03be9c180ed87060312075c5710ac901b609f80090c0e01b4022853e81cf1534000400fa8d6003a037c31100dd02de06782f880e714dc03940a38a5604c202fc05f01ce0c4a041c52f0e6d017e02f938480f757348a7891c80bf020c06180e7062601ec02f85b90c6a02dc1788047014618d40d194df016e0b2c39b8525030a10b4899407b80f6182c09f402f8b721adc01740e98c160bc409f40e7808a054a06dc1450876192a06cc22f1042072406ace4104c63e0a04ac38300c9021e04a808f0106019c04340d38706018a02cc3830101011624d95c7008a015e17f8631092a510447c92610a21011631884a92b8e195c7b1849501c60bfc24d8057104a065420f8275014e0114348856c8013002402c40d1801203aa064c0090c4d02f600480bc818f002420b40c580121e3a061c00910090306004874c817700242f140b78012242205ac009110502be0048d18814b002464740a38012310a050c00919c102760048ae281330024584409780122c8204ac0091759023e0048ce281170024651408780123422041c00918d102060048b2480ff00245c7407b80122d32036c00916e501ae0048afe80cb002455a406380122bca030c1490012543202fc00918d2071c189402f862200ba02dc129280614ac5414059906e3152028c62f004901362a38000809707c4135826723323902001c003075d011e001862a8087000c3b5403f800617c201ec003250500ee001892e8073000c8b2403380065082017c0030d2500ae3568326804f000c9fa402580061b3a011c4b1067a4dc2009c39703be1dbc060401180064422007c635001b1ef4000400380061a5c364800d00a208bc985820b0f19003604e869902721b24011800d056a002434b869501a100368c68002800f53bca7682ca8007001c001803300461b2c3648673090212942548042800f001c008800d0d0a1a54007818d0049003e01180071bd200346e982bb1a9603bc04380330cca1a5c34c83b905ea1d543768b7925d600ec6df83db1b01001e342800706d60044019867f001a000c01186cb0d2a1b243418673093656a42b586ab0a060d34007835700990046342801100661294001800d0cfe565c0e6834d004d00460018033094a12040154007800615840038093000600cc01186c90ce612a416c812e800f001c340867f001a17f400180110946004c342800d007a008c36482af0a61004e34283690d961a5c34192ff07fd00360068033094a12a400184810af6008c36586c90ce60b7402183050386)))) (q (q (ReplayFast.packedGroup 6 0x3401b8237004a010c10e803b0081010e0048089001a1fd401c4041801a542401c403b80120134006800b069e00ec010cab3004227e201dc009005e003411b804d007254c43af87a326f20bca01bc00900160f0c01780890272003c01c801505fe05b406c4031801200bc044804d001604e4007800d000200e429281f1046e001c001801509361a7426494170c721cdc02883ed025604b44cf402b805e00340214029881200e2011c00905fe002c06d800f069e225438b400f801e008c0228a5e804700340c1400f801a13ec227800f004616fcae3863105fe308c31c826d00521f0c22c40298012003427d80150971008e01c838314d5003e0178022801b003c01780390482003c0178077005218d4006800f005e00e41c1860b15d900a60148611001200ac007802f009a339a015c009001e00bc01894ef000214940158d01050233ea015c611005300bc0078023848200e2007c039001e04b4095835f004600a431a800d007500a601c800f02560d7c01784008047003c017816d0071003e01c83830052010401b8023001d0036004800b069e0032011c0090c6a002c1a780010c1601343de800900160d3c01c8ab1079e0c3c0159370801f00240238039001e29ac53485b70046013453140478012002c1a78a58805700243d2876100720c74390879b0ec60004292802a806f002401c838300160d3c01b830f14b218445574037801200e40008525008200dc26887a50ec21c843cd8763063a0134004800b00720e0c1a780470092296425c85c700450126004800b069e00042928611155e00ae0a5817f005500de2588037008f00e41c18a630c222bda020c029001200e41af83830c221704007803b8c1626a2018c089001100a60048089001201343f3800900720e0c1c0800b069e29d45408a7f228a2a32010c08518ed002e004946b003e00bc00583f5020e027c085804101c9002e004804709d600bc09c801f0072002c1af803b011201040028021005217b42f085df1f4e3ebc5fe848d0062053c0b18f8701e607947ab403ba8d60022005c009001651ac02c400b801200bc09c80551f4e00040248089008e13ac0a084f51f5a139c0ed8f77001610e494b804f007607247c34059805e04e402384eb0571010600f81e3008101560048001003e00bc09c84331c8e51ac13582631f3e535c00240498012007c024803880a300e40178a1b024e2b9a023c0390706002400f804d079e011c0288afd002a026a028c009009a007c1e7860b008d0126a3582b708060012023c009007201341e94045870600e2021d5130071010602a8254807700242e986c2807300240208039017e0224165802f183600ec6138085152901060048045008200540234041801201240a4803b017e022416580010a4a0104140946b008501060048049007602fc0448041059501260048045029200ec04482cb005e00042928c2d002a30cc1408c36808b00240a4803b01120b2c01780010a4a011461b828118660f94004803b01120b2c00085250552571a022c009007602fc04482cb28d60114021c043154d0116004803b00021494224879d0f760224a6e82ca8077002405f8089059600bc01c8037000214946148c1d0076005461d8b4102922a6401ec12903b2024201dc0371882011401b803b07d600bc6148039183a0fb461d940b0c6a122201dc009006e000405f8089059600bc614852500f62a6201cc009006e00e401d8047002a51ac0a4803d188201161e7860b168100f6017803d185e2cfc3058c32807b002405f8089059600f45518a9f0c76011201ec009017e022416581d9007a016c5f6860b17e1011e00480bf01120b2c01b802f187630b454e808518ad00ee00480bf01120b2c01c8037005e4534a358c3b185a2a7401d8bea8073126c01c404584f22a9a021c1d9010a016c5f94039801200dc0178089059602fc01c8c4118660106551808518cd00e601c861114ae00f60048089059602fc01b8b41010a2d3a01dc1d900b500e60178c37001202fc017803718522a5c04482cb06e2052201bc04d001100d603a804b04d23e12012c11301a90066004834f0786148c44f81f080070024012802f000e01340018237002a18c40289417102622744d58381003201dc01b811080070024017804d000e51ac09c80010d7e1494332860b0c220fd4a0b85b9229a519c00189ab113a0ba41c080bf006a19a43f487bf0b3e1d2c20940358c7a1322017c0e7001100b601c855c804f07d40eb88a8803f5004004401d82723df200dc02d0011005e944800982a6002400b80c3009216241434017802e031c0508009002e017c11c805d06ea0b0c052808b01a2020a00bc04900be02840788383004d004606e915a8013012402f80c300920e0c00480270035002600b81530092027c1c1806300ca050c008830f013a0fcc3288008802f054c02480170185006e0a980a101e1005ea358017005e51ac138801c802f51ac1388311002e007c00d86b9003a12f411580428037005c00f801b28d60e7c9c3827f077209c4039868701ee01b200bd46b008a4e1c05d865904fe2b741388311003a064c1518047006a15c400b4035826a237c11983fd03ce15447de402f82a64e1c13f8add04e200ec119802f023e130c01a403b82a6011411580ee804f02640a98045017a0204013806b007a) (ReplayFast.packedGroup 5 0xac031805700aa021402540158012181c02e400d80ca002a002c005063e0032008c0750091002e0068004800f0dec02b933500a90016011806b00c601f4003802f0012012409c800b003e00147bb860b0029001e00f807d009204e403c80051eee0054303807a800b01ac03c804900560fd40858007047e00142fa8255099200048198077002101e609c8049020e01e47bb407d80da01aa000c4c902160e3c03e800107360152008c01105b6433a022c0bf06f60112017c02f007f103c01f400180020a7a00ac00103b9002600a800880a700040294083800202aa040c001058901fe000818e80fb000420d407b8002056203cc001061901de00087a080eb55140044073800201e2038c00129e101be000887a80db153c004406ba21e0022034c76500110196359800880c7153400440618002329a02fc00115a501760008cbc80b7000456b405980022b7a02bc00107f5015600080cc80a30004652404f8002301a026c00115a9012e0008ada809300040fa404780022822022c0011339010e0008a128083000450b403f80022cf201dc001181d00e60008c18806f00045b7403580022da2019c001197100c60008cc4805f00041bd84d6805b0004a11402b8a8e0022014d1490011009e0568008804b5524004400380062a5a011d36f0011008600094fc80330024000854d06e5003e00082c6801b00041a8400b800208dc013400380020dfc066400180720e0c017800b15de0024026802f00162b9c010801515d6009404494ef0032000c0008525275a1f14a74400b8012008400c8015007200341878003005e0224026800f0002002c35f852501ae26944d189a71362232c25886ad0afa18e49fb860709ee16cc92989a88033002410e8015004600a2006c00900160d3c017810b011204e4007800d000200e41c187fb02a22acc24d95c70c62015c011843b092a12a42178c210752006407c4021801a00e4021802b005a0104010914505cd00b6004804d001a0bcc01c40038012000421d800280430024026800d00160d3c0104025805e53dc01c4003805e00e4012803100062aec0048003011200cca7040038012002c044802d0d220d3c5ee800f06de0da401a8559000500ce01c808d001200cc005834f000200e42929379006a1e941e583790e42074c0be814b0ff500ce004800b005a1a441a78bdd006e00d41b48032806b002c0178139001e466401a804b1c8900de004804d073a00e2019c009009a1cea016c00901120004005834f0d7e00b4291803280630024005834f17ba003400086bf077a00fc348836908221d0a012c02f0062009401582ff00ed00960178139001e)) (q (ReplayFast.packedGroup 4 0x3402a800307da014c028852729d21e749b88046801b01d400280030706016a004c01900aa04b40338034800f000c1c1804c800b001400c8003005a181c001835f0256003412280150052009c00c8003048a001c3f9400380060016000800900fd000e000801f059600a4002800d00d200845ed80190a4a53a43ce849b000654740074005800a002e0048000800b00ec01c801b00320154292806d00560004165805729d21e74a8e849b009d000600080bf07060114000c0190002002c095802c800300a400c80050016007c16580010992000c11b80830252004454c400180320002008c13d0291001600280190016004416584c9000604a429a801300522a62009d14b02d24dd2008c00b00320094085400b802600fc00580730c1601ba005c019002601d40088023059607840058245167e429c29a801d1681002e00c806f0022004c01780750596008c0f082ed001604e40408f74805f004c00680270596008c0f0801b005600bc39f90a7158100be00c810c8047004c006806f007201a400c8055004e0b2c0158057038e09e200ec02b0039004e009801f804a002a009c06f00320dd4038837b00aa0084002802900ae001c353857d26e6190c320937b014606b400940158c8a192432280370c8a18fc0058065004e005403480330086) (q (ReplayFast.packedGroup 1 0x34001800f000a005c292801100a2002402f4011803200a402b805522621e74a74805900c200c4020803d108500160028072801f00640148057000e) (ReplayFast.packedGroup 0 0x2c001837b000a126c0004005800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34046 : (runProg 6 (evenMask 217) (s34046,get4 s34046 0) p34046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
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
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h78 h84 h90 h100 h104 h109 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s34046 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,Z7280,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4819 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1750 100),(R Z5337 u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2665,(R Z6566 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R Z165 u36 36),(R Z4115 u78 78),(R Z7588 u28 28),(R Z165 u36 36)⟩,⟨Z1070,(R Z4930 u78 78),Z1070,Z1070⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5515,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2951 121),Z6780,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4303 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1224,(R (R Z5028 u78 78) u127 127),Z1224,Z1224⟩,⟨Z2220,(R Z5778 u127 127),Z2220,Z2220⟩,⟨Z3384,Z6893,Z3384,Z3384⟩⟩,⟨⟨(R Z572 u28 28),(R Z4706 u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5151 u84 84),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2418,Z6134,Z2418,Z2418⟩,⟨Z3645,Z7081,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3988 u76 76) u90 90),Z7384,(R u65 Z24 65)⟩,⟨Z877,(R Z4863 u76 76),Z877,Z877⟩,⟨(R u100 Z1797 100),(R Z5368 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2735,Z6698,Z2735,Z2735⟩⟩,⟨⟨Z267,(R Z4150 u84 84),Z7639,Z267⟩,⟨Z1106,(R (R (R Z4948 u78 78) u90 90) u117 117),Z1106,Z1106⟩,⟨(R u104 Z2071 104),(R Z5585 u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3021 57),Z6806,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z436,(R Z4366 u127 127),Z436,Z436⟩,⟨Z1358,(R Z5054 u78 78),Z1358,Z1358⟩,⟨Z2240,Z5841,Z2240,Z2240⟩,⟨Z3439,Z6937,Z3439,Z3439⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4741 u76 76) u78 78),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1581,(R Z5184 u84 84),Z1581,Z1581⟩,⟨(R u104 Z2482 104),Z6298,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3712,Z7124,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4046 u76 76) u127 127),Z7475,(R u1 Z40 1)⟩,⟨Z938,(R Z4889 u76 76),Z938,Z938⟩,⟨Z1874,(R Z5387 u90 90),Z1874,Z1874⟩,⟨Z2833,Z6734,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4188 u84 84) u127 127),Z7719,(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R Z4973 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z5644,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6829 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z493,(R Z4466 u127 127),Z493,Z493⟩,⟨Z1387,(R (R Z5079 u84 84) u90 90),Z1387,Z1387⟩,⟨(R u100 Z2270 100),Z5970,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3505,Z7009,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4762 u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1640,(R (R Z5204 u90 90) u117 117),Z1640,Z1640⟩,⟨(R u121 Z2548 121),Z6370,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3763,Z7184,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z87,(R Z4082 u78 78),Z7521,Z87⟩,⟨(R u52 Z977 52),(R (R Z4911 u78 78) u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u104 Z1954 104),(R (R Z5413 u90 90) u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2876 u127 127),Z6755,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4263 u90 90),(R Z7765 u28 28),(R u71 Z332 71)⟩,⟨Z1177,(R (R Z5008 u78 78) u117 117),Z1177,Z1177⟩,⟨Z2183,Z5750,Z2183,Z2183⟩,⟨Z3328,Z6863,Z3328,Z3328⟩⟩,⟨⟨(R Z541 u76 76),Z4611,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1484,(R Z5102 u84 84),Z1484,Z1484⟩,⟨(R u109 Z2336 109),Z6050,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3570,Z7055,Z3570,Z3570⟩⟩,⟨⟨Z777,(R (R Z4790 u76 76) u90 90),Z777,Z777⟩,⟨(R u65 Z1700 65),Z5301,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2623 52),Z6462,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3824,Z7231,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,Z7295,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z4827 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,(R Z5342 u90 90),Z1757,Z1757⟩,⟨(R u52 Z2671 52),Z6590,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4123 u84 84),(R Z7593 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1075 u117 117),(R Z4934 u78 78),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2019 71),(R Z5520 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z6789,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4308 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1232,(R Z5040 u78 78),Z1232,Z1232⟩,⟨Z2225,(R Z5788 u127 127),Z2225,Z2225⟩,⟨Z3390,Z6898,Z3390,Z3390⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z4720 u117 117) u127 127),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1554,(R Z5158 u84 84),Z1554,Z1554⟩,⟨(R Z2427 u45 45),Z6158,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3661,Z7086,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3998 u76 76),Z7412,(R u65 Z28 65)⟩,⟨Z897,(R (R Z4867 u76 76) u127 127),Z897,Z897⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5373 u90 90),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6716,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z285,(R Z4162 u84 84),(R Z7651 u28 28),Z285⟩,⟨Z1118,(R Z4952 u78 78),Z1118,Z1118⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5608,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u57 Z3031 57),Z6811,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z453,Z4402,Z453,Z453⟩,⟨Z1369,(R Z5058 u84 84),Z1369,Z1369⟩,⟨Z2245,Z5855,Z2245,Z2245⟩,⟨Z3446,Z6948,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4746 u76 76) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1590,(R Z5190 u84 84),Z1590,Z1590⟩,⟨(R u104 Z2491 104),Z6314,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3719,(R Z7131 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4055 u78 78),(R Z7491 u28 28),(R u1 Z44 1)⟩,⟨Z943,(R Z4895 u76 76),Z943,Z943⟩,⟨(R u109 Z1899 109),(R (R Z5399 u90 90) u117 117),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2839,Z6739,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z319 71),Z4200,(R Z7734 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R Z4977 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2140,Z5708,Z2140,Z2140⟩,⟨(R u126 Z3204 126),Z6836,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z500,Z4554,Z500,Z500⟩,⟨Z1391,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1391,Z1391⟩,⟨(R u100 Z2279 100),(R Z5990 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3521,Z7023,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4768 u76 76) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5216,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u52 Z2576 52),Z6390,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3780,Z7199,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4087 u78 78),Z7546,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u52 Z986 52),(R (R Z4916 u78 78) u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u104 Z1963 104),(R (R Z5417 u90 90) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6760,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4275 u90 90),Z7814,(R u7 Z336 7)⟩,⟨Z1195,(R Z5014 u78 78),Z1195,Z1195⟩,⟨Z2188,Z5756,Z2188,Z2188⟩,⟨Z3351,Z6870,Z3351,Z3351⟩⟩,⟨⟨Z547,Z4654,Z547,Z547⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5120 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6066,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3608,Z7061,Z3608,Z3608⟩⟩,⟨⟨Z783,(R (R (R Z4795 u76 76) u90 90) u117 117),Z783,Z783⟩,⟨Z1706,(R Z5320 u90 90),Z1706,Z1706⟩,⟨Z2651,Z6498,Z2651,Z2651⟩,⟨Z3831,(R Z7248 u28 28),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3967,Z7303,(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z4833 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1779,(R Z5347 u90 90),Z1779,Z1779⟩,⟨(R u52 Z2679 52),Z6618,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4128 u84 84) u90 90),Z7614,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u30 Z1081 30),(R (R Z4938 u78 78) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5566,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u121 Z2963 121),Z6795,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4330,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),(R Z5044 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2232,Z5800,Z2232,Z2232⟩,⟨Z3422,Z6919,Z3422,Z3422⟩⟩,⟨⟨(R u109 Z641 109),(R Z4732 u127 127),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1563,(R Z5172 u84 84),Z1563,Z1563⟩,⟨(R u109 Z2438 109),Z6182,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3670,Z7096,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4022 u76 76),Z7437,(R u65 Z32 65)⟩,⟨(R Z913 u84 84),(R (R Z4872 u76 76) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5378 u90 90) u117 117),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u126 Z2813 126),(R Z6721 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4172 u84 84),Z7672,(R Z295 u78 78)⟩,⟨(R Z1126 u94 94),(R Z4961 u78 78),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2086 57),Z5618,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),Z6817,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z462,Z4416,Z462,Z462⟩,⟨Z1375,(R Z5067 u84 84),Z1375,Z1375⟩,⟨Z2252,Z5866,Z2252,Z2252⟩,⟨Z3470,Z6964,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4750 u76 76) u78 78) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1602 u127 127),(R Z5194 u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2503 u128 128),Z6334,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3732,Z7141,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4060 u78 78) u90 90),Z7501,(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R (R Z4902 u76 76) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,(R (R Z5404 u90 90) u117 117),Z1931,Z1931⟩,⟨Z2850,Z6745,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z324 71),Z4231,(R Z7740 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R Z4982 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5722,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3231,(R Z6841 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z517,Z4570,Z517,Z517⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5088 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2291 u76 76),Z6006,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3545,Z7039,Z3545,Z3545⟩⟩,⟨⟨Z754,(R Z4778 u76 76),Z754,Z754⟩,⟨(R u1 Z1663 1),Z5271,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u116 116),(R Z6410 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3801,Z7208,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4102 u78 78),Z7561,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,(R (R (R Z4920 u78 78) u84 84) u127 127),Z1038,Z1038⟩,⟨(R u7 Z1990 7),Z5437,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u104 Z2920 104),Z6765,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4286 u90 90),Z7827,(R u7 Z342 7)⟩,⟨Z1203,(R Z5018 u78 78),Z1203,Z1203⟩,⟨Z2198,Z5769,Z2198,Z2198⟩,⟨Z3357,Z6885,Z3357,Z3357⟩⟩,⟨⟨Z553,Z4684,Z553,Z553⟩,⟨(R Z1499 u125 125),(R Z5124 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6086,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3613,Z7069,Z3613,Z3613⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4799 u76 76),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R Z1735 u36 36),(R Z5324 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2657,Z6518,Z2657,Z2657⟩,⟨Z3854,(R Z7256 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3978 u76 76) u84 84),(R Z7358 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R Z4850 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1789 u36 36),(R (R Z5351 u90 90) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u52 (R Z2690 u36 36) 52),Z6650,(R u52 (R Z2690 u36 36) 52),(R u52 (R Z2690 u36 36) 52)⟩⟩,⟨⟨Z247,(R Z4136 u84 84),Z7622,Z247⟩,⟨(R u30 Z1090 30),(R (R Z4943 u78 78) u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5578,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6800,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4352,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z5048 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2236,Z5814,Z2236,Z2236⟩,⟨Z3428,Z6925,Z3428,Z3428⟩⟩,⟨⟨Z654,(R (R Z4736 u76 76) u78 78),Z654,Z654⟩,⟨Z1577,(R Z5180 u84 84),Z1577,Z1577⟩,⟨Z2461,Z6218,Z2461,Z2461⟩,⟨Z3677,Z7104,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4038 u76 76),(R Z7452 u28 28),(R u1 Z36 1)⟩,⟨Z917,(R Z4884 u76 76),Z917,Z917⟩,⟨(R u100 Z1859 100),(R Z5383 u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2825,Z6728,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),(R Z4182 u84 84),Z7712,(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z4966 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z5635,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),Z6823,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4448,(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1379,(R (R Z5073 u84 84) u90 90),Z1379,Z1379⟩,⟨Z2261,(R Z5872 u127 127),Z2261,Z2261⟩,⟨Z3498,(R Z6992 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4755 u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,(R Z5199 u90 90),Z1606,Z1606⟩,⟨(R u121 Z2535 121),Z6354,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3758,Z7159,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4068 u78 78),Z7513,(R u65 Z68 65)⟩,⟨Z971,(R (R Z4906 u78 78) u84 84),Z971,Z971⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5408 u90 90) u117 117),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6751,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4248,(R Z7751 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R (R Z4987 u78 78) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2166,Z5740,Z2166,Z2166⟩,⟨Z3318,Z6850,Z3318,Z3318⟩⟩,⟨⟨Z532,(R Z4586 u127 127),Z532,Z532⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5096 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u109 Z2328 109),Z6030,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3550,Z7046,Z3550,Z3550⟩⟩,⟨⟨Z771,(R (R Z4784 u76 76) u90 90),Z771,Z771⟩,⟨(R u65 Z1692 65),Z5282,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6426,Z2613,Z2613⟩,⟨Z3808,Z7220,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4107 u78 78) u117 117),(R Z7578 u28 28),Z158⟩,⟨Z1047,(R Z4924 u78 78),Z1047,Z1047⟩,⟨(R u7 Z1996 7),(R Z5480 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z6773,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4295 u90 90),Z7839,(R u104 (R u71 Z364 71) 104)⟩,⟨Z1212,(R Z5024 u78 78),Z1212,Z1212⟩,⟨Z2212,Z5774,Z2212,Z2212⟩,⟨Z3375,Z6889,Z3375,Z3375⟩⟩,⟨⟨Z561,(R Z4694 u117 117),Z561,Z561⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5143 u84 84),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2391 126),Z6114,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3635,Z7073,Z3635,Z3635⟩⟩,⟨⟨(R Z809 u76 76),(R Z4810 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1741 100),(R Z5331 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2661 u116 116),(R Z6542 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3861,Z7272,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,Z7287,(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R Z4821 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1752 100),(R Z5338 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u52 Z2667 52),Z6570,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z166 u36 36),(R Z4116 u78 78),(R Z7589 u28 28),(R Z166 u36 36)⟩,⟨(R Z1072 u117 117),(R Z4931 u78 78),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5516,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2952 121),Z6782,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4304 u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1228,(R Z5036 u78 78),Z1228,Z1228⟩,⟨Z2222,Z5780,Z2222,Z2222⟩,⟨Z3385,Z6894,Z3385,Z3385⟩⟩,⟨⟨Z599,(R Z4708 u127 127),Z599,Z599⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5152 u84 84),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2420,Z6138,Z2420,Z2420⟩,⟨Z3647,Z7082,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3990 u76 76),Z7398,(R u65 Z25 65)⟩,⟨Z879,(R (R Z4864 u76 76) u117 117),Z879,Z879⟩,⟨(R u100 Z1799 100),(R (R Z5369 u90 90) u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6713,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z268,(R Z4152 u84 84),(R Z7645 u28 28),Z268⟩,⟨Z1109,(R (R Z4949 u78 78) u90 90),Z1109,Z1109⟩,⟨(R u104 Z2072 104),(R Z5586 u127 127),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z3022 57),Z6807,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,Z4372,Z440,Z440⟩,⟨(R Z1363 u28 28),(R (R Z5055 u78 78) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2241,Z5850,Z2241,Z2241⟩,⟨Z3441,Z6939,Z3441,Z3441⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4742 u76 76) u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1582,(R Z5185 u84 84),Z1582,Z1582⟩,⟨(R u104 Z2485 104),Z6302,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3713,(R Z7128 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4050 u78 78) u84 84),Z7483,(R u1 Z41 1)⟩,⟨Z940,(R Z4891 u76 76),Z940,Z940⟩,⟨(R Z1893 u45 45),(R Z5388 u90 90),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2834,Z6735,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z316 7),(R Z4190 u90 90),Z7727,(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R Z4974 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5646 u127 127),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6830,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z496,Z4531,Z496,Z496⟩,⟨Z1388,(R (R Z5081 u84 84) u90 90),Z1388,Z1388⟩,⟨(R u100 Z2273 100),Z5974,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3506,Z7016,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4763 u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1649,(R Z5205 u90 90),Z1649,Z1649⟩,⟨(R Z2556 u117 117),Z6374,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3775,Z7185,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z88,(R Z4083 u78 78),(R Z7522 u28 28),Z88⟩,⟨(R u52 Z980 52),(R (R Z4912 u78 78) u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1957,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1957,Z1957⟩,⟨(R (R Z2877 u117 117) u127 127),Z6756,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4264 u90 90),Z7776,(R u71 Z333 71)⟩,⟨Z1182,(R Z5010 u78 78),Z1182,Z1182⟩,⟨Z2185,(R Z5752 u127 127),Z2185,Z2185⟩,⟨Z3333,Z6865,Z3333,Z3333⟩⟩,⟨⟨(R Z543 u76 76),Z4614,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1485,(R Z5110 u84 84),Z1485,Z1485⟩,⟨(R u109 Z2339 109),Z6054,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3572,Z7056,Z3572,Z3572⟩⟩,⟨⟨Z779,(R (R Z4792 u76 76) u90 90),Z779,Z779⟩,⟨(R u65 Z1701 65),(R Z5302 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2625,Z6466,Z2625,Z2625⟩,⟨Z3825,Z7234,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3884,(R Z7297 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z4828 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,(R Z5343 u90 90),Z1758,Z1758⟩,⟨(R u52 Z2673 52),Z6598,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4124 u84 84),(R Z7594 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R Z4935 u78 78),Z1076,Z1076⟩,⟨(R u71 Z2021 71),Z5544,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),Z6790,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4310 u90 90) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1233 u84 84),(R (R Z5041 u78 78) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2226,Z5796,Z2226,Z2226⟩,⟨Z3413,Z6900,Z3413,Z3413⟩⟩,⟨⟨(R Z625 u45 45),Z4723,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1555,(R Z5159 u84 84),Z1555,Z1555⟩,⟨(R u109 Z2428 109),Z6166,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3663,Z7088,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4010 u76 76),(R Z7413 u28 28),(R u65 Z29 65)⟩,⟨Z909,(R Z4869 u76 76),Z909,Z909⟩,⟨(R u100 Z1846 100),(R Z5375 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2745 u61 61),Z6717,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z289,(R Z4164 u84 84),Z7663,Z289⟩,⟨Z1121,(R Z4953 u78 78),Z1121,Z1121⟩,⟨(R u104 Z2076 104),Z5610,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z3032 57),Z6812,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z456,Z4404,Z456,Z456⟩,⟨Z1370,(R Z5059 u84 84),Z1370,Z1370⟩,⟨Z2246,(R Z5856 u127 127),Z2246,Z2246⟩,⟨Z3447,Z6955,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4747 u76 76) u78 78) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1591,(R (R Z5191 u84 84) u127 127),Z1591,Z1591⟩,⟨Z2493,Z6318,Z2493,Z2493⟩,⟨Z3722,(R Z7133 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4056 u78 78),Z7494,(R u1 Z45 1)⟩,⟨Z958,(R Z4896 u76 76),Z958,Z958⟩,⟨(R u109 Z1908 109),(R Z5400 u90 90),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2847,Z6741,Z2847,Z2847⟩⟩,⟨⟨(R u71 Z320 71),Z4211,(R Z7735 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R (R Z4978 u78 78) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2145,Z5710,Z2145,Z2145⟩,⟨(R u126 Z3205 126),Z6838,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z503,Z4562,Z503,Z503⟩,⟨Z1392,(R (R Z5085 u84 84) u90 90),Z1392,Z1392⟩,⟨Z2280,Z5994,Z2280,Z2280⟩,⟨Z3522,Z7033,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z748 71),(R Z4774 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5233,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6398,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3782,Z7202,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4094 u78 78),Z7548,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u52 Z989 52),(R (R (R Z4917 u78 78) u84 84) u117 117),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u104 Z1965 104),Z5425,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u104 Z2907 104),Z6761,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4276 u90 90),Z7819,(R u7 Z337 7)⟩,⟨Z1198,(R Z5015 u78 78),Z1198,Z1198⟩,⟨Z2189,Z5758,Z2189,Z2189⟩,⟨Z3352,Z6871,Z3352,Z3352⟩⟩,⟨⟨Z548,Z4666,Z548,Z548⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5121 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6070,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3609,Z7064,Z3609,Z3609⟩⟩,⟨⟨Z784,(R (R Z4796 u76 76) u90 90),Z784,Z784⟩,⟨Z1712,(R Z5321 u90 90),Z1712,Z1712⟩,⟨Z2652,Z6502,Z2652,Z2652⟩,⟨Z3833,(R Z7250 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3974 u76 76) u78 78),Z7309,(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z4835 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,(R (R Z5348 u90 90) u117 117),Z1782,Z1782⟩,⟨(R u52 Z2681 52),Z6626,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4130 u84 84),Z7615,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R (R Z4939 u78 78) u90 90),Z1082,Z1082⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5570,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6796 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4334,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5045 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2233,Z5805,Z2233,Z2233⟩,⟨Z3424,Z6920,Z3424,Z3424⟩⟩,⟨⟨(R u109 Z644 109),(R (R (R Z4733 u76 76) u78 78) u84 84),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1566,(R Z5173 u84 84),Z1566,Z1566⟩,⟨(R u109 Z2440 109),Z6190,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3671,(R Z7097 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4030 u76 76),(R Z7444 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4873 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1853 100),(R Z5379 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 Z2815 126),Z6722,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z296,(R (R Z4176 u84 84) u117 117),Z7674,Z296⟩,⟨(R Z1127 u94 94),(R Z4963 u78 78),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2091 57),Z5623,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3048 121),Z6820,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z466,(R Z4418 u127 127),Z466,Z466⟩,⟨Z1376,(R Z5068 u84 84),Z1376,Z1376⟩,⟨Z2254,(R Z5868 u127 127),Z2254,Z2254⟩,⟨Z3471,Z6975,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4751 u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1603 u127 127),(R Z5195 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2507,Z6338,Z2507,Z2507⟩,⟨Z3753,Z7152,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4062 u78 78),Z7505,(R u65 Z65 65)⟩,⟨(R Z967 u84 84),(R (R Z4903 u76 76) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5405 u90 90),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2851,Z6748,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z325 71),(R Z4239 u117 117),(R Z7744 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R Z4984 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2160 u58 58),Z5723,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6844 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z518,Z4579,Z518,Z518⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5089 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u109 Z2322 109),Z6014,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3546,Z7040,Z3546,Z3546⟩⟩,⟨⟨Z758,(R Z4779 u76 76),Z758,Z758⟩,⟨(R u1 Z1666 1),Z5274,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2610 u116 116),Z6414,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3803,Z7211,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4103 u78 78),Z7563,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,(R (R Z4921 u78 78) u90 90),Z1041,Z1041⟩,⟨(R u7 Z1992 7),Z5438,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6767,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4290 u90 90),Z7829,(R u71 Z361 71)⟩,⟨Z1205,(R Z5019 u78 78),Z1205,Z1205⟩,⟨Z2204,Z5771,Z2204,Z2204⟩,⟨Z3359,Z6886,Z3359,Z3359⟩⟩,⟨⟨Z555,Z4688,Z555,Z555⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5125 u84 84),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6098,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3620,Z7070,Z3620,Z3620⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4800 u76 76),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R Z1736 u36 36),(R (R Z5326 u90 90) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2658,Z6522,Z2658,Z2658⟩,⟨Z3858,Z7258,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3980 u76 76) u84 84),Z7367,(R u65 Z21 65)⟩,⟨Z859,(R Z4859 u76 76),Z859,Z859⟩,⟨(R Z1790 u36 36),(R Z5363 u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u52 (R Z2691 u36 36) 52),Z6658,(R u52 (R Z2691 u36 36) 52),(R u52 (R Z2691 u36 36) 52)⟩⟩,⟨⟨Z261,(R Z4138 u84 84),Z7627,Z261⟩,⟨(R u30 Z1093 30),(R (R Z4945 u78 78) u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z5580 u127 127),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z3018,Z6802,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),(R Z4356 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1305 30),(R Z5049 u78 78),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2237,(R Z5815 u127 127),Z2237,Z2237⟩,⟨Z3430,Z6928,Z3430,Z3430⟩⟩,⟨⟨Z657,(R (R Z4737 u76 76) u78 78),Z657,Z657⟩,⟨Z1578,(R Z5181 u84 84),Z1578,Z1578⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6238,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3707,Z7111,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4039 u76 76),Z7468,(R u1 Z37 1)⟩,⟨Z921,(R Z4886 u76 76),Z921,Z921⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5384 u90 90),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2826,Z6731,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z306 7),(R Z4184 u84 84),Z7714,(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z4969 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z5638,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z6825,Z3071,Z3071⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4452,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1381,(R (R Z5074 u84 84) u90 90),Z1381,Z1381⟩,⟨(R Z2264 u36 36),Z5954,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3500,(R Z6994 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4758 u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,(R Z5201 u90 90),Z1614,Z1614⟩,⟨(R u121 Z2541 121),Z6358,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3759,Z7167,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4070 u78 78),Z7515,(R u65 Z69 65)⟩,⟨Z973,(R (R Z4907 u78 78) u84 84),Z973,Z973⟩,⟨(R u104 Z1951 104),(R Z5409 u90 90),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6752,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4254 u90 90),(R Z7753 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R Z4988 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2175,Z5741,Z2175,Z2175⟩,⟨Z3319,Z6853,Z3319,Z3319⟩⟩,⟨⟨Z535,Z4594,Z535,Z535⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5097 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u109 Z2330 109),Z6034,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3564,Z7049,Z3564,Z3564⟩⟩,⟨⟨Z773,(R (R Z4785 u76 76) u90 90),Z773,Z773⟩,⟨(R u65 Z1694 65),Z5292,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2614 52),Z6434,(R u52 Z2614 52),(R u52 Z2614 52)⟩,⟨Z3818,Z7223,Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z162,(R Z4110 u78 78),Z7581,Z162⟩,⟨Z1049,(R Z4926 u78 78),Z1049,Z1049⟩,⟨(R u7 Z1997 7),(R Z5498 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),Z6775,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4296 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1217,(R (R Z5025 u78 78) u117 117),Z1217,Z1217⟩,⟨Z2214,(R Z5775 u117 117),Z2214,Z2214⟩,⟨Z3376,Z6890,Z3376,Z3376⟩⟩,⟨⟨Z564,(R Z4696 u117 117),Z564,Z564⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5146 u84 84),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2401,Z6118,Z2401,Z2401⟩,⟨Z3641,Z7075,Z3641,Z3641⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4812 u76 76) u127 127),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1744,(R Z5333 u90 90),Z1744,Z1744⟩,⟨(R Z2662 u116 116),(R Z6546 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3863,Z7275,Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,Z7289,(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R Z4824 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1753 100),(R (R Z5339 u90 90) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u52 Z2668 52),Z6574,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4118 u78 78) u127 127),(R Z7590 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1073 u117 117),(R Z4932 u78 78),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2016 71),(R Z5517 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),(R Z6783 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4306 u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1229 u84 84),(R Z5037 u78 78),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2223,Z5781,Z2223,Z2223⟩,⟨Z3386,Z6895,Z3386,Z3386⟩⟩,⟨⟨Z620,(R Z4711 u117 117),Z620,Z620⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5154 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2423 u45 45),Z6142,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3649,Z7084,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3994 u76 76),(R Z7401 u28 28),(R u65 Z26 65)⟩,⟨Z882,(R Z4865 u76 76),Z882,Z882⟩,⟨Z1805,(R Z5371 u90 90),Z1805,Z1805⟩,⟨(R (R Z2741 u54 54) u61 61),Z6714,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z269,(R Z4154 u84 84),(R Z7648 u28 28),Z269⟩,⟨Z1114,(R (R Z4950 u78 78) u90 90),Z1114,Z1114⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5601,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u57 Z3029 57),(R Z6808 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z450,Z4396,Z450,Z450⟩,⟨(R Z1364 u28 28),(R (R Z5056 u78 78) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,(R Z5852 u127 127),Z2242,Z2242⟩,⟨Z3443,Z6942,Z3443,Z3443⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4744 u76 76) u78 78),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1584,(R (R Z5186 u84 84) u127 127),Z1584,Z1584⟩,⟨Z2487,Z6306,Z2487,Z2487⟩,⟨Z3715,(R Z7129 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4052 u78 78) u84 84),Z7485,(R u1 Z42 1)⟩,⟨Z941,(R Z4892 u76 76),Z941,Z941⟩,⟨Z1894,(R Z5397 u90 90),Z1894,Z1894⟩,⟨Z2836,Z6737,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z317 7),(R Z4191 u90 90),Z7729,(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R (R Z4975 u78 78) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5649 u117 117) u127 127),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R Z3120 u128 128),Z6832,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z497,Z4543,Z497,Z497⟩,⟨Z1389,(R (R Z5082 u84 84) u90 90),Z1389,Z1389⟩,⟨Z2274,Z5978,Z2274,Z2274⟩,⟨Z3517,Z7018,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4765 u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1653 u94 94),(R Z5206 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2560,Z6378,Z2560,Z2560⟩,⟨Z3776,(R Z7192 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4084 u78 78),(R Z7524 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R (R Z4914 u78 78) u84 84),Z982,Z982⟩,⟨Z1959,(R Z5415 u90 90),Z1959,Z1959⟩,⟨Z2878,Z6757,Z2878,Z2878⟩⟩,⟨⟨Z334,(R Z4270 u90 90),Z7783,Z334⟩,⟨Z1193,(R (R Z5011 u78 78) u127 127),Z1193,Z1193⟩,⟨Z2186,Z5754,Z2186,Z2186⟩,⟨Z3337,Z6866,Z3337,Z3337⟩⟩,⟨⟨(R Z544 u76 76),Z4616,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1487,(R Z5113 u84 84),Z1487,Z1487⟩,⟨(R (R u109 Z2342 109) u125 125),Z6058,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3575,(R Z7058 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z780,(R (R Z4793 u76 76) u90 90),Z780,Z780⟩,⟨(R u65 Z1703 65),(R Z5314 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2629,Z6478,Z2629,Z2629⟩,⟨Z3827,Z7241,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3885,Z7298,(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z4829 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,(R Z5345 u90 90),Z1763,Z1763⟩,⟨(R u52 Z2675 52),Z6602,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4126 u84 84) u90 90),(R Z7596 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R Z4936 u78 78) u127 127),Z1077,Z1077⟩,⟨(R u71 Z2022 71),Z5549,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),Z6793,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4312 u90 90) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z5042 u78 78),Z1235,Z1235⟩,⟨Z2228,Z5797,Z2228,Z2228⟩,⟨Z3415,Z6910,Z3415,Z3415⟩⟩,⟨⟨Z637,Z4724,Z637,Z637⟩,⟨Z1557,(R Z5160 u84 84),Z1557,Z1557⟩,⟨(R u109 Z2429 109),Z6174,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3666,Z7091,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4012 u76 76),Z7420,(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4870 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1848 100),(R Z5376 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u126 Z2809 126),Z6718,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z292,(R Z4168 u84 84),Z7667,Z292⟩,⟨(R Z1123 u94 94),(R Z4956 u78 78),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2080 104),Z5615,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u57 Z3034 57),Z6814,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z459,(R Z4408 u117 117),Z459,Z459⟩,⟨Z1372,(R Z5060 u84 84),Z1372,Z1372⟩,⟨Z2248,Z5860,Z2248,Z2248⟩,⟨Z3454,Z6960,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4748 u76 76) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1600,(R (R Z5192 u84 84) u127 127),Z1600,Z1600⟩,⟨(R u104 Z2495 104),Z6322,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3725,(R Z7134 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4058 u78 78) u90 90),Z7497,(R u65 Z62 65)⟩,⟨Z961,(R (R Z4897 u76 76) u127 127),Z961,Z961⟩,⟨(R Z1920 u117 117),(R Z5401 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2848,Z6742,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z321 71),Z4215,(R Z7737 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z4980 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,Z5715,Z2151,Z2151⟩,⟨(R u126 Z3207 126),(R Z6839 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z514,Z4566,Z514,Z514⟩,⟨Z1393,(R (R Z5086 u84 84) u90 90),Z1393,Z1393⟩,⟨(R u100 Z2282 100),Z5998,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3524,Z7037,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z749 71),(R Z4775 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5241,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2605,Z6402,Z2605,Z2605⟩,⟨Z3799,Z7204,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4095 u78 78),Z7551,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R (R Z4918 u78 78) u84 84),Z1023,Z1023⟩,⟨(R u104 Z1966 104),Z5426,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2908,Z6763,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z339 7),(R Z4278 u90 90),Z7820,(R u7 Z339 7)⟩,⟨Z1200,(R Z5016 u78 78),Z1200,Z1200⟩,⟨Z2194,Z5759,Z2194,Z2194⟩,⟨Z3353,Z6878,Z3353,Z3353⟩⟩,⟨⟨Z550,Z4668,Z550,Z550⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5122 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6074,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3610,Z7067,Z3610,Z3610⟩⟩,⟨⟨Z794,(R (R Z4797 u76 76) u90 90),Z794,Z794⟩,⟨Z1729,(R Z5322 u90 90),Z1729,Z1729⟩,⟨Z2655,Z6506,Z2655,Z2655⟩,⟨Z3837,(R Z7253 u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3975 u76 76) u78 78),(R Z7322 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R Z4836 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u36 36),(R Z5349 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u52 Z2684 52),Z6630,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4131 u84 84),Z7617,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 Z1084 30),(R (R Z4941 u78 78) u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5575,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6797,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4342,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R (R Z5046 u78 78) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2234,(R Z5806 u127 127),Z2234,Z2234⟩,⟨Z3425,(R Z6922 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4734 u76 76) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1569,(R Z5176 u84 84),Z1569,Z1569⟩,⟨(R Z2452 u127 127),(R Z6194 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3672,Z7098,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4032 u76 76),(R Z7446 u28 28),(R u65 Z34 65)⟩,⟨(R Z915 u90 90),(R Z4874 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5380 u90 90),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u126 Z2816 126),Z6724,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4179 u84 84),(R Z7690 u28 28),(R Z297 u78 78)⟩,⟨(R Z1128 u94 94),(R Z4964 u78 78),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2112 121),Z5632,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),Z6821,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4420 u127 127),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1377,(R Z5071 u84 84),Z1377,Z1377⟩,⟨Z2255,(R Z5869 u117 117),Z2255,Z2255⟩,⟨Z3472,Z6978,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1604 u127 127),(R Z5197 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2512 57),Z6346,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3754,Z7155,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4063 u78 78),Z7508,(R u65 Z66 65)⟩,⟨(R Z968 u84 84),(R (R Z4904 u78 78) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5406 u90 90),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2857,Z6749,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z326 71),Z4243,(R Z7748 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z4985 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5736,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6845 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z519,Z4582,Z519,Z519⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5092 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u109 Z2323 109),Z6018,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3547,Z7042,Z3547,Z3547⟩⟩,⟨⟨Z761,(R Z4781 u76 76),Z761,Z761⟩,⟨(R u1 Z1672 1),Z5275,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,Z6418,Z2611,Z2611⟩,⟨Z3805,Z7216,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z141,(R Z4104 u78 78),(R Z7568 u28 28),Z141⟩,⟨Z1044,(R Z4922 u78 78),Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z5441,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z6768,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4291 u90 90),Z7831,(R u71 Z362 71)⟩,⟨Z1207,(R (R Z5020 u78 78) u127 127),Z1207,Z1207⟩,⟨Z2207,Z5772,Z2207,Z2207⟩,⟨Z3372,Z6887,Z3372,Z3372⟩⟩,⟨⟨Z557,(R Z4691 u127 127),Z557,Z557⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5126 u84 84) u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2386 126),Z6102,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3632,Z7071,Z3632,Z3632⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4803 u76 76),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R Z1738 u36 36),(R Z5327 u90 90),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2659,(R Z6534 u28 28),Z2659,Z2659⟩,⟨Z3859,Z7261,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3983 u76 76),Z7377,(R u65 Z22 65)⟩,⟨Z864,(R Z4861 u76 76),Z864,Z864⟩,⟨Z1791,(R Z5364 u90 90),Z1791,Z1791⟩,⟨(R u52 (R Z2692 u36 36) 52),Z6670,(R u52 (R Z2692 u36 36) 52),(R u52 (R Z2692 u36 36) 52)⟩⟩,⟨⟨Z262,(R Z4140 u84 84),Z7631,Z262⟩,⟨Z1103,(R (R Z4946 u78 78) u90 90),Z1103,Z1103⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z5582 u117 117),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u57 Z3019 57),Z6803,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4362,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5052 u78 78) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2238,Z5838,Z2238,Z2238⟩,⟨Z3434,Z6934,Z3434,Z3434⟩⟩,⟨⟨Z663,(R (R Z4738 u76 76) u78 78),Z663,Z663⟩,⟨Z1579,(R (R Z5182 u84 84) u127 127),Z1579,Z1579⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6254 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3708,Z7114,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4042 u76 76),Z7471,(R u1 Z38 1)⟩,⟨Z924,(R Z4887 u76 76),Z924,Z924⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5385 u90 90),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2827,Z6732,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4186 u84 84) u127 127),Z7715,(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R Z4970 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5639 u117 117),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6826,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4462,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1384,(R (R Z5075 u84 84) u90 90),Z1384,Z1384⟩,⟨(R Z2266 u36 36),Z5958,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3501,(R Z6997 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4759 u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1637,(R Z5202 u90 90),Z1637,Z1637⟩,⟨(R u121 Z2542 121),(R Z6362 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3760,Z7169,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4071 u78 78),Z7516,(R u65 Z70 65)⟩,⟨(R u52 Z974 52),(R (R Z4908 u78 78) u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u104 Z1952 104),(R Z5410 u90 90),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2874 u117 117),Z6753,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4260 u90 90),(R Z7755 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R Z4989 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,Z5744,Z2177,Z2177⟩,⟨Z3322,Z6855,Z3322,Z3322⟩⟩,⟨⟨Z538,Z4602,Z538,Z538⟩,⟨Z1447,(R Z5100 u84 84),Z1447,Z1447⟩,⟨(R u109 Z2332 109),Z6042,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3568,Z7050,Z3568,Z3568⟩⟩,⟨⟨Z774,(R (R Z4788 u76 76) u90 90),Z774,Z774⟩,⟨(R u65 Z1695 65),Z5296,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2619 52),Z6446,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3821,Z7224,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4112 u78 78),Z7584,(R Z163 u36 36)⟩,⟨Z1051,(R Z4927 u78 78),Z1051,Z1051⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5502 u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6776,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4298 u90 90) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1222,(R Z5026 u78 78),Z1222,Z1222⟩,⟨Z2217,Z5776,Z2217,Z2217⟩,⟨Z3378,(R Z6891 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z569 u28 28),Z4702,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5148 u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2407,Z6126,Z2407,Z2407⟩,⟨Z3642,Z7078,Z3642,Z3642⟩⟩,⟨⟨Z811,(R Z4813 u76 76),Z811,Z811⟩,⟨Z1746,(R Z5334 u90 90),Z1746,Z1746⟩,⟨(R Z2663 u116 116),(R Z6554 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3866,Z7277,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,Z7294,(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R (R Z4825 u76 76) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1754 100),(R Z5341 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u52 Z2670 52),Z6586,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z194,(R (R Z4119 u78 78) u127 127),(R Z7591 u28 28),Z194⟩,⟨(R Z1074 u117 117),(R (R Z4933 u78 78) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2018 71),Z5519,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),Z6786,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,(R Z4307 u90 90),Z387,Z387⟩,⟨(R Z1231 u84 84),(R Z5039 u78 78),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2224,Z5786,Z2224,Z2224⟩,⟨Z3388,Z6897,Z3388,Z3388⟩⟩,⟨⟨(R Z621 u45 45),(R Z4716 u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1553,(R Z5155 u84 84),Z1553,Z1553⟩,⟨(R Z2425 u45 45),Z6154,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3651,(R Z7085 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3996 u76 76),Z7407,(R u65 Z27 65)⟩,⟨Z887,(R Z4866 u76 76),Z887,Z887⟩,⟨Z1817,(R (R Z5372 u90 90) u127 127),Z1817,Z1817⟩,⟨(R (R Z2743 u54 54) u61 61),Z6715,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z270,(R Z4156 u84 84),(R Z7649 u28 28),Z270⟩,⟨Z1115,(R (R (R Z4951 u78 78) u90 90) u127 127),Z1115,Z1115⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5607 u127 127),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u57 Z3030 57),Z6809,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z452,Z4400,Z452,Z452⟩,⟨(R Z1365 u28 28),(R (R Z5057 u84 84) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2243,Z5854,Z2243,Z2243⟩,⟨Z3445,Z6946,Z3445,Z3445⟩⟩,⟨⟨Z705,(R (R Z4745 u76 76) u78 78),Z705,Z705⟩,⟨Z1585,(R (R Z5187 u84 84) u117 117),Z1585,Z1585⟩,⟨(R u104 Z2489 104),(R Z6310 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3716,(R Z7130 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4054 u78 78),Z7490,(R u1 Z43 1)⟩,⟨Z942,(R (R Z4894 u76 76) u117 117),Z942,Z942⟩,⟨(R Z1897 u45 45),(R Z5398 u90 90),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2838,(R Z6738 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z318 71),(R Z4192 u90 90),(R Z7733 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R Z4976 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R Z5652 u127 127),Z2136,Z2136⟩,⟨(R (R Z3123 u116 116) u128 128),Z6835,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z499,Z4548,Z499,Z499⟩,⟨Z1390,(R (R Z5083 u84 84) u90 90),Z1390,Z1390⟩,⟨(R u100 Z2276 100),Z5986,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3519,Z7021,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4766 u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5207 u90 90) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u52 Z2564 52),Z6386,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3778,Z7198,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4086 u78 78),Z7535,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 Z983 52),(R (R Z4915 u78 78) u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1960,(R (R Z5416 u90 90) u127 127),Z1960,Z1960⟩,⟨(R u52 Z2885 52),Z6758,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4274 u90 90),Z7793,(R u7 Z335 7)⟩,⟨Z1194,(R Z5012 u78 78),Z1194,Z1194⟩,⟨Z2187,Z5755,Z2187,Z2187⟩,⟨Z3341,Z6868,Z3341,Z3341⟩⟩,⟨⟨Z545,(R Z4618 u127 127),Z545,Z545⟩,⟨Z1490,(R (R Z5114 u84 84) u127 127),Z1490,Z1490⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6062 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3606,Z7059,Z3606,Z3606⟩⟩,⟨⟨Z782,(R (R Z4794 u76 76) u90 90),Z782,Z782⟩,⟨(R u65 Z1704 65),(R Z5317 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R Z6494 u28 28),Z2632,Z2632⟩,⟨Z3830,Z7244,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3898 u78 78),Z7300,(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z4832 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R Z5346 u90 90),Z1765,Z1765⟩,⟨(R u52 Z2677 52),Z6614,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4127 u84 84) u90 90),Z7612,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R (R Z4937 u78 78) u90 90),Z1079,Z1079⟩,⟨(R u71 Z2023 71),Z5557,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z6794,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4318,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R (R Z5043 u78 78) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,Z5799,Z2230,Z2230⟩,⟨Z3420,Z6913,Z3420,Z3420⟩⟩,⟨⟨(R u109 Z638 109),(R Z4730 u127 127),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1560,(R Z5163 u84 84),Z1560,Z1560⟩,⟨Z2432,Z6178,Z2432,Z2432⟩,⟨Z3668,Z7095,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4014 u76 76),Z7427,(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4871 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5377 u90 90),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u126 Z2812 126),Z6720,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4170 u84 84),Z7669,(R Z294 u78 78)⟩,⟨(R Z1124 u94 94),(R Z4960 u78 78),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,(R Z5616 u127 127),Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z6815,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z460,Z4414,Z460,Z460⟩,⟨Z1373,(R Z5066 u84 84),Z1373,Z1373⟩,⟨Z2249,(R Z5864 u117 117),Z2249,Z2249⟩,⟨Z3469,(R Z6961 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4749 u76 76) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1601 u127 127),(R Z5193 u90 90),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u104 Z2498 104),Z6326,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3729,(R Z7136 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4059 u78 78) u90 90),Z7500,(R u65 Z63 65)⟩,⟨(R Z964 u84 84),(R Z4901 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1924,(R Z5403 u90 90),Z1924,Z1924⟩,⟨Z2849,Z6744,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z322 71),Z4219,(R Z7738 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z4981 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5718,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6840 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z515,Z4568,Z515,Z515⟩,⟨Z1427,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1427,Z1427⟩,⟨(R u100 Z2285 100),Z6002,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3525,Z7038,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z751 71),(R Z4777 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,Z5270,Z1659,Z1659⟩,⟨(R Z2607 u116 116),Z6406,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3800,(R Z7205 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4098 u78 78),Z7553,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R (R Z4919 u78 78) u84 84),Z1032,Z1032⟩,⟨Z1977,Z5429,Z1977,Z1977⟩,⟨(R u104 Z2914 104),Z6764,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4279 u90 90),Z7822,(R u7 Z340 7)⟩,⟨Z1201,(R (R Z5017 u78 78) u117 117),Z1201,Z1201⟩,⟨Z2196,Z5768,Z2196,Z2196⟩,⟨Z3355,Z6884,Z3355,Z3355⟩⟩,⟨⟨Z551,Z4683,Z551,Z551⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5123 u84 84) u117 117),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6078,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3611,Z7068,Z3611,Z3611⟩⟩,⟨⟨Z804,(R (R (R Z4798 u76 76) u90 90) u127 127),Z804,Z804⟩,⟨(R Z1734 u36 36),(R (R Z5323 u90 90) u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2656,Z6510,Z2656,Z2656⟩,⟨Z3840,(R Z7254 u28 28),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3976 u76 76) u78 78),Z7339,(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R (R Z4837 u76 76) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1788 u36 36),(R Z5350 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u52 (R Z2689 u36 36) 52),Z6638,(R u52 (R Z2689 u36 36) 52),(R u52 (R Z2689 u36 36) 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4132 u84 84),Z7619,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R Z4942 u78 78) u90 90),Z1088,Z1088⟩,⟨(R u104 Z2064 104),(R Z5576 u127 127),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6799,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4350,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R (R Z5047 u78 78) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,(R Z5810 u127 127),Z2235,Z2235⟩,⟨Z3427,Z6923,Z3427,Z3427⟩⟩,⟨⟨Z653,(R (R (R Z4735 u76 76) u78 78) u90 90),Z653,Z653⟩,⟨Z1574,(R Z5178 u84 84),Z1574,Z1574⟩,⟨Z2454,Z6202,Z2454,Z2454⟩,⟨Z3675,Z7103,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4034 u76 76) u117 117),(R Z7449 u28 28),Z35⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4883 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5381 u90 90) u127 127),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u126 Z2818 126),Z6725,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4180 u84 84),(R Z7693 u28 28),(R u7 Z304 7)⟩,⟨Z1129,(R (R Z4965 u78 78) u127 127),Z1129,Z1129⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5633,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z3059 121),Z6822,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4434,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1378,(R (R Z5072 u84 84) u127 127),Z1378,Z1378⟩,⟨Z2258,(R (R Z5871 u117 117) u127 127),Z2258,Z2258⟩,⟨Z3489,Z6988,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4754 u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1605 u127 127),(R Z5198 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2518 57),Z6350,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3756,Z7157,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4066 u78 78),(R Z7512 u28 28),(R u65 Z67 65)⟩,⟨Z969,(R (R (R Z4905 u78 78) u84 84) u90 90),Z969,Z969⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5407 u90 90) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2858,Z6750,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z327 71),Z4247,(R Z7750 u28 28),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R Z4986 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5738,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6847 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z531,Z4584,Z531,Z531⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5095 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u109 Z2326 109),Z6026,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3548,(R Z7043 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z770,(R Z4782 u76 76),Z770,Z770⟩,⟨(R u65 Z1689 65),Z5280,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2612 u116 116),Z6422,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3806,(R Z7217 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z155,(R (R Z4106 u78 78) u117 117),Z7571,Z155⟩,⟨Z1046,(R Z4923 u78 78),Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z5478,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z6770,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4294 u90 90),Z7837,(R u71 Z363 71)⟩,⟨Z1210,(R Z5023 u78 78),Z1210,Z1210⟩,⟨Z2210,(R Z5773 u127 127),Z2210,Z2210⟩,⟨Z3373,Z6888,Z3373,Z3373⟩⟩,⟨⟨Z559,(R Z4692 u127 127),Z559,Z559⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5142 u84 84),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2388 126),Z6110,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3633,(R Z7072 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R Z808 u78 78),(R Z4804 u76 76),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u100 Z1740 100),(R Z5330 u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2660 u116 116),(R Z6538 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3860,Z7262,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3986 u76 76) u90 90),Z7382,(R u65 Z23 65)⟩,⟨Z875,(R Z4862 u76 76),Z875,Z875⟩,⟨(R u100 Z1794 100),(R Z5366 u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2732,Z6690,Z2732,Z2732⟩⟩,⟨⟨Z265,(R Z4147 u84 84),Z7636,Z265⟩,⟨Z1105,(R (R Z4947 u78 78) u90 90),Z1105,Z1105⟩,⟨(R u104 Z2070 104),Z5584,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3020 57),Z6805,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4364,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R (R (R Z5053 u78 78) u117 117) u127 127),Z1341,Z1341⟩,⟨Z2239,Z5840,Z2239,Z2239⟩,⟨Z3437,(R Z6936 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4740 u76 76) u78 78),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1580,(R (R Z5183 u84 84) u117 117),Z1580,Z1580⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6294,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3710,(R Z7118 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4044 u76 76),Z7473,(R u1 Z39 1)⟩,⟨Z926,(R (R Z4888 u76 76) u127 127),Z926,Z926⟩,⟨Z1871,(R (R Z5386 u90 90) u117 117),Z1871,Z1871⟩,⟨Z2830,Z6733,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4187 u84 84) u127 127),Z7717,(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R Z4972 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),(R Z5642 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3107,Z6828,Z3107,Z3107⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z4464,(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1386,(R (R Z5078 u84 84) u90 90),Z1386,Z1386⟩,⟨Z2269,Z5962,Z2269,Z2269⟩,⟨Z3503,(R Z7000 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4761 u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1638,(R Z5203 u90 90),Z1638,Z1638⟩,⟨(R u121 Z2547 121),Z6366,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3762,Z7179,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4072 u78 78),Z7518,(R u65 Z71 65)⟩,⟨Z976,(R (R Z4910 u78 78) u84 84),Z976,Z976⟩,⟨(R u104 Z1953 104),(R (R Z5412 u90 90) u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6754 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4262 u90 90),(R Z7763 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R (R Z4990 u78 78) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2180,Z5745,Z2180,Z2180⟩,⟨Z3326,Z6856,Z3326,Z3326⟩⟩,⟨⟨(R Z540 u76 76),Z4604,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1461,(R (R Z5101 u84 84) u127 127),Z1461,Z1461⟩,⟨(R u109 Z2334 109),Z6046,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3569,Z7053,Z3569,Z3569⟩⟩,⟨⟨Z776,(R (R Z4789 u76 76) u90 90),Z776,Z776⟩,⟨(R u65 Z1698 65),Z5298,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2620 52),Z6450,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3823,Z7226,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4114 u78 78),Z7585,(R Z164 u36 36)⟩,⟨Z1054,(R Z4928 u78 78),Z1054,Z1054⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5508 u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2949 121),Z6779,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4300 u90 90) u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1223,(R Z5027 u78 78),Z1223,Z1223⟩,⟨Z2219,Z5777,Z2219,Z2219⟩,⟨Z3382,Z6892,Z3382,Z3382⟩⟩,⟨⟨(R Z570 u28 28),Z4704,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5150 u84 84),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2409,(R Z6130 u28 28),Z2409,Z2409⟩,⟨Z3644,Z7079,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z814 1),(R Z4816 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1749 100),(R (R Z5336 u90 90) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2664 u116 116),(R Z6558 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3868,Z7279,Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34046 ok34046)
