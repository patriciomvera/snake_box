import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s17037 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126451354222676) (lf 90117) (lf 90117)) (lf 7449600047) (lf 57731273252903) (lf 12214919222)) (node (node (lf 80999653353768227677749252) (lf 936825693675978764) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 141300197744825) (lf 62129454063665) (lf 125351439925272)) (node (node (lf 85771907383428) (lf 107764488110112) (lf 85771907383428) (lf 85771907383428)) (lf 59928551710789) (lf 3326223) (lf 12885770304)) (node (lf 2886000675) (lf 1794139) (lf 3490139) (lf 94566053920812))) (node (node (node (lf 1335443) (lf 1035953265466703968) (lf 1335443) (lf 1335443)) (lf 97318457409680) (lf 1908841) (lf 983051)) (node (node (lf 81605370723245044590002182) (lf 891794094777696276) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 15235342531) (lf 958549) (lf 10469900316)) (node (node (lf 120407194837147) (lf 828759099599880230) (lf 120407194837147) (lf 120407194837147)) (lf 8707854107422429315212) (lf 3178785) (lf 917588)) (node (lf 15369347237) (lf 6241869901) (lf 3359083) (lf 918839885153534016))) (node (node (node (lf 11074117765) (lf 130849736343584) (lf 11074117765) (lf 11074117765)) (lf 855785096552431766) (lf 7315742765) (lf 119854821228551)) (node (node (lf 2214731789) (lf 891813891356016662) (lf 2214731789) (lf 2214731789)) (lf 1468229558850871302) (lf 1711431637323710524) (lf 85769021292572)) (node (node (lf 121506572230805) (lf 1071964475802632260) (lf 121506572230805) (lf 121506572230805)) (lf 13893198023) (lf 3350935) (lf 15301804132)) (node (lf 1417261) (lf 6510338079) (lf 3473785) (lf 981896874993287244))) (node (node (node (lf 9739988966106397196292) (lf 936823494652723208) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1564735) (lf 7449960527) (lf 786456)) (node (node (lf 1204243) (lf 999883785980084250) (lf 1204243) (lf 1204243)) (lf 1712265) (lf 3514795) (lf 11543593004)) (node (lf 14966579355) (lf 1794259) (lf 3457357) (lf 1026915279752036396)) (node (lf 130304007577741) (lf 15369789635) (lf 3473791) (lf 112157703094348)))) (node (node (node (node (lf 155659) (lf 1026940568519573594) (lf 155659) (lf 155659)) (lf 16040468655) (lf 128108608643239) (lf 14630838362)) (node (node (lf 95118293082253) (lf 7453376395475658784780) (lf 95118293082253) (lf 95118293082253)) (lf 140750441922736) (lf 974965) (lf 8053932056)) (node (node (lf 12282159251) (lf 127555697704992) (lf 12282159251) (lf 12282159251)) (lf 59928551661581) (lf 3162391) (lf 119860458373196)) (node (lf 11476983971) (lf 12765570287955624935450) (lf 3375457) (lf 1026920777310175286))) (node (node (node (lf 872488965) (lf 7517061216) (lf 872488965) (lf 872488965)) (lf 1507492) (lf 66528037642341) (lf 100064618807350)) (node (node (lf 1433745) (lf 828753600833699860) (lf 1433745) (lf 1433745)) (lf 55531042086981) (lf 8121147447) (lf 8412634117704157593628)) (node (node (lf 14698143899) (lf 909828290939273254) (lf 14698143899) (lf 14698143899)) (lf 5436465223) (lf 3195173) (lf 126458467762266)) (node (lf 10847144907794593103878) (lf 6510321693) (lf 3285391) (lf 105560633147456))) (node (node (node (lf 13221798021) (lf 8191020976244990836744) (lf 13221798021) (lf 13221798021)) (lf 1107989974220062870) (lf 7315693645) (lf 126451891093511)) (node (node (lf 3288473609) (lf 7453367393773962166294) (lf 3288473609) (lf 3288473609)) (lf 1630405) (lf 17181802716) (lf 1035913683719208988)) (node (lf 120956816359564) (lf 1712209) (lf 3522881) (lf 917610)) (node (lf 33538124898341) (lf 14967070879) (lf 3219847) (lf 112157702914124))) (node (node (node (lf 9731907717) (lf 828753600028393480) (lf 9731907717) (lf 9731907717)) (lf 12953575607) (lf 110620845065368920025317422) (lf 917528)) (node (node (lf 10134659219) (lf 747687700647411744) (lf 10134659219) (lf 10134659219)) (lf 58829979623499) (lf 3227913) (lf 112162400469046)) (node (lf 53328528793625) (lf 14698569875) (lf 3260753) (lf 8486484153190006341676)) (node (lf 1062944631225090188) (lf 1876069) (lf 1105931) (lf 1026940568519524436)))) (node (node (node (node (lf 548899) (lf 8486529214475047567450) (lf 548899) (lf 548899)) (lf 12819226791) (lf 127008828350631) (lf 15301640203)) (node (node (lf 112711552835717) (lf 675621310113693716) (lf 112711552835717) (lf 112711552835717)) (lf 5033730115) (lf 679987) (lf 105563585773596)) (node (node (lf 18143619768329) (lf 1071964470836232224) (lf 18143619768329) (lf 18143619768329)) (lf 112713566560397) (lf 3326231) (lf 13691076684)) (node (lf 1351717) (lf 122610245001371) (lf 3514795) (lf 1026920777712959542))) (node (node (node (lf 1409392645) (lf 1035953266674679908) (lf 1409392645) (lf 1409392645)) (lf 34638307680295) (lf 13355938164705535475754) (lf 7114227719)) (node (node (lf 1302663) (lf 891795194289324054) (lf 1302663) (lf 1302663)) (lf 125907840311491) (lf 16577781943) (lf 1026906483659014172)) (node (node (lf 18143888236565) (lf 1071957877524906022) (lf 18143888236565) (lf 18143888236565)) (lf 6375989323) (lf 3309863) (lf 15301640288)) (node (lf 127005875298467) (lf 14832853197) (lf 3457393) (lf 981890279936835648))) (node (node (node (lf 319495) (lf 7010438362724686807048) (lf 319495) (lf 319495)) (lf 1556650) (lf 15906676909) (lf 10469212184)) (node (node (lf 5436219409) (lf 7674755344256643710998) (lf 5436219409) (lf 5436219409)) (lf 14027382921) (lf 210014640521278) (lf 100067101294636)) (node (lf 6375612447) (lf 12396716465226540220432) (lf 3211591) (lf 864785693569187884)) (node (lf 90673421238057828838834188) (lf 1585320401457348640) (lf 3441021) (lf 112157300359244))) (node (node (node (lf 352267) (lf 1044936277747367944) (lf 352267) (lf 352267)) (lf 12819292319) (lf 131407076245678) (lf 94566053412888)) (node (node (lf 14161240211) (lf 1044925280483049504) (lf 14161240211) (lf 14161240211)) (lf 120410282221763) (lf 3195149) (lf 12214681654)) (node (lf 53330676293661) (lf 12544308438262509764628) (lf 3424597) (lf 94565114314796)) (node (lf 3288719399) (lf 107598678076771388835266596) (lf 100064618266648) (lf 125351037239380)))) (node (node (node (node (lf 1597573) (lf 1035947768579670106) (lf 1597573) (lf 1597573)) (lf 62126769446957) (lf 8781695141208057757862) (lf 917511)) (node (node (lf 7527046280383705464964) (lf 747678904554356756) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 14161584323) (lf 1859795) (lf 10469769244)) (node (node (lf 1269787) (lf 1071967769371164704) (lf 1269787) (lf 1269787)) (lf 8707854109071898132676) (lf 3277083) (lf 786516)) (node (lf 11611185315) (lf 990912328639266970) (lf 3457381) (lf 100063612059702))) (node (node (node (lf 9463472261) (lf 126451354255462) (lf 9463472261) (lf 9463472261)) (lf 105015777091735) (lf 1941613) (lf 1026940568519524359)) (node (node (lf 1695919) (lf 828753600967917590) (lf 1695919) (lf 1695919)) (lf 125907840311429) (lf 206716307161204) (lf 8486484144393913319452)) (node (node (lf 85837127663781805736280076) (lf 7453376415266868084784) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 7449862223) (lf 3522861) (lf 983136)) (node (lf 90068884478223274941366282) (lf 1826911) (lf 3375481) (lf 1026926276210622528))) (node (node (node (lf 1368199) (lf 747672307484590088) (lf 1368199) (lf 1368199)) (lf 4362575917) (lf 7584211051) (lf 12885426200)) (node (node (lf 11879456905) (lf 792718200034033690) (lf 11879456905) (lf 11879456905)) (lf 14027366537) (lf 3252619) (lf 119858310889516)) (node (lf 6375596055) (lf 114912791199888) (lf 3342663) (lf 918828889097732140)) (node (lf 130303739125925) (lf 6913040483) (lf 3359103) (lf 1026932872340865100))) (node (node (node (lf 1400971) (lf 7674521151578461880332) (lf 1400971) (lf 1400971)) (lf 1441187619047702560) (lf 62129856716849) (lf 7114227736)) (node (node (lf 10182728842672787832836) (lf 891803990382395424) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 981897982089117834) (lf 3211535) (lf 12885590080)) (node (lf 87045020344130017658339344) (lf 1826967) (lf 3359067) (lf 1026915281094344748)) (node (lf 4228243499) (lf 1044961022799544484) (lf 10470088732) (lf 125351439925332))))) (node (node (node (node (node (lf 155653) (lf 7517061204) (lf 155653) (lf 155653)) (lf 11879702699) (lf 61029808136231) (lf 12886007872)) (node (node (lf 81000833945388945089052676) (lf 828753600296828940) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 141300197744817) (lf 13577312605488510992464) (lf 125351842578456)) (node (node (lf 1237015) (lf 108863999754272) (lf 1237015) (lf 1237015)) (lf 42336231399437) (lf 3195157) (lf 12885819456)) (node (lf 11208532131) (lf 52232909840411) (lf 3162463) (lf 94566053969964))) (node (node (node (lf 1597587) (lf 125351439925344) (lf 1597587) (lf 1597587)) (lf 864788446912544912) (lf 62129454243941) (lf 94565516541963)) (node (node (lf 1187979) (lf 936830091722489876) (lf 1187979) (lf 1187979)) (lf 14161633475) (lf 2023543) (lf 10469965852)) (node (node (lf 10537361555) (lf 855785095410728998) (lf 10537361555) (lf 10537361555)) (lf 8707854109071898083468) (lf 3244321) (lf 983124)) (node (lf 15369281669) (lf 6241869853) (lf 3391851) (lf 105559559405632))) (node (node (node (lf 13221601413) (lf 666607513789169672) (lf 13221601413) (lf 13221601413)) (lf 1107989974287311014) (lf 7584194661) (lf 7516979211)) (node (node (lf 3288473613) (lf 999900282413105174) (lf 3288473613) (lf 3288473613)) (lf 12027736546106338197510) (lf 2105581) (lf 85769423945756)) (node (node (lf 120956816408724) (lf 1071965575314260038) (lf 120956816408724) (lf 120956816408724)) (lf 14966972619) (lf 3408193) (lf 15435907174)) (node (lf 26941055131685) (lf 6376087631) (lf 3506553) (lf 112156629172300))) (node (node (node (lf 1188959098322862084) (lf 999873890375434248) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 4362592311) (lf 7449960495) (lf 15301640216)) (node (node (lf 1543675923) (lf 1044919782924877850) (lf 1543675923) (lf 1543675923)) (lf 1908873) (lf 3383707) (lf 11543642156)) (node (lf 12819095703) (lf 1728707) (lf 3178833) (lf 94565114216492)) (node (lf 792728653582860428) (lf 15369789603) (lf 3506559) (lf 112158239965260)))) (node (node (node (node (lf 286731) (lf 119853881753690) (lf 286731) (lf 286731)) (lf 11745452199) (lf 135805726957799) (lf 14630871130)) (node (node (lf 112710479126669) (lf 7674737324360576057356) (lf 112710479126669) (lf 112710479126669)) (lf 140750441873584) (lf 974947) (lf 8053981208)) (node (node (lf 819742003734659206) (lf 130854232637472) (lf 819742003734659206) (lf 819742003734659206)) (lf 100344827939109294114947140) (lf 3211543) (lf 13690994764)) (node (lf 15235080355) (lf 12765561280206010400794) (lf 3408225) (lf 100062672355382))) (node (node (node (lf 1409359877) (lf 8053981280) (lf 1409359877) (lf 1409359877)) (lf 1507476) (lf 15638257893) (lf 105562445267008)) (node (node (lf 1695889) (lf 8559982887014198624278) (lf 1695889) (lf 1695889)) (lf 11953940561512599404548) (lf 974951) (lf 918820093004709916)) (node (node (lf 14698111123) (lf 936849888703545382) (lf 14698111123) (lf 14698111123)) (lf 6376005711) (lf 3162407) (lf 14630600794)) (node (lf 10847144912192639614982) (lf 6241820749) (lf 3342703) (lf 8412697187890150195264))) (node (node (node (lf 1105927) (lf 6124994647185017716744) (lf 1105927) (lf 1105927)) (lf 12953526455) (lf 7315693613) (lf 126452897874022)) (node (node (lf 5435957257) (lf 7674728322658879438870) (lf 5435957257) (lf 5435957257)) (lf 15637995717) (lf 7449862207) (lf 85769424027676)) (node (lf 2214846491) (lf 62128917192781) (lf 3547567) (lf 983146)) (node (lf 33538393350181) (lf 122610177917086) (lf 3375485) (lf 112158239785036))) (node (node (node (lf 79174032212100) (lf 855785093397463048) (lf 79174032212100) (lf 79174032212100)) (lf 12953575599) (lf 16040902862) (lf 983064)) (node (node (lf 10403094675) (lf 882795691481792544) (lf 10403094675) (lf 10403094675)) (lf 99739700883462732043010058) (lf 3260681) (lf 12214599734)) (node (lf 53330676293663) (lf 12544308438262509879364) (lf 3342673) (lf 981879283881033772)) (node (lf 1062946280693858444) (lf 57731139018789) (lf 9060384779) (lf 119853881704532)))) (node (node (node (node (lf 1106053) (lf 1026940568922259546) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 135805189808295) (lf 15436144742)) (node (node (lf 112711552966797) (lf 6493929535256949604372) (lf 112711552966797) (lf 112711552966797)) (lf 5033746499) (lf 13651122103079349665842) (lf 112160655638556)) (node (node (lf 18143619751945) (lf 936857579513495584) (lf 18143619751945) (lf 18143619751945)) (lf 121509793849485) (lf 3490073) (lf 13691125836)) (node (lf 1315075282931302404) (lf 999920078253867210) (lf 3375461) (lf 1026920778115612726))) (node (node (node (lf 2483134469) (lf 125351842627684) (lf 2483134469) (lf 2483134469)) (lf 34638307581975) (lf 13355938164705535279146) (lf 7114227723)) (node (node (lf 1433735) (lf 999881586956828694) (lf 1433735) (lf 1433735)) (lf 15369609413) (lf 2023607) (lf 85769021194268)) (node (node (lf 18143888236557) (lf 891813892698193962) (lf 18143888236557) (lf 18143888236557)) (lf 7449731147) (lf 3326247) (lf 15435874400)) (node (lf 819750800901554310) (lf 14832853149) (lf 3482023) (lf 105560230592576))) (node (node (node (lf 581639) (lf 7305586267904576503816) (lf 581639) (lf 581639)) (lf 1556634) (lf 15906480301) (lf 85769020735512)) (node (node (lf 9731940489) (lf 8560226081394077073430) (lf 9731940489) (lf 9731940489)) (lf 1908935) (lf 210014103650366) (lf 105564659515436)) (node (lf 2080595991) (lf 12396716473473078771728) (lf 3227975) (lf 864785694508711980)) (node (lf 97318390292645) (lf 1585320401457250336) (lf 3473789) (lf 112157703012428))) (node (node (node (lf 614411) (lf 1071957875511640072) (lf 614411) (lf 614411)) (lf 864796144030826654) (lf 131407076245678) (lf 100063611633688)) (node (node (lf 945840594210685075) (lf 792724797103849504) (lf 945840594210685075) (lf 945840594210685075)) (lf 8043708269824413548682) (lf 3244301) (lf 12214730806)) (node (lf 53328528744465) (lf 1728663) (lf 3473749) (lf 94565516967980)) (node (lf 4228259887) (lf 107598678076773038304034852) (lf 9060384792) (lf 7114326100)))) (node (node (node (node (lf 1204359) (lf 1035947769116541018) (lf 1204359) (lf 1204359)) (lf 11215908654132681342992) (lf 9076843046387410583718) (lf 1106032)) (node (node (lf 7527046286980775231620) (lf 101165002129428) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 15235326147) (lf 16510632146) (lf 125354795368476)) (node (node (lf 10404098780955983101962) (lf 1071971067906097184) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 8117504253868195217548) (lf 3293467) (lf 15301640276)) (node (lf 125905692565667) (lf 999919527894007962) (lf 3506533) (lf 100063612108854))) (node (node (node (lf 10000343173) (lf 126451891126374) (lf 10000343173) (lf 10000343173)) (lf 135802505339063) (lf 7584194667) (lf 1026940568519524363)) (node (node (lf 7600842271574581133446) (lf 7305658333195195957270) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1468216364241534982) (lf 893021) (lf 981870487788011548)) (node (node (lf 85837127663780156267462668) (lf 7674737344151785357360) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 14027448523) (lf 3178801) (lf 126459138850916)) (node (lf 11745468587) (lf 53332690034767) (lf 3408249) (lf 1035933474928508992))) (node (node (node (lf 1630343) (lf 101164196823048) (lf 1630343) (lf 1630343)) (lf 4362575901) (lf 7584211047) (lf 13690830872)) (node (node (lf 14026940553) (lf 882790193923620890) (lf 14026940553) (lf 14026940553)) (lf 1908933) (lf 3318163) (lf 11543511084)) (node (lf 6375858207) (lf 1728595) (lf 3162443) (lf 918828889500385324)) (node (lf 130303739125901) (lf 7181475939) (lf 3383707) (lf 1026932872743518284))) (node (node (node (lf 1663115) (lf 8559964867118130970636) (lf 1663115) (lf 1663115)) (lf 1441187619047604256) (lf 62129722695761) (lf 7516880920)) (node (node (lf 10182981046450943836164) (lf 936839987327189024) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1679437) (lf 3244303) (lf 12885688384)) (node (lf 87046200935750735069642768) (lf 1630359) (lf 3391835) (lf 1035922479409578028)) (node (lf 7449468971) (lf 1062975421309026468) (lf 10470121500) (lf 125351842578516))))) (node (node (node (node (node (lf 286725) (lf 8053932116) (lf 286725) (lf 286725)) (lf 11879702695) (lf 108203214782563847118798918) (lf 13690830855)) (node (node (lf 81000834017446539126980612) (lf 7305703363693911605260) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 141300197695665) (lf 13577312605488510992432) (lf 126451354222616)) (node (node (lf 10256524826167014998022) (lf 114361557975072) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 59928820162629) (lf 3227925) (lf 12885884992)) (node (lf 11476967587) (lf 12765570287955625001034) (lf 3277151) (lf 864791192066850870))) (node (node (node (lf 1597603) (lf 125351842578528) (lf 1597603) (lf 1597603)) (lf 105564995960976) (lf 66527500755045) (lf 100064618512438)) (node (node (lf 1187975) (lf 999880487445200916) (lf 1187975) (lf 1187975)) (lf 15235375299) (lf 991351) (lf 774704904928591900)) (node (node (lf 120407060603027) (lf 882806693175001126) (lf 120407060603027) (lf 120407060603027)) (lf 1695823) (lf 3277089) (lf 14630518874)) (node (lf 1026915284114751620) (lf 6510321749) (lf 3441003) (lf 1026926274868314176))) (node (node (node (lf 11074183301) (lf 6493920521460625080328) (lf 11074183301) (lf 11074183301)) (lf 1107989974287310998) (lf 7584194637) (lf 125351842578443)) (node (node (lf 5435957261) (lf 1044936278686892054) (lf 5435957261) (lf 5435957261)) (lf 15503777987) (lf 2105565) (lf 1026906484061798428)) (node (node (lf 120956816408716) (lf 8781560013969997512772) (lf 120956816408716) (lf 120956816408716)) (lf 16040714443) (lf 3440961) (lf 15435956326)) (node (lf 33538393350187) (lf 12913153249393756454942) (lf 3539321) (lf 1026932871938080844))) (node (node (node (lf 1188963496369373188) (lf 1044909887320227848) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 4228309039) (lf 7449927759) (lf 15435874328)) (node (node (lf 1812111379) (lf 1071941381091754010) (lf 1812111379) (lf 1812111379)) (lf 1044949476048404616) (lf 3178761) (lf 11543707692)) (node (lf 14966841503) (lf 1728659) (lf 3211601) (lf 94565516869676)) (node (lf 1062946280693907620) (lf 15504007363) (lf 3539327) (lf 112158240014412)))) (node (node (node (node (lf 548875) (lf 119854284406874) (lf 548875) (lf 548875)) (lf 12819226795) (lf 131407277777095) (lf 1106016)) (node (node (lf 112711552868493) (lf 8560181039900245147660) (lf 112711552868493) (lf 112711552868493)) (lf 1597507) (lf 974931) (lf 94568469331996)) (node (node (lf 18143619768341) (lf 891820483057057824) (lf 18143619768341) (lf 18143619768341)) (lf 114912724082885) (lf 3227927) (lf 125358016593996)) (node (lf 15235113123) (lf 122610379350171) (lf 3440993) (lf 8412697182392592056374))) (node (node (node (lf 2483101701) (lf 1035953265735155812) (lf 2483101701) (lf 2483101701)) (lf 1343636) (lf 15638249700) (lf 112159515033676)) (node (node (lf 1433739) (lf 747680004065984534) (lf 1433739) (lf 1433739)) (lf 13758931139) (lf 974903) (lf 918820093407363100)) (node (node (lf 8043492070650799079562) (lf 999900283486847014) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 7449747535) (lf 3211559) (lf 14630649946)) (node (lf 88859811120685952352403462) (lf 6241820701) (lf 3375473) (lf 981890278997311552))) (node (node (node (lf 73735) (lf 6493929528659879837704) (lf 73735) (lf 73735)) (lf 12886417590) (lf 7315497005) (lf 7517061131)) (node (node (lf 3288604689) (lf 8560172038198548529174) (lf 3288604689) (lf 3288604689)) (lf 13356277897) (lf 210014640652382) (lf 85769960898588)) (node (lf 2214846487) (lf 62128917192721) (lf 3195205) (lf 983152)) (node (lf 26941055082509) (lf 53332689952801) (lf 3391869) (lf 981896875395989580))) (node (node (node (lf 106507) (lf 891813890416492552) (lf 106507) (lf 106507)) (lf 12953575583) (lf 16040902830) (lf 94563637493784)) (node (node (lf 14161191059) (lf 891802890870751264) (lf 14161191059) (lf 14161191059)) (lf 99740291179273090748661770) (lf 3326217) (lf 125356540198966)) (node (lf 35736342732825) (lf 12544308438262509879316) (lf 3375445) (lf 981879284283686956)) (node (lf 1433647) (lf 107598678076773038304280644) (lf 9060679691) (lf 119854284357716)))) (node (node (node (node (lf 1204357) (lf 1026940569324912730) (lf 1204357) (lf 1204357)) (lf 16040583343) (lf 9076870068535266394310) (lf 1106026)) (node (node (lf 6346382602072256233604) (lf 828744804740546580) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 5570617411) (lf 2023651) (lf 10469670940)) (node (node (lf 1261025489527685140) (lf 1044943972181000224) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 130305886871693) (lf 3162395) (lf 13691191372)) (node (lf 1315106069256880132) (lf 999920078253867162) (lf 3391845) (lf 1026920778652483638))) (node (node (node (lf 4630618117) (lf 125352379498596) (lf 4630618117) (lf 4630618117)) (lf 11437512784544503578662) (lf 13355929156955920744490) (lf 9329000532)) (node (node (lf 1695879) (lf 1044917583901622294) (lf 1695879) (lf 1695879)) (lf 13758931077) (lf 1693419988264583272) (lf 85769423847452)) (node (node (lf 18143888187405) (lf 1044936280029069354) (lf 18143888187405) (lf 18143888187405)) (lf 6375989319) (lf 3195179) (lf 868448)) (node (lf 1035923583015338118) (lf 14832738461) (lf 3424627) (lf 1026926275271098432))) (node (node (node (lf 1122439) (lf 8191029983444245594120) (lf 1122439) (lf 1122439)) (lf 12752076954) (lf 1957999) (lf 11543085080)) (node (node (lf 11879456909) (lf 8781587010278994346006) (lf 11879456909) (lf 11879456909)) (lf 1630345) (lf 2105536) (lf 112161729380396)) (node (lf 4228112411) (lf 14027448525) (lf 3260743) (lf 918828888426643500)) (node (lf 97318390292621) (lf 1585320401323032608) (lf 3506557) (lf 112158239883340))) (node (node (node (lf 1155211) (lf 7231799293808627335180) (lf 1155211) (lf 1155211)) (lf 1581121) (lf 62129856913489) (lf 105560230330392)) (node (node (lf 1220629) (lf 101166210138144) (lf 1220629) (lf 1220629)) (lf 927853687049044106) (lf 3326221) (lf 12214796342)) (node (lf 53330676293657) (lf 1827015) (lf 3490133) (lf 1026915280154820652)) (node (lf 7449485359) (lf 1062977070778040516) (lf 126452897726488) (lf 7516979284)))) (node (node (node (node (lf 1335431) (lf 119854284488794) (lf 1335431) (lf 1335431)) (lf 11216124826914795126800) (lf 9076870068535266164902) (lf 917515)) (node (node (lf 385041) (lf 855765297221861396) (lf 385041) (lf 385041)) (lf 13624729795) (lf 991349) (lf 126454307012636)) (node (node (lf 85232590831888008332066826) (lf 828753601907441700) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 8707800064226900869260) (lf 3391773) (lf 15435874388)) (node (lf 15369281699) (lf 6510321755) (lf 3359079) (lf 918839884214009920))) (node (node (node (lf 11074084997) (lf 126451891175526) (lf 11074084997) (lf 11074084997)) (lf 101717107859607) (lf 7315742821) (lf 1035947770123173978)) (node (node (lf 1187857) (lf 8560081966206000955414) (lf 1187857) (lf 1187857)) (lf 12027736546106338197510) (lf 892989) (lf 981870488190664732)) (node (node (lf 85837127663781805736230924) (lf 891817192172601406) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 14027448519) (lf 3359031) (lf 15301689444)) (node (lf 11611234467) (lf 6510338139) (lf 3424633) (lf 105561170198592))) (node (node (node (lf 1122313) (lf 882780298318970888) (lf 1122313) (lf 1122313)) (lf 4094009373) (lf 7584210991) (lf 688152)) (node (node (lf 14027202705) (lf 909811792090497050) (lf 14027202705) (lf 14027202705)) (lf 1613961) (lf 3350935) (lf 125355869110316)) (node (lf 10671579287) (lf 6107603027) (lf 3195211) (lf 918828890037256236)) (node (lf 97318390243469) (lf 7181492323) (lf 3408255) (lf 1035940071595622476))) (node (node (node (lf 1155085) (lf 7305604284502109274124) (lf 1155085) (lf 1155085)) (lf 1441187618913386528) (lf 62129722695729) (lf 119854821228568)) (node (node (lf 10537312403) (lf 1044926379994693664) (lf 10537312403) (lf 10537312403)) (lf 44535388921925) (lf 3260687) (lf 125357211287616)) (node (lf 1335331) (lf 2023575) (lf 3440987) (lf 1035922479812231212)) (node (lf 4228243495) (lf 1062977070777794724) (lf 85769423388683) (lf 125352379449428))))) (node (node (node (node (node (lf 548869) (lf 8053981268) (lf 548869) (lf 548869)) (lf 12819243183) (lf 108203214782563847118798886) (lf 1106004)) (node (node (lf 81000834017453136398098442) (lf 1044936278015803404) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 106115624272048) (lf 13577312604388730732592) (lf 7517061144)) (node (node (lf 10256632915856606773254) (lf 122058139484192) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 44535388872717) (lf 3277077) (lf 13690896460)) (node (lf 15235063971) (lf 12765570287955625000986) (lf 3318163) (lf 918834387595395126))) (node (node (node (lf 7158066364012550996100) (lf 125352379449440) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12416491669) (lf 66528037642343) (lf 981884783385329718)) (node (node (lf 1302673) (lf 1044916484389994516) (lf 1302673) (lf 1302673)) (lf 1613893) (lf 8121147495) (lf 864776897476165660)) (node (node (lf 14698127515) (lf 891813892429758502) (lf 14698127515) (lf 14698127515)) (lf 5436465227) (lf 3178789) (lf 125358956118106)) (node (lf 10846928735012479320070) (lf 6510321741) (lf 3457387) (lf 105560230494272))) (node (node (node (lf 13221666949) (lf 828743704423596040) (lf 13221666949) (lf 13221666949)) (lf 1107986675685179542) (lf 7584194605) (lf 126452897808486)) (node (node (lf 2214731785) (lf 1071957876451164182) (lf 2214731785) (lf 2214731785)) (lf 1892551) (lf 1941725) (lf 1026906484464451612)) (node (node (lf 990878240020267148) (lf 7674755370644922777670) (lf 990878240020267148) (lf 990878240020267148)) (lf 16040845519) (lf 3506497) (lf 15436021862)) (node (lf 26941055131661) (lf 14967070927) (lf 3187075) (lf 112157300260940))) (node (node (node (lf 1188963496839159814) (lf 1071931485487104008) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 4228309023) (lf 7449927727) (lf 868376)) (node (node (lf 1812127763) (lf 828753601236353050) (lf 1812127763) (lf 1812127763)) (lf 1663051) (lf 3211529) (lf 105565330604086)) (node (lf 53328528793629) (lf 14698569923) (lf 3244369) (lf 8412697176895033917484)) (node (lf 1062946280693907596) (lf 15504007331) (lf 9059893259) (lf 119853210615892)))) (node (node (node (node (lf 548883) (lf 119854821277786) (lf 548883) (lf 548883)) (lf 16040452267) (lf 131407143526567) (lf 15301640199)) (node (node (lf 112710479093893) (lf 7674755338759085572108) (lf 112710479093893) (lf 112710479093893)) (lf 4765294659) (lf 811091) (lf 100066027552796)) (node (node (lf 13745439023113) (lf 936856480001851424) (lf 13745439023113) (lf 13745439023113)) (lf 114912724082829) (lf 3277079) (lf 126457528238156)) (node (lf 1017906985415508131) (lf 121510733373595) (lf 3490145) (lf 981884782378696758))) (node (node (node (lf 4630585349) (lf 1035953266137808996) (lf 4630585349) (lf 4630585349)) (lf 1499191) (lf 13355938164705535475786) (lf 126452897726548)) (node (node (lf 1695883) (lf 101165136347158) (lf 1695883) (lf 1695883)) (lf 15369543875) (lf 2023655) (lf 918820093944234012)) (node (node (lf 1286173) (lf 1044936279760633894) (lf 1286173) (lf 1286173)) (lf 5302214727) (lf 3227943) (lf 14630715482)) (node (lf 100617059360931) (lf 6241755165) (lf 3408241) (lf 981890279399964736))) (node (node (node (lf 188423) (lf 828744803935240200) (lf 188423) (lf 188423)) (lf 12819194011) (lf 15906676941) (lf 9329115248)) (node (node (lf 5436088337) (lf 8560181045397803286550) (lf 5436088337) (lf 5436088337)) (lf 1712327) (lf 210014640652350) (lf 85769960947740)) (node (lf 4228128799) (lf 12396644407632502292496) (lf 3162439) (lf 819749698234925100)) (node (lf 90673421238059478307651620) (lf 1585320401457348688) (lf 3416479) (lf 1026932871938179148))) (node (node (node (lf 221195) (lf 999900281473581064) (lf 221195) (lf 221195)) (lf 12819292335) (lf 16040706222) (lf 94565113888792)) (node (node (lf 10403111059) (lf 936838887815544864) (lf 10403111059) (lf 10403111059)) (lf 120410416455883) (lf 3178765) (lf 126456051843126)) (node (lf 53328528777241) (lf 102762974726246480931749908) (lf 3391829) (lf 981879284820557868)) (node (lf 3288719403) (lf 107598678076773038304280612) (lf 1105944) (lf 119854821228628)))) (node (node (node (node (lf 1335429) (lf 1026940569861783642) (lf 1335429) (lf 1335429)) (lf 1450033) (lf 9076870068535266394278) (lf 868363)) (node (node (lf 7526974222789667537028) (lf 8191029990041315360788) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 13624713411) (lf 2023635) (lf 119857237147676)) (node (node (lf 1261025489527668744) (lf 936859778536783904) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 121510062301325) (lf 3195163) (lf 14630469716)) (node (lf 1315106069726666756) (lf 999920078253801626) (lf 3424613) (lf 100063075188790))) (node (node (node (lf 4630683653) (lf 125352379547748) (lf 4630683653) (lf 4630683653)) (lf 105015777091751) (lf 13355938164155175485482) (lf 9060679764)) (node (node (lf 1433759) (lf 1071939182068498454) (lf 1433759) (lf 1433759)) (lf 15369543813) (lf 1693419988264583272) (lf 8412697168098940895260)) (node (node (lf 85837127663781805736280084) (lf 1071957877793341482) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 7449731143) (lf 3391789) (lf 917600)) (node (lf 1400875) (lf 121510666272924) (lf 3252619) (lf 1026926275673751616))) (node (node (node (lf 1237127) (lf 8559964864919107715080) (lf 1237127) (lf 1237127)) (lf 1392794) (lf 62129856929895) (lf 12214255640)) (node (node (lf 14026940557) (lf 8781695096670051434518) (lf 14026940557) (lf 14026940557)) (lf 1712325) (lf 3187075) (lf 11543412780)) (node (lf 6375596059) (lf 14027432081) (lf 3293511) (lf 8412634126500250615852)) (node (lf 95119232770189) (lf 1859683) (lf 3539325) (lf 8486529206778466173004))) (node (node (node (lf 1269899) (lf 7453160222693544607756) (lf 1269899) (lf 1269899)) (lf 1441187619047702576) (lf 62129856913457) (lf 112158239719448)) (node (node (lf 46731190542357) (lf 882796790993436704) (lf 46731190542357) (lf 46731190542357)) (lf 981897982156300426) (lf 3162383) (lf 112163071557696)) (node (lf 53330676293649) (lf 2023647) (lf 3539285) (lf 1026915280557473836)) (node (lf 3154468903) (lf 1062977070778040484) (lf 9060679704) (lf 8053850196)))) (node (node (node (node (lf 1335435) (lf 119854821359706) (lf 1335435) (lf 1335435)) (lf 11216124835161333678096) (lf 9076870067985174806694) (lf 1106040)) (node (node (lf 385055) (lf 882786895388737556) (lf 385055) (lf 385055)) (lf 14161600707) (lf 958565) (lf 10469851164)) (node (node (lf 10671595675) (lf 828755801064947750) (lf 10671595675) (lf 10671595675)) (lf 8707854109071898132620) (lf 3490077) (lf 868436)) (node (lf 11611185285) (lf 6241869909) (lf 3457383) (lf 918839884616663104))) (node (node (node (lf 10000375941) (lf 8053981290) (lf 10000375941) (lf 10000375941)) (lf 135802505322647) (lf 7315742797) (lf 119855828041818)) (node (node (lf 1140957193) (lf 855785094336987158) (lf 1140957193) (lf 1140957193)) (lf 1468229558381068294) (lf 761917) (lf 1026906483659112476)) (node (node (lf 86322065875085) (lf 891820490707484740) (lf 86322065875085) (lf 86322065875085)) (lf 16040730831) (lf 3309885) (lf 15301738596)) (node (lf 783720904639398026) (lf 6510338127) (lf 3449251) (lf 105561170247744))) (node (node (node (lf 9739988966106397196292) (lf 891787497707929608) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1423172670715166748) (lf 7449960551) (lf 14630469656)) (node (node (lf 936845489248239752) (lf 936833390257373210) (lf 936845489248239752) (lf 936845489248239752)) (lf 1908945) (lf 3482023) (lf 126455380754476)) (node (lf 12819095707) (lf 6107586627) (lf 3342667) (lf 981879282807242796)) (node (lf 130304007577765) (lf 15504023779) (lf 3441023) (lf 1035940071998275660))) (node (node (node (lf 42334217805837) (lf 747674506507845644) (lf 42334217805837) (lf 42334217805837)) (lf 106115691389105) (lf 62129722499121) (lf 7114326040)) (node (node (lf 10537312389) (lf 104465953177632) (lf 10537312389) (lf 10537312389)) (lf 44535388921869) (lf 3293455) (lf 126456722931776)) (node (lf 2617548835) (lf 1108007568218308758) (lf 3473755) (lf 94565517049900)) (node (lf 7449468967) (lf 1892455) (lf 11543085063) (lf 126450951569492))))))
set_option maxRecDepth 524288 in
private def p17037 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3741124a0d8656156a505c0d5044928260148060940f00a4183806113bb27740414a0584da02ea4f6c28f057526be0b18057135d08fe11f849a9387270c16049eb860e020a4f4c97b034927962ad89ea93c7085423849c189d2018a4a4c28f0585176e0b189ba8baf152426045d5888616422e7c563069d1736227896a80cf13a4033429b8982152413c429985360a6424d45c9807625e22e3c4b30485137603684dc89ff014427f44db865e136a26bc05309ad16fe065834e8b6f0cac4f1450d83fa14322d9c14d13d116ae19489ec80c701340314065809a0192030c04d00c10fc624f83f0834f01440d3408580da02120dcc07103710476037811c857f014c15f408180da0202176c07305d90aee02982ba8587014c16142c180a60b020d5c051035506b602881ac835301440d44107809e041a082c04f02090bae03982ea810701b4041408780da021a185c34b06150dc6250837086df12841b7436d89420db21b5c4a106d516a612c894887e7127c1f943ed893e0fb21f7c49f07dd169e02b89c0892716fc24945978b7e165a2c8c5cf0b9914de2e785368a3b173c28e45058b6e14122adc5c713c9152e2e3855a8a93152c2a445398a9614e22c7c5910b1d16062c885808aeb16442ba451f8b22147a2d0c5b30b4d167e2d9859e8ac316cc2b045998b6616622cec5db0b41161e2ed859c8a8315042d5456b8a8215aa12fc58704bd16162d485848a4b16a4292454d8b921532294c5c90a5113062eb84c08ba7175426045cd8b9a13022e5c5cb098117462e984c08a7f1744260425f8a7e097a08dc14b0235265603c8994932701e44c942f380f60bca04dc0750135026603a8098836701640d942f580f60bd20dac059036906fe03c81be8217015c085409780ea025a04ac0750129254e03b8952825b01dc09649af842a26ba4ddc0571375046e03780e50262046a501c0a908e12806229831893ff0f2c4fec3610731157e2a0855e8a2b171c28a49fb80da030c0e68033010113de16a841488e7060c0d2420f841e11ca10fc24904990286050847909ee171c29d821e89fb13f405045358072015429a4985807a261226ec4dd0109141e07c85a90a0d27e623c835093ef153c27244db809a01cc26d82bc93eb0ee41bf455d8aa2154e2e4855c85ef01ec17b44fb814213dc27d85c70b6e13942a98061000e0aea4f9c0a109ee13ec2e385b709ca154c15d800700c50be603d82f893e31d1422f87488a1b0554037850c868f0d1c4f845a38b46173c2ee84cc93e3084c237450d81ce08cc28649ef8156089215ec327009a0a4c15e49ed809a0af24f5c56306a1140628080a093d30134088810492e70f344b949e789d2159a4f2c4f7014113fe27f81a880cf013403349e3879a0d4a4f0c0a7016e08922acc5410ab1137626e80a089f313e4050497381420d4c4b984f693bf151413e49bf830626fa4eec4e909e51f5e40882e90fad274624e89d0939301544e449db8ad6150427a45458b7a15124ecc191045912de25b89d7898216ec2e785cc93ab029c05889c08973127425c49d3931a0f424e8c4a5096d273e2ee857b8b9e15ea2dec5bf0b79273607a822a9397127425284b989720d741cf85bb06da15be2e7856e939303644e049b1884a258a4d7c33f0175259e10a846e80d7015403580ab08dd14be2db852e8bb3148c274c5b709d114d6069806a8a1b013c050850d020d13c62e484f0843b26c410e453189a213044b385d88a5b14b42e485348a57028404184dd89ee171c27744db8ab2028426e850089af14ac29884d709b613942ab89ae938f13ec05049af935e018a4e2c5b70aa5270e29885870aad270601d806a8a1b14342db84fa935f001c15e45098b8e142202fc05f014226bc27249bf8422016411b81b28a3316a428c49bd8b8e14aa28bc5c90a2d153e2e3854e89b3028427d84d90a1a04124ddc0e90215140e2e485029373136c29849b78bba26d62e785a289ff14c405084db09fd26ce10d89b1814214ec4d7c5c709ed16c637184270dbd137e26f85b0935b12942678957096926ae1a483188317062c24d49a9875205bc1e844e38b72138c2ec89a7894a1342270c58f09c2151c13c49a592f6009a4d1c4e30bb2267a4d0c185008206924cfc4ad09a114f62ed853c933b0f3c4cdc56f0b9e162a4ccc49d097116d61d884c8892716d424945718b7e15c2289c4e10a25265e2b685798bb615e2045c3b5011526560c6820f037d022e04581449327082c0df4991899a120c2ec85db0b59263e1e7898d8b7a16fc2c64235895a098c11a498b830a095a4c4c25304ae261e03c8185041a06fa4c2c05501b201aa4b8c29d12e1260e03d8341053a0be24c0c0a701560f2a4bfc5550a1f16a428740af815e02d4013497d8982165c2df85d092f7061c24d497980aa01aa2c1c5c70b0525de22984c892eb153c4b9c5c70ac525c603d834105e525be26082770b9a173c2a1496d83460674013496b876a13224b4c3a105d210fc1c284c10af2259e2ed85ca92cb10fc174843292c7127425b83ef12c316ec2cac5cf0b29257e1d082e9071525761ce838692b71274252841b083e108422a84b712b3133c4abc5b912ab176c2ec495381e204b24a8c49d129f12a425c494d88821d224a5c4470432121a185c445074e0c2a4a4c219088e073a25ac49d0969) (ReplayFast.packedGroup 6 0x2cfe53183ee967b12944b14b3b8b7612d259cc171026d2c9616f82cf08312c16068821c94ab10f41ed8a549383032c4e04ad5884a2b52580c4ab16012b8e0658ae295bf01b456f4a9780a22a5a512c0cb1449136e06584da94f310f4592403380662c122d1c4590b4527ae21d8a78832700b40c940c5818a27aa523c39d148d281e0628a068b6f033c2db4b3387662cca175c32705d511b60b0846c9627058458942c380620b0a576c3b515d9213e089884e87e310f41f84ac788762b1a549c42315252cde131899e94930ecc5244a1581de285218ac31503b602665988099166b005c00c81bf01720bd2599c127072d2cc605480ab037e009417a4b2f86960f3a596c21705112cae0c181b289f713ec000800d14392ca600682ba945b28b44cc41a9819206a215fc28f057d2c9e1a2820e8353287c0d441ad830206b2592c2a907e11f6e3ed8b25088a110c3ec4b258fb620cc22487e08fb710ec21f843d0fb52c8e3b1844710052c8625883df082900e60698038963f06140d24aef87ce009a539c4a514e50bae14882fd05d5264e0c4899288db0d0c577446b88d602e423643ed88920fb256ac4a707b22b5425a4b1d8892258a58dc39f06ba0daa58cc4010c252c5e2218482962b13344ab8998950b2a141ea4b13872204b2588c27d07aa163c2a34b0f908e17ba586c26115f52c2e0ac8104961308bc1264b078432096413e44ff89e20202161c1350182020a005c40103e2033400582c3001a004427f4b05839a021210fc4af043d2c0e0bf81a69603116c2024aff80b6015c24c849506fd2bf606481f10ab61364272800300c12bee27189d095f3049c1294aab873e2aaa539c4b514e616e2004c555138a143c4e3800902092bde1ed843d07dd10761ef83f68833107424a841895eb043c4504af38a520652578c4a509992bbe1c883ca95db114c049832295d70a4c1754a27874a0f4250fc011000a289a483c02f00c20aac2a684e6908f015c02a8846913713942a782ba912b11442644863851e287a423c863112a211c427c05700aa0434427489580ae218c02a885a90c7218c08881131129218e44d810f115d215608889069093015c02a885510c6043442445e58a921792460c3b3024e050a44ec233113921b602d805700aa2304436811112052ba60d0822895cf016402b824695cb0f7c20d4ae389d6155415d800700c113fe0f884fe8353135c0d449c1869e27042b34a038156280a570c31105e70a5c1794adf83ea030c4e3418b831606ca56ec15301ce041a56dc363054a126a0d6c1f70359286e1d882ef143528ce51989d095b30d1415282f495af16842bf4ad58b7616541f64ad3894e12d2568c4b309352b3e1ed83ec8b4710ec1de8acf091e12342d1842e959f0ef421d8a7915912b36247836c9597131c0a28143007e0262465c3df11952996221845907b629942174ac9873a0ef41c24ac788ae0f742174ac588a6024c0f34ac3855e0adc0134ac184c62a3a04dc04301352afe10b8484957b12741d48aae919710ac1fa487980f601dc1d9839690eb232c43c82fd10e9232e17f830311952aee54283d0929f12744a74ab98aea0daa55bc3ab155d2ad61da831e95671644558c5bb13a128e603a807908a228e2557c9b90a7d2ab61ed83ee93af0e944eb4a3d8a7e16f452049d7893a174c29f85751479253e4eb894e95570d741b64aa985d210d251cc1a103d1088651c843083bf077c1104aa78aea170c4a84aa5877a0e1a4fec07b00ee27f2521ca430a7d12de24e84b69547082c0c481b49543010c04c4a9f8882117c2c885dd15292a7624d818d04ad2a6e0c181b4953301cc198855a952f07f40ad89c6832705fc0c94a958956133a549c44314e12a464b084b4951f096413c4a4986c229221f8c3db07e125be12c821912dd2a362428a8b89be170250eca1d057528961948a2505812a2601482ff01052a1e1c182ea950b163c2e94a8380f2083405d44d9809e1362024c049004d2a061f28a7f8962126a53ec43114f709840db825094f316042f1857f0b4211642178a77891613320f0c1e101aa0262230c26904a10f0e1e18461099929d61da8093029129ce4aa84cc94e30f641f74a6f87a229b62c785e294d711642674a69841a09ca533c0d706b129961f68a638b2e1692530c3bd073a0f42517c43d145d297e093825694bb15bc2ca83ed091e0daa219c43b0865296e0d0822c94b312cc1bf4a578966091252ac5d10b4210d2529c3b9134d29461dc8394886711642194a4f84c2094a526c3b31491292e28f85d29493049c1ca4a47877a0e22522c5750b862662521c57106d929062528998947f162c2c6856f147b16f41b6848d133128ee1f183e1004d04e61d48138947316742e54a3786920f3a51ac36d01ea05221c5c39f071528ce2a28278946306140df4a2f80e601c42ab4a2d8b7a169209cc06f00da096c0b88138945715f44dcc5bd1331155e1ed843487170d741c5400b80a2155c4e289b9138e002c0d4408b876a022c05d8075028928a60218096944f0b0c512c9f700c5288e01780c900c528860618303006a137250fc02f058628764fb8060807300e404b4a1b878e0d841c94a1988a60c8250bc0ab015211ba50ac15d02150a860628035060e021214fc2a1053e126a509c4930afa0e12508c2850991270e4e181aa941f)) (q (ReplayFast.packedGroup 6 0x1d9a3abc35516dd1d561b78b67159d19de07a837087170ba41548b1b071615cc08c85a11716095a2e6c7570fb1026624f8b78803f007c0938989045202642e682530502135204cc01f024e2624114825704a60ecc26784d509922f5c1d983970132051231fc441171d177e4ac8998899f0ecc093826d0502132456580ab166227fc59941e189420e94559414986c625b2057c4a1170d007e0a4844f16ca007c05787350ee6078215cc2e71355078625289b90b4a177c3b687328293007c392801f0e6a007c38c80af094a007c3aa8149137215f42d285df099e1c2a0a4c7d3097226e407a857d045a2f543f3401f803e113c5b280af02921cac1de8b9f10062d143ff4149889e2d940a487170ed6113c1d2863f16e216ec2dc89b512aa1db43944149889e2d9415983b5077a2e7c3b287210b460b9c18c834912ca1c7200fc0af003e1cac5cf871e803f1f040578759057218fc38b8149094a2a2c5f1801f0c121ca45918a4503c118fe5f1801f0fda18fc2528b23133216ec2dc856f136a25543b681e110310ae60578b9f17d502be3a580af0e5d0786257849b06b60d941b1836d12da03d4116414986961c22057c73902920ae43918bb9089e2d9415983b5077a07842d1845905ce29f418c8349090610845e180af07e907861de839d107a2e542f18abb0b1e28da0a4c7830cee05241de839d0b461164174895f0bba2f4426684d30f0e128c130846104962e220a4c3bd178a0e743f282e916a62e144af857d107a17742b883bd15562c6c07a82a7045608b4465824b098e1e6c0a4899f04c2078233bc67709aa17324b4c25917c919de33b87838f960ba42d188068cef0ef43c184a1178a0ef41ce85a305d219da3c1c35d09421efc3c189690fc92fae383875b0e412fa61b1849a97cf11645e04bdf973a1dc25cfc3bd074a12944dc857d0bbe2e7c3b84abb972a2e142ee82e70ade2f7c18c495f86ba15bc2bd836b06da1dc415380f50232257a33bc75d0f42096455d81750ced2e4624e8b9097cb05d455d4a2782ea289a4b4c25912d12f8e07f81a304592f864ce8b1a97bf0a9c58d4a6984ae29a41294bdd856e0fe253ec5af0b5a26d44aa84cd09a6122c53e4bd7977a051456580ab04ae02644ff4bd188b212b42664b7b86860bd2569c3b914912a2e5df8a8b15a51f361ef87cc96eb04640a14213842606ca552c18517951f361638b7a8f831f343e0498f931e26624afcbdd13120fec263814292bb0d744ae47e786ba257a3e1c45909051f063e183a7073a1f023e1c7c307421f9a53fc3df14fd1dc61ae8aa48eab1dc421f84410ea91dc63e8844d0ee12c8e1f183e117a11d96591843b08821d9215cc3b5089e006404782b916e902be091811f024e01dc1f183e1015e2f5c5e84bdd87c62eaa407c3a5073e203a5edc3a506e10e2e1cf838a8fdf0e743f7401f80ee007c5d54bd987ba115c2184aaf893a2aba5ebc3cb15fd2f5608c898897a701dc03c825497a3009c5e7c12317552f361f1818e96eb2dd41904bcb840606fa4cac251132a126a5e4c29705e92f1e22c8af08eb70ba42d147598eb210fc220843b0eb51db61ee845f14fa2a523b5c76b103a11043b6476b8876111c3b54bb99772110421d8782978b2f1421f84410eb92f163c0844d0fc52e362468261086225744c8c1b717190786261804103c20a224b2c4a508b6109c4c844cf88b20ba44b284cf085e06dc130848f04aa04644af4bc393120ff23b9c43b08821dca5e0ca8d13a12efe22d842709052ef60b282529777113c5b244cf88b210bc24584ce977320fc2238780976f0e941ce87ea8eb31d643f0844d0efd2ed61d483a70d551d6622284470eb11dd65da844708861dd25dac83308961dfa5d9c10b06fd1aee1d4839d0d752ce61d48b389763112c56a4baf877a05d44e94bad932609425c3c259170d2eae12b8253041a06fa5d4c39d0d2d274e4e98998947b127451e4ba7837a07a25d2c4af09352e8e137825097430ef42be85df148e2e7e4d38b9d8232293a5cdc9b715292a4621e8a91159d2e165c289b717292e66225859095732ae42cd4b97873e0e944054b9588be12ac2664b93855229725c8c4a504b22aba5c7c2590ba51f361cf83ab074a1f3256dc4b315b52e3608c8254971706dc2ab4b7d96fa166a5c4c9930485161e2c385b893630f6425389b0970f05d45424a2d945a155a3abc43d0ead2e161ee845f085d2e0e13482528fb31f6422584490eb11f663ba844d0fb11d5e220843f0ead2e061ad836c853705c414d4b7f84c609e25bec57506e101f603e81ea96f712bc20a4b7987b610f45bbc97d07dd107e257841e96eb0be419d832296e705c43294b7195a62d943944b6f86ae02ea5b6c363004d277e4ef89988aaf10f42ab4b6b895a098c2674b69823e051251ac3b50b7615bc51a4b678aea166a563c4a7145a2b1a515c4a514562d4a5a2c42716b22d142ef4ad3884e2b4a5b2c2b311952d8e22d842713592d861228b5f82ba03bc0964b5d936a2d6e2d7848296b312ac22d84cc89bb014c26e4b579006116c3ff4b5588b2117c4004b5386ba2b224cbc36509350e2e1ae838b132e0daa5a8c365021229625a7c0f709712d365228370931b26344e844e389c626625a5c45913592d2615a8322968f16842f084ce968b16f44e84b4382e22a125a0c3db1679) (ReplayFast.packedGroup 6 0xdba20dc4b1083519061f1819b07ed18fe2598be88a8b151413d4633895e265a318c07700f2095a2efc5df0fee0e9c3e545df874a0eac3ea45cb80f6172a0a3c12301fa051a092c0fd024a051a1c3c125070d175e1b08ad0818b00d406245cb852e009a2bec0e30209052656884e3029115e610881b48aeb127455942f185e20c62090c121072915061fb83e107c608b429cc0fd004d14c61be8373093514ae25285de89f7129458a405180a22bf2271c4b3132d133e0d081ea8927024c55a446980a613ea21ac0ed0935105e1da8a18811302240a2438786d20e521afc49d156d0bb61358a0483a306dc0e84231824e0e620e8c2e70869073e1ed842e83972d2c5f382611659022e2ca8b5a803f154c2b2401d803a29dc00e801f0396022c1d287f88117007c00e81cb106a1fe40e7801f003a072c41a808b0ff1073e5cf88128397073c52281cf03a2072c00e801f05da08c45cf83bd12a216e44aa8bc70ff508c60e7801f03a2007439341cf839e007400f82310ee5073e0e5801d003e08c40e7835f088228f21afc761173e1d9a118c12706c208c20e7c1cf0eca09645cf876085db1e245cf878c839f1e945cf87aa839312bc24d81c587ca2bba00ec01d0e6a073c00e81c90e321b6c1cf81c50e6d07260e781c9003a1c920e4c4a5024e0ecc129825704c206dc0e4423b88522cf2118c98904a61f64556823b0451071622c81c4842b129427141e183e603444d941c9933216ec2dc89b512aa155c4d382e707720e5a00ec1cb003a0e945cf808b0e560e940458b9f094a10f410a81e112c212d42dd89b50db210f40e4881908b21cb210ac4290e59022e252812704a62624130822d01ea26642dd85b90ade25541b689db134d00760e58763003a022c52282150fd618c43198bb70f160ef44a885bb0b72170c2de857b12aa163c5d089a715e20f441e7826104ca099c19680cf04a613e428081190aa615041c3835f05da0d2c17e8ad508d1085600e87630396085425284b50b7225542dd89b50af61c5c4b28720842b10a4390420d85d22e82045c01d0396022c3b184a50df22e443af8baf0cd9022e1ce8716803b072c252812704a6095c5d58261041a0074118821504da022c4cc82ef0b722ccc4aa8a5284631c7c09389890452095c0db825304c21d8c252823107722ef457d89d914d2108421284550476105c38e42318766049c1cb82e71459072e00f81cf0ffa209c0e587b90926205c1de83a5106a29143ca82310ada2aac07a822d131204643b885810bc62f4441b4493839e007c41381cb03a21ee20e5c7fd094220d43bc8441074a09642c885cb0bba16743b688310926205c0e58459106d124e0938361095e1f621f8c261133d0856093825304ae26242678228839f1ce40e78a45042a1d2a118c3bd074a25542bc8bdf133d085639183a5146e085424f83db07e20ef429581911312046408f8771021615f42bf85810b2e16842f18a79145e1db429885390f360e943b8857d0ae22aac1de857b0b160f44086817302d20f3c2c085e306ba12b433e849307860984132823113ca0944029864913260b1c45d453997a21bd2295c3a5045a03d429581190ee215f42b88aaa8a6319cc5e8868a8a5708b407a83bd042a094c12b8261036e276422c83bd155615b44aa899f0f350fc60e781d10e5d0e2e1b183e517490746093825304ae26245d5826d04d608a400e84cf1436022a0e7c723074a08540e781d10f021d4c338817507e21dbc1de838b07a21d742c583b512bd07461d28215093e0fc40e887bd103e25a434441d1874a127c382863f0aea1604397877102320742231c36315010fc60938253131208a411d87e8842b112c21e8780839f1c8c55681cf0ede1d4c3a783bd04c62cdc33e85dd023215bc0e8c989132208b20e7c723155a073c3c287990f1e09644be879a839f1d2c55683a5093e04bc10a825304a204640db84ad0f62096413185910982174452a85310bae19f42ee85390b3201cc1e083bf032219045b581d1039e0fc453c84630a551ec61ed87b1077a26dc3df452b818600d42954215955a0e9424f82610bae06444c48119023e09cc10a82110cfa1ec412c8a9f16f2206c21082c7083119f61d283bd0ee2273c4cf45d7874a08b407a84ad134609642eb853102ea0ef433e49a38f622aac1de89a30ad92ab60938a69177a2922522c269049612cc52249b788b22f444db8430953b116440349db87720d6c526454b93b60d3a0e2c429038913be2a584ee882f1f6412b84991326105a0e2c44b093e07142c885cb16f216bc2ce8485038620620e2c1c50b5e16544da8aad039220623b1c44b087a1d8a4b0c4b512c22ab22ebc2590bae2a3a542c24d045129f6131827694ef007c3984a6f89fa16141e24a45975a090a51bc021179d134653784d093ff108455f49d9903226dc26949b981ea27624d5c34b150925a61de896883970ef425085910396177453b499181ea2aaa4bec39d093e16442e585dd0af216744b2c3bd07b611642698b8d0999257e2b7857b15561dc407a8b748eef064411441cb877a0e742c885cb0bba15e42ce84d30ee210c41308990838b0f6c24281c503962cfc40c47758eea10ec220843d0eed25665a3881987b610c23f4c3610fb32a745d547d392fa2b3a3c1c3a5073a1fb23b9c3a5073a1fa23b2c7ab04b2))) (q (q (ReplayFast.packedGroup 6 0xbf4217443592a2255c5b5403b80aa00ec21a4b5b855a0bc24ecc07103de271a032c9ed005e01922aec9d90aba1e22525c7530752292a5a9c3ab05522df4588413784b604da589c44b15d7112436a4599893e166229fc4430a7d286650c85ba890f0d2c2434a51900610fc3e440f3821203ca50cc56f15550a6e1d4829a941303cc0e24225844a078a3e3c7c708761f223cbc70d08861c4a3c9c793087a1e5a0fcc1fd03f2247a447ca190f661b040b6867e86130464528430186020c14184888e8183052c060483f889220fa4e7c39f139d145e0a58516834f07f40d348bb887622ea3c6c32d0f1927661978aea934f0ca44f645b588a616d24d0c1d71341082603d8208934b02fc50448938052224a3dcc33b0f71256621e89588ee310f44ec44c1893a1302178c3b105e1125e1cf8770871b01144d240c18182269a082c153020902060e380808283058407581410719091e24b8246943328640b781750d4d28665b9867492bf0e9c154895e931b26344d44385879e0e141a482e714312a362538998940b05c450245d3874e174a4b7c96f0039242e1d4853e8a0f141c27e48c7888a2c4a1a3c3df15ca0d1c20a418f8362063a45fca8d096920fe1d58b928a7f096c29f483d88762f9a41dc83b107a117c41f483b88b2116c41d4873917e21aa2e3c90b118e0444439410b8b8e042a090c3c902412d1e226897c8117110c22c808b0c810e261d0838896870f7c5d24b3f91ea22e4088886886a30ca41a840038652000a28bc1130a2d229615988a4967b21d44644b39802e00840804b3381fe03f40e24b3186460ec417c831a965f11643a74a8786622a1a44dca550652226a3aac2a90ea92cb60768b6c841f083c4f18250825b03ac0964b2b807e025a591c36906ce25b258ac021002a0692589c34b090519de33b822a96230aa41f64afd87be10ac5ee44c5898a0c8a424c8490fc52bc60cf80ff0459295e1148a57033e04240134aef82da28ca521c48d075a290a571c9d1022a144c2e14ad5858e2b924f5c19f04590e2617489eb07112b3e07e8a5a959710ec5ec4abf88a20fea55dc1c100392ade15382e7082d2ad60cc8ba6901f114c00e47ef901e1fbc3fb449388a6124a559c32b02b6156a3c5c0eb0f1528360678a0c94cf00bc52a438d871a04b24f9c04d13e50afe2ac82be8533299c4b84209868a082414c494986522522031c0bd00c52a660a88a98882703c420941a78466069a209c4110826126a556c10712fe1e224b9c15112e529de22d85b694cf0e041e2400980120aea418c481106125ce19589728533015406c80ba829f053c0f9855a80930a640244a65805a2956065806294a703442408352946f0cdc1604a2d845208ac50ec045020104861d9812094330ed418c483185fa20c2502c25b07522c424fcc12904a526de12d89b689b31364004800f801e0aea0afc25702be09424edc9f913b527f61d283a90d2927e64fc817502de1a424fcc6fb02da1a624edc6610cb205c432849d3879627f405d49ab874e26aa2e9c34b07a9147e24e816d026f174c28f8136939f0d7407b836c92df114c4b548ff888e25ba45fc8ff022222fa4dbc3a91685269e099817a908b156442249a386460c7c15382e714c9265e4cb899f837a09424cbc0270256094a35dc6bb0d820e8c405499188762aba4bec25d075216424b4c0e3161525960dd825092c3049c5c147d393ee1e22032c9f700c916ce06585b28b3310f43e940a181a2028220fc2c7083d084610b8598831708440c54435886a009a4afca5d167522ce0de8256883b11440d0841c87ef11441fb44e389c6009a0abc1530296055c45940c981920334068886091870ef457848bb88b210c2452c44f07f9225e07580ed0729224e05f8062908b053c06785008f0312841d685908e8b19b43a0874d08461d1a336c66d0e7e109c39d466d884a10a43a2408180520202082c0e702090bce1a1839105e5082e1c0812c83671e043368844814307d405041898312082c0d9486f965600f442ac0a912f12136239884984960114115483786720cb41e74835875a2aba418c32706a1209e1d6881b81ee0dc240cc49f096e122c5bb439989320e541cc82a516f5205e12d8b7e83c30cac0ad81e08fd3092c11547e3849608a23afc0d1065626ca2ccc3db0b3216843af83ee8f7b2d7421747b9861e299a3d8c58b0bba0f3c23a84cc835307c40d447a5888a1c423cac43b087e1c4a3c7c1bb00391e3606889f88f1704fc09645178056039409880c7023a145c0304789865e0a4c15d40ef81de2c4a3c2c159020d1e06089811111251de602b88490ef2229408888968ef3043c08988b28edf230c42a886e8bb30e9c5974179818e05e42ec80608ecf0e944e94765821e0434432476380b2015c24a82468ec30324063827a8ebf1d3c0c881b703c91d762588ae68ea7096c59c457d821a15f2092c3b30249105e0498416839f10f40e74231876608c23a7c43d1031190621e8ace8067030c019438787660e1a18ec4510c810026027800886370c74263831a8afb05342be45b3805e0182001c11115c6143c2d9800f00062872345c49f17311a261d0853e87a305c41d483d08cfb19f441f84450fc519f621d843f0fc919ce1de899e864301d403d83208ce30cc41c18aea8cdb044c086884c8a2f145c273464986ba) (ReplayFast.packedGroup 6 0x10844e885c30b1e144c3068175020e032c09780c910c2045c0718037134e15442aa850f01f6289c584878481f7140c07d40c9805e0a3c301861f00aa016c15382e5084227442e285490b86163c30681750272041c025889b07a60f540ac8335097e0e944f6827904fa17ac2ac81fd0192140209cc1070c06016c02c80550c1a05d447c8859021e226409c88fb02b623dc017828f1135056e02c805510b2016c47c861f00a20b6c47e822711d200b45328a251136139c212801115e504e602c805510b2016c47c861f01c20b7c16b88fd11ee00bc147813909ce153405a80a506b20bec155842503b2191a09cc0a500b20b5c47b805510b2032c05a80b31126288c43f88f306b21ee420b8222823b0e0408e41078c0604e402c8057115a03843098603020e04e60ba860c820f016c02b88b10806038405a80b300ae11c445b40cb8c3e18342fc83a90c0605c412d80e1009612740658107094e277c4cc85bb0b86171428e858f0a9204e41e883d504f20cac06881f302b62abc23f821d168e2792083c5f501ee18ba065c60d0bf20ea4301817104b6006c009810100b6016402b80551122210c44c88a10c0e28fc1e883d5066a032c08381a909ae287c4ef84a90355041e0b8825b094e10044cc8a330b76143428e875281c3187c028810700b2016c070841908aa14aa070c0510842186c0708261135a116430a41d98852108c32541898126114c0f54177954e2f6a0b5c44912bd01460c485f3031217dc30680510163015c02c8763048e2b42028c0b10c06062402d805900ae01542f385f1115e240c47a885b0952254411987670b8a0cd40ac854900a209ea058c603031205dc0b585f112a216ec2dc856f12aa14f44e681890be20e9430180b30162016c02a836d092209cc59b8b6b077e098c11a886b03fe11a449e41c382a205ea0c4c603016602c402c805700aa2cfc43681d9043e070c0c486248387016402b82410eba09840e1862e843f087c0ec801b0026211c08080f50c06085402c805704c209044e5826315f2189a10fc05700aa02d405980b1043e09cc439846f0996171a10fc3b903b2006c0098847020203d4436805700b2015459f80b50482091c573875d0946278c52684b90b8e100c31e41d9908e03d402b805510da016459f8603016602c431b860d074a05d4457885b03b20ee419a815915fe087c568862904e608cc439421f8bda016402b835b048e0db431485770466152413d876103e227ca0ecc05700aa1dbc51383770b122b9c4aa8b370c51070e201852a831309cc131887282af10ec22b8482820f0984070c05900ae087a035c42f0905003653181ce801313640068008807b0f344ab403b807a060c16e818910de25e40548a9b05c6089c16a8985096201ac0818245038611cc1ff80ab014608bc29a82e100aa00ec0f3815703b2093c4b3841507ca0714070810716620bd2083c8e5020e2ab428882bf128907664b3894282af06244c2803d03060b74437897901522a6c171822705aa12c403581c308e614d401d81c107fe02ac051822f13aa0b8402a8455082a0f940e2832d16620bd40708157146e15544e2850f0ace2b74083823d029a238c46c88db106223720abc93f03b2055c27a851105422b7443e41d9809e24ec4458947122607d4199814d1441055e2b581d907020f2c0ab81070a1613c4150888d110a20c444441d98ad6157c175888912720c1c3c6403b807a060c0c4886f12f202a454d82e3044e070c23981d90076095a11ecadd16ce041a0e1c0a305c6285c0e14189830608f4115818305c626fc035803d00aa2f4c128825303120b144bc80a701560c6c0c48b2108e612c420a83e5132e0f2c17c431b881e08ea17cc1890962040c20a849914b10a8e24f84a10ff908ee31f84e283ef126c078c36906ce009a035c06b10de07dc01e897901522a6c051818300aa08ac07482f880d70b7429a803d12f2036c02a898510de028c05480ab153601ac4df841103060a8c204831b03221c5411d80f105f3118c013423b8962126c53f83d70e1a1e5c11d871285470a8c17c82f5177611cc22981e685470a8c54042c5858a104c0134411807a25e450b8055007a25e405180a9153621bc035822708220b8c25884f688231264504440990ea2cf4204887680d701ac171803b807a25e40548a9b0146015401d832d838a03ac115403b807a25e443780a9153612c405580a3030608ac01d82c508de1052035c03d12f202a4035841109fe21bc01e897901522a6c25882dd16ca11cc0e0822b065a0f94171841488130c1c468432d90de00f44bc80a9153612c406d80bd0156028c29a8985030600ec20488cd11a622f443d88b51156235c4678855006a052c19681f509b913fe437803d12f202a454d84b1014601542108411082a08ac0e280fd09fd215617d887505ea23241838876882321bc01e897901522a6c25880a303061044162803b045513fe437803d12f202a454d84b1048a13fc4ed88ae89ff09a44374157820605340ab815911c10be64c9899705f108f601e823c86a713fc2a8429f865a11e41a9423d90aa06d20fbc23d10dd070e2588b2107be0a7c01d41b9896a16ec4da88bf038610c20c0c18103ee06e25b3c14d11bd23960a9814d11c92d962158b2096bb0d1417a483181a220c24abc327019e2a642e7442f860a)) (q (ReplayFast.packedGroup 6 0x5c433482c70c620e940b586a102de092c3f187e9145a2ce42528023162a2d440bb83b9050505ae0b882c702d505c625981c508520a8439b87030d420b1c334872102e20ea407b8a3f07a20ee4252811581ee2d3c4cc872d0b860d84289811506fd0a860e284290e6e1c0c39084a5038a10a433481750ece0ee41de8a490e590a5621e874883b309a45b08b82822b040c08a41c58e621d140ec81c5058e1fec14a87b702d705ac3f44295852a1a0a0b5c631084203fc0a4816b0362106a14ac175094a1d9c1dc83bd149220520ecc1c50c6219b40ec86fd0fd203d40a484a50e360e942eb8727077a2aac2b787b083b3198c0ba824503b20384393428b874e0e943e24245873a12941de84fb08ea263a0ecc52b148211dc2a241c58e621cfc34d81d9049607120ecc66d0c6208a41158245038b1bf40ec81c4848b011425882691706118412280eb030a2d7c0ad80048507098426841c5838a1bf213ec25b0f0105ae0b58ba4848f0d8c0a9423d8b7225542dd89b5165e08ee53d8a6a846b03ac080423382de174a111c459118d087e0938af9001608760b28a688423097434541ff81260ed40a241fd89aa25aa02ac45900a907de5af824883bf0ea425b41d988fa11ec50241c98eee2d020e2c3a902e2127412d84c1136e1524240827c8367079450581e883532ce41164179805205e2002c00503ed03c600280f0834f001411d4193800a0e320bfc005164505de0028a5682d70014596415b800a07120a9c005039105260028b3280930014024413b800a265a09cc005147504de00289d2823b00142a0410f800a172a083c005029103ee00282ec81cf00143ab40cb800a2b0a05dc005150502d6002896c8163001405d4027800a009a052c25b02da09f2050c32b069d016e1d582a902d6122c2468ab907d9016641f8b3a80af114c04981e880ab137c22182110909014641f8ab0809701fc09d404182da04da00dc03f008208b2005caf10015004e27083d48017001452f8a4d037a03c2003c00501fe14e2002c61f01621804254800b01ea001c002801b0026040430384b90c120ecc025805105062be2028c0a50451012e30f80b10c0212a400580f50c1a254430384b90c12006c0098101076616ec2b783a506da0d6c065400b8c3e17bc003800500b2015c3068607161e09fc058860100160ddc3bc83bd0c1229242fc816f01ee224444e8898801702c430089510b7615bc25485e900b6015c005804b07720dfc1b080e680970e9402d805900ae0154025898f0ece044c086884b10a62144028832903fa2112005c9510b86163c2dd856f09520e9402d805709720db4304835b06fe0ee44d488c10bf1001e306861f01420d24002805b00b2015c02a82df016a092c30085ef095225442dd85c30ade163c30383a507aa263c0a8816f077217e4524860915560eec07a8007021a044c0d9884b0016214a05ac0a10c1a187c2f783490c0e0e940588601095225442dd85c3131e15bc2c783b907aa213c1b684b906b6043a059c3b91619028630f80b3000a02d42f7824b0c0225442e1858f0b7225542dd856f095217a4153860d04ea015c02a804b0c0e0e9458d836b06e218241ad80f501ee17e452683b90ece0f3c2668169014102d605982a70c1a187c05886070c020e944a885bb0ade19da059c6070c3e015402d82e5084202c408384b50b86163c30680fb06b6123c1ae80b30bde18244d485f9161a2be2059c05500b60b9421080b1020e12d42e0859f0b7615bc05a80b300ae0ee41bf84af0bd21804309861b08e2116c5b1811d080e08cc46a411d86560e9422d8b6316020d342038a97138a0142087c01b002608ac0808a4d0c11041e254860081f718341d2842101f60d844e881070b760ee42b7836d0bde03dc52685f88163001412580b0820f0e944e885bb0ade0db407a88c10bf226342f740fb8c1a039e5cf8608814320dc05081b2814b001405980a50992077c14540e184c22be2065c005024e08c412b8af9028a0c54064c281099101464d380af052a0daa016c0f716a5001e02b8055021a044c42b40058bde04e408386030c3e03843068175000a0d2416f800701ea00b41ea858d147e16f4546862e805b0e94303400780aa00b402883d5074a18bc200800680a316342de8b1913a100b602d805515ea217a003c765114d001606486030c1a05d409c80e100b60154002885f10ba0b6c58c8864800b0324301860d02ea041c065812f016a016c08780050a4e14a42a7851509ce224c00388a31226243c4408789027e245c46f8ae102a6039c08e400780a2016c52a8007005a02bc450822711d902be19482ba800b041c08780c90c0618340ba813900a203ec0578011000a05fc44d88a3044e23ba057c1390c1a180c0ba80c9020e043c07d8051015e05dc11388a3113e0ca416d815b0802229a0bbc8ef0652056c475840105b623c20adc61f01c2270c0bb862e815f04e4306860302ea0324083810f01f6187c070802d032606542258bb1144a18bc1d280ae81f7187c07080510c06016c48688a105b6089c48a88ed02fe00b40c9819504b2112c21289d70c5d0326301860d02ea04e4083861f00a2016c02a82a705ca10844e885c50a92032442f8913021e299c45084e509ce26f4294822711da05fc0c981a7151d0326301861f00a2015402d82a705ca) (ReplayFast.packedGroup 6 0x12d42dc89550952024459b84b707720e7c005872a8557043c0e48091095212d4162873d049a043c38f8453076a12fc25e85bb0b2a024452e82a7064208a4115819101ea0aac1f742c5821e1cf4048810f095212d42dd871f107e1c42155c5c30b1e16ec2b7810f091e0db41f241c98e02043e0e4810f01220aac08786e685571bcc3688219107907261268ae90122043c12682ab03921bb2087c3f5021e0934162828b021d0fd6087828b00390fc602c865a821f0244126810f13b6242421682e305be0b6c16983ff10b62414480890314ce27dc4a4410f812212a425a85bb0b2a043c1f88662821f0fd4048801d095212d42e1858f07ee1cfc398871b02ea0e942e983d50e1a0d241da8093150a2bc40a38aed0926066408743f7896a16ec2ca83f087eb024425484b50b76165437e83f195ee064454242c5858a08a41158bab034608d2106caed021e124a0f0c43b08b220f45a58bc703c2120a090c091095212d42e285490b82137c09080910d0e083436543ed807e08d21f2c6790fe6087c0ba8a610fd5047651c845102390f4e0c882a703a104765f1811c8787157420243bb888225f2005c87900150a7e068829e810302fc0404003818e000a19fc42b067d0a8e24e82a2870b0e741c2405f809a017a1afc25b0a3d0d6e2248754863b1224521431988761ef20a7c0cd029d0bb60a88a0c82772f4c09d42ab8f26110c21d879083a3015c0e88416852b0a543a8825d0d4d0a5612c825b0d490876080802301d6225c10e813a848b05b440b421393a201542e0420d84c62bba090c09104c604844a586a515de19ba102c45912b107165cb81c483cb1dcc3f841c5976e1fca090ca7d08f210d208acbb5038a0ebc3e8409181220454102820d08a210840d083fd054e296c07a821307a604840f242138076109c377871d024312a4090420d822a0aac102c20d012216c412e801d0409083600e803b022a1084162821282d31a5412e86d6824312fc5a641178d6a096c3d44115822a0f4c17681158e8a045c334873712a216ec4da81250b86163c2dc89550e9200ec25482c7095e186408a86a102d204843964115895e0b1c0b789a907720454390412182422be41dc83f0822f10a4331873112a216e44aa873d012212fc08b869b048a2f445698726822f25442e1858f0a2616e44aa85bb0ade10a4308860f095205bc4d483d5069a1c6c535826501ee2acc1b8811709ca299a0b4c4a91332170c2c785b912aa16f41e18a610ce605c40b4817304ca08344f2411b9556298408d849683632e0424d409180760a5404884270dde00ec14a83191776108420e8091084e06c424e86eb0cae1ba44d5816f003a1a3a18cc29501220bb6214803b0dd90a5614a809108520bb438d8429074a1cc2176c2950952024421489910e790b160ce81a8852b0b145dd81070122109c0d8894e84270cfc10987cc836310ec3a18bbb07c904963268a2f0c890246048863103621c843a283d309521cdc1d2895105da2abc3ba8295012628d41ad835d102a12bc092849b02a605244f542ed87a612a43ed835f0e2506c625282ed177606c4557871307561c82176c3d3058b12a40d882c5155d024604881b1094a0bb41028bbb063a2aba176c4a5012206c4176883503c90bb604881b117760c7451e41b188420c6417681b10342229218ccbbb083a1d62048c4a50d421c841d68aaf052a1cfa046c3b108a60c8c18c8091011a0bbc07d813a863b0c741dd43e588761e921e9c03b0de50f2e4b280b087771f241d786b484e709440af827286d3094c128811f0f1e02c2145c24d15d10a0e1b4828284e30a2c13887ce85070a0c358438d862a1a4412c868c870f1a3c12e86d0824304841b0838717650dde003822c86d7001c1154369875a0eac3544367808a009a1b1c22906c608aa1a3c0b7037e0d1a1b1cb1514390d1e1368250838b2ed43604183838a0eb40c1433f895e2b5218dc31b13fa1c62196c6a104ba1b8a18ec3ad07561ab218dc3ad074a1a6218ac25d04b61b4a17cc45103420ff20dacaa3036906c60d88427057d0b963e3844514a106c617281b085db08dc21387950e9108de11b8839087e1f7a172c43b088e1dea11bc43b088a1f72102c6a1084e1a720f2c71d084e1c820e2c707075e1a520c1c3ab0d2505ae22884ce807707140c1803b02d6079431884b30492042405a41c5807607140f2c26103c907160b58205056e060c0e2822d04a6007411a41c58842114418e83f714b6071424a80e9049108160b5803b03061084452863107f20ff41168499092a0f841f184c708a2001c3ec81e501d6098409c825104922cd45af83790725079629589f108b2109c3a1418380762a8c11b81830af209420dac1b5040a079211bc229046e00ec5518250858b0b142138733074a1c72162c737074a1c8215fc94d0dc506c641c84410ef900ee0b582bf07be12c43188421058e2b940d8803b01960d1c5a8403b80760fe215fc42102d60afc5dd8359142e0b3c59042bf867a0cfc59042ab884210720e2c6310842032c09c83f4820f041c1d283a70e0d041e0e28718816b02d41f0810685431f5c4164283875e1f12138c3ab0fe104861b0812084df092c3f1884d048507161d283ab0e1500ee01d82e482ef09bc13880b082e312941ce83bd131d05ae3a281c508521c840e284290e6e)))) (q (q (q (ReplayFast.packedGroup 6 0x8ac1dc8897020106c6318835506ae03ec4fc83ca83072d6c046413d93a206c409e84a5047a1b8a09ec18307d21dd44e885bb0b2a09743c081b107b62bdc09e8720836327442dd83e90eea127c207413d894a04f20c1c9d10d3e129411e86a0827b11640dc40a5848a0ea45d4407d80fa0e741d186c280fb20341d486bc80a30144101802d0322029425e89b100fa067c0cc8051094a258c1eb83db0c5a091c3ee40a5805a064408a80a5103104561f487da80fb0144101805100f9029601681911682045203ec69303061b54589831c80a302440168191089227442dd859507e60aa42528b1d07b60f5c03e819f033226c4028407d805a0644224849d094a274458e85bb07b6103a028c7ff0c6a091a016c04b005a1c34016804b050601f404880510aea096c34d407d81220144016804b097a10e425d843f0b9a1b144e8822d0b76171434080f50a3a15240b680a500fa04f2028c05900961bf4016c02d036a01640fb803b00a2096c4e884a504210146252821713a100b60da802d04b607dc11680f50076016402881b1094a274411e811680a30144359402d836a07dc01d805913a216ec2e0802d107e137c3d18223022d06c615481b1091a2a42016c7a70d4e00b433a42339432274210fc2a906dd085e3ce823d0f3d084610b86aa836b07dc0da8210842f08f435642118076060c2ba420388521c4a0fbc059021d063e1f3818e837311040dc41e984b6292a0f1c631043d072e067897283630eac1ad40b3845a08a4128827f0361016604880b313a2129402c823d00b71cd4388805b0e3d06c60f183ed04ad01662528058835f03f411640598e420164389406b88b201aa059c0910fc6012c38681af016604bc025827113a216e44aa85c109be16ec4da856f038209d4318822d001603d41fa87db0aea097c28d81cb04461db43f881b10541072e2e1858f0b7615ec2b788230ff2046c40940b3809609c44e885c109be08a411687db07ee02cc35f86c704461b12059c9d10b86163c2dc89550b7626d4059876d03d2094c11a803f03ee085c1428be7039507a613082811696072e0f481ca83ef03d44e885c109be16ec4da856f03d6078c26181b7039607a411188bb159a1fc20f4c8250d0620bc4c684af058e0d844fa40b3904620cc11986808017002c0598af88397072c25287fb102a2d3c34141b580961f6a0d7c09103d2012c0d7801d036907a6083804b0dba0f4412e801d0d3506c625781b1045906d64e885bb094a060c1e8821102d2016434941af8daa014436b414185520fca096c12d0369040e2308b8315462d7c120404b809628e4081811d823a001c16d8abe825b2a8c0d781b28207012c228812d15d22afc116810303d202443f183f707fa125424c814083d3284406481eb07da094a0a0c2d3077205045278afa8207012c0968abf07c611441ef81b507fa125424c8ae901220a2c08184d50b6a08e40fb82528207012c0968ae9012227442e0859f0b7626d42b7851d094a2afc1ef818307c608b414580f508a20ff40da849507ae126426a8895076e0e0415b8119046a0e3c01f816b03d2085c1018a0f036e093c1248103058a0dc4172883d0602117c34282370f760d7c3644301886210dc11b830107850b964478ae30cfe19d43a98652858b0fe417285751782045a15bc2530473098411c8afb07720b4a096c04b01220a9c20882b7056608b407a823504a6060c13089d10b7615bc1b883f91359012e00e822d03520b140968bab046a00fc025844f114a0ec416f8322809706a404889d10b7225542e084df0b7608b45d5823515fa046407a87590306012c2ba441b979609fc128404b8eb226d428e849d065a012c20782230eda1c3a162c1a9058900b6016848b00b10f961de898c87a312944e884b70b760f443458aea87a31b74226870c874b1b6c1d286d6844b039c19140ad87a20f9203cc07900ea028c0568224830314b40c042f18cd20d2c32d404b83061b6c34c870b04ba012a09dc13b055a0bc214dc25b053510565d580b712a5104e37e86f70df6016c37c441188561072207c6e10e6a25f434f440988921f22202c7f705521f520d8c14903610bc6229863104a204ec4fc81bb01ce0bc203ec21700f9025600b809485430a8440843e187c21f92096cb3902590ae61dc877082af055c15c8ac688031e0c406839f0fe904b65d5812d016f02dc0df815e82c7058c12943f996aa2d5a150c2a1105a20bc2d1882085ef0064012807b000a0bda1fbca150bb6094a1fac7fb155620521f0c2a9100d0446438890902222312136c26d04a50b4e169837e87a708a40cc836a848f18cc123802687a310f421d873e800f08b41f183e1000d0c7612e85748613075c12b40238046006408042c5845a2eac0238234836303d40d842ab8c6200120e9c1d3154900360068af6852b161c25a42458d320e8c392421d863a12da0f2c3db15220f4c57b41c983ca1dcc1cf880882430f441848752821f043c378810f0cce043c155821d052a04840e4421d821e0aac10e8091095212d42e28549048a1a7a10ec10f012212a425a85bb05561a9c315856f049a08a411581a1033e1ed43d389cf107e1eb43ce83b104390aae12682ab0952043c114822b131203d4093871f09721caa155c24d15d2043c0e482ab0e3e0b141f2c73d08861d22162c0910952) (ReplayFast.packedGroup 6 0x24ac496832b017a00bc492804305f60d3c01e856503e607bc2a98923123e19c4031402f865600bc17e89c0808724a447a815101aa24840698869008e24ac021891f03de017c26d4043808624a40698869008e24ac05180810186075c0c2809b163e0abc1b540c390d2299448e4081808e24ac272854f00be0af2027c0d51242011c495832b017a013c27284ed0a9e15ac040834f053e0a3417d8b5d1261013e47a815101aa2484029804712560cac05e80ab009e0d3c529829f05f624bc49880d7123e276406189c50101035e56c8b5d164e102c17b40c381560a3c04fcbc912490206023892b01aa248414f893101a621a42d5805f87fe280a027c8f500a6011c495832b0ace158c4e2804f16520bb2027c0d51242034c4348047125602ac0fa8931009e0bd414685ab07fe083a027c0d310d2011c040892a8003011c495892d065600040278929053a027c44180d301aa21a449081f500be24c42b38b5d09d202061888080813f24b4023892b0656027c27984f509d215ac02f892101b2035a04fc92d0002013c494829d0146027c43480d9124223d40fa81ef1262247c5ae82fb130600cc16183b1123a22a444b818506cd027e0278929013e011c495832b017a030c27284ed0b0615ac1a782fb0531033609988e681870174066404f808e24ac195804f0ace159427485530186248406a80d91106035e43480cd819a2692061c047125607cc0f78923123e030c44180d7124a224c166886881af0bac1c180628187247c023892b01a621a4532891d03ae261a040ca671249013e023892b017a0d3c17f82fd1106249406a808112410006023892b125a0cac027888301a60354490805f10d223d4023892b017a033402685670ac613a4176800100c1017e023892b053e294c498892f081a280a027c047125624b419580bd00da0dec45c804f02b2017a040ca53059624ba02fc55b14de158c1c0834f05f60bfc4b88928808f035c06d888310d2011c4d282cf00bd018e12788e680bf249c2728509008e017c4988063065e080c49483791172041423688e680c713942a782bb13da1e24146892512520c345ae404781b621a402680d7110600a403688f501ba248405380a3167e044c02b88a901d20dec1bc8927040624b40a8806309ca13a42a7814f018627b415d8923123e24941468111031a011c013405f81b621a406b8883005202f402f892d01020184045c379167d02060458927066e017c49680dd124207d406d8869009a035c441806d11ea02f427280810ab6052c473405f80be0374490845501b621a402680d7110623d419c815115be27142748084819b0dec59f408590d2269459f837b047e249a040c4e709e2139402f892501ba24840fa80db10d2013406b8883005201b447a80bd019a053c2ad8923029a22e40428303125203bc09780810211021604281c70213093c48f40cd866624a41c8898080bf23d402f8151029a24b41bc88b880bf022c493833701ba24840fa80db10d2013406b8883005201b447a80bd014e028c27c855b09e214ec02f8b3f00ae03341b9837d021224744bd80488117037449081f501b621a406b8883005201b447a80bd06ea0dec4968b3f0672054402f405791ea21a459f8113137622a2005c3db0126268c1a4808a800f0c6c55d831b020e0e9400384530016015c3f781c900760712005c05700160c6c08383a5000e1fbc02a81c880af0c6c08380570749002e18d824904be07f42ef800b0f8107f6124845303fa0c6a0e2c4010426071212fc31b0122177c22981fc8493007418d4245845e043a07fcab30b9d015e09381fe800f001c03d82b3082d001e22881a114b62b3c02b800707f603fc15881bd004d06be0918147061206ba046c45301ce023410641b982de06e20e9c26908c2092c3f181d3050d090e1488303150e13bc041424182de0ea41ea423f93da0b044a084031249040e134824b020508e613c85e5152908de0d0804a80b3064402c421b887602445f341f180a601cc19789c6839b07c458140cd819a07344fd816d043508ae26184c4813310f424f85990132174415381910b42074200fc227003e0baa061c0c313b1089e19382fd0b7d003e284854f066a003c5854221817227ba10bc251040e09ca108c651075a1972101c927066a24b20fbc03b1359063e0de818e83b30ef44ce8aaa837329844cd8aaa836b12d42e084df02ad06c61ee822083130a9c1c2418393521b3a0bcc3cf14da2d6209ec2bf088e10ec370413b8e0a096c351412184d2040e08184b103b1022e0458ab7063104461b9823e81fb0ec409040f386ca03ca047c269048502361da808f1691016e08780558122015402c819113a216ec2ca8af700b50156028813b01260ed413a812f14ea051407e80ff00ee285404683d3004a08341ab897900aa044209dc01d00a10446484887102222314443814d02f1023622983b51422089c0c4405585b60b7c5764051821e0244028813d011a27442dd859515ee129454882a70322170422980550ade060c116813b01ea06c43f6867b07ca1fd20d8caab0e59060e028813d011a27442e0845300aa1a82046c13d00a2023434f413b8c62114c0d88182811b0234252813b036a1fac1f28678836b2e7c395413b90161fcc5a7867e811b18c422983b10b6a06c45ad808d056a04ec130828115f6)) (q (ReplayFast.packedGroup 6 0x10a015c02f11ce01dc01c815d00660024494800f002222a40238001009a00ac063806109ca153c54c81ed01620cf43c4892680730044454804711720b64434802b018e018427285090af900be00780091252004445483830a2e00ca014c12f005e28a2007c00f1259000e00888a9026a000a007c375124e0024494801111520de43c4806d11710026004888311ea00444548135000600a44928037008e012417d804e801300e4187892b11ea002449683cd0656033c17d80650b9d002601e88f500720c3c4958011115200a449280470012239c03780e5029604c4029805f008a003c03d800103da02c40b2892303f207cc49081d5012a06fa02fc011001200e4189814280a70ca402980cf006e141a004c045001e00e4187892b065223d4067807b008e00040b080b103da0de445c814d0011011601c830f125600a4492832911ea033c17d892d079a018a007c039061e24ac19488f5019e0bec00888a9008e0d0c177892d00ce05441e6817b069e04bc098856311ce003c5af88b8807323d40148925008e012449580cf008a0c941a08343068a249c4968067126205441e6817b025e00e4434886300be29da022c049125623d40148925002222a4022837506f2249c45c832913da01b64bf857c808b23d4024892b019e011c000892d02a20f34033817b025e0112033c52100cb00a4492854f0a12269c493837500ca24b202bcb0b0a2215644f64029802222a402b88830052000c09a88f480631f4c0304003800624ac49280c509e614144e28047002222a401880f9002222a407188b906f6269c4934065802222a4023837b12d222e202bc001062228a403d829707a62a82001c2c905ba0b5c4938869000624aa014c30d0091000e00188b906f224b447a8011115204d41e680288007000c47a4045812e006417a4043818e0044454802b008e018201ac5b313ce089a019c2d910d100be17d8311005e0d3a014c0bf008e269401484eb125a14940e14011808e00cc021892500ca0044097804505f60c3c4418035009f013c1708868809f269405f89dc808b00cc024806480230194019800100220c3c59540118002015c00882df00650046441801101d6239c02389a509ce13c405f8043124a00d40198065067600041ac82fb009e020a008c92f1106011c4d284e70a5202fc0218925006a0404022891d0ca20fac0cb819500fe004448340659252010c4928033008e0b841678869124e0cbc032404385ae00ca014c0cf008e00a44d284e709d613c429280831512030417d804280bf033c02380670acd0176434804700cd00ce495800100ae017449288f5019e011c2d984ed0ad6017c0368033125a0f34050406d80020bec1838b2b1105017e023805d124a16cc275852511ea033c0978a07110604fc473814b02f60f34019892c80bb23d4023805d11720de449683cd0cc10176164892705ba000c43440578b9221a2024c00106760d62023c8f5000201244348047117204342e488a8808f0124434804705c624ba023c047009221a402b82e11255015e067815d06f60b741bc8927124a24b410189a7079a27142b38a530b6e0d3c490847505fa24c41048928808f0124434805705ba249447388a902620de449682e105aa24ac10180cf079a011c29a888280af012443480010b4d012602e8b3f06f6017459f806d02c601b402e808b040624b40a8811311522cfc07480c7009a015c25983730a6202044418075007e04e403a8927045225ec4d089e903ba012448f8921124a017c4ec408181d214c41b984b311ce24b406380290266239c114863112f6064c02482a5124a090c494406d80ba022c101892d02a2044c4548b3f01d2031c026800100ee057450a810b010a220c0368081025e05bc5af824f070205dc48f8a6f078a07ec2c289310ad226bc1a2892b12520bfc1a7408580ee04fc3c5817714362caa040c373142a03a401484b300ee249c114897b008a02d402489e9124a07041a989ec80bf27144f6404f826623d2023c3070a96031201ec375124d00ce1ba8033124d00be19389288003011c49580bd005e249c01e888300020364490804f124a0c1c171892f0902017c1a84063869e017e4ba89a6809f0b74000c02f124e000447a8869008e00cc495404391ce0bcc494403d808e24ac000802f124e034c43488f500670de400188b8805f0dd4000c047125624b400083cd11e900064968001124e00bc44188f500da014c023892b065602f4055803305da158c1a782fb05fe0c1c04f8928806700f4023892b0656010c43480d9124207cc0f78923123e017c2b38565138a13c40198789125100ce023892b017a02a40278033123a28c40e0824f019a021a027c2fb060e013a02fc047125602f4055834f14a60bec17f892f01ae24a2021c03d008e24ac19580bd0086159c1a782fb05fe0c1c494804f924a0a5c5ae404380ba011c49580a70146271427489a5167e044c02b88a901d212cc1b980af051a064c114403d926200f449080d911ea014c023892b008611742db856708ce271451b404391ea0544498806d008e24ac19580bd03960bb44e3847509ca271449782db010900f60368053008e24ac0fa8479039623d2017c001124e014c49680471256035449088f5009e24a4039802f126207d423c81ca805f24a447a80d51242034c4348053008e) (ReplayFast.packedGroup 6 0xc42dd8595152608bc0d540a580c6027c02a80310b76165401d80a315ee1dfa051c1910fc502861c9800a813f016c01d83e9013e001c3ba8574813f00741c6409d8892050204dc2370dbd023e3cd87990eb61e1a02fc05f03c502160a9874481072e8c0d9408188a2066c0de8bcd08c204b202bc49f0a7d003e1da809316d2094402b800e808b06640d4403d936a16541ed80450c8100ce2ec88c7007a0ce40fa803280cb060c41540598762002a01ac443081100ce1d385d90ba6026c0a8808680171cbc04282370e4e00cc395872f0016043c01885bb0b2a0244041864080671cbc252800b010a043c01885bb136a16540488033006a1caa005c08100161cbc02a8003006216ec2ca803b00b1002e397808100aa00c42dd85950076002c02cc7e303222bdc40e400b8e5e020402a83e90066182c394800b0fd20524032400b8e5e0204019872b00aa00c42dd859500762bdc005805880cb12c442487e304de11cc130806481031c9c0408085803a00ca040c2370e5d01f64e885b912aa170426f84a514d6086c21d87c317a2099c132808e80a7056c0a4808080a3068408e403380661cba01bc43d0ed900ce0198051006216ec029803300a200c42528085047a01f401b4053810a1aec029881c8067021404e86390d6e00cc409409d846e02143b580a51479021604287270e5e1a5c12d8051013e08a4090809d0f59027e02880310d2e096c12587af094a08f43d640858d2e027c0428237103d0216042872e813f097436c40858c6212f4252804b046e02440d1819d096a16ec2dc89b512aa1db4042876904ba1ae204ec0310b761654048819115ee027435b825b02061eaa04ec4bd006216e44aa85bb136a08dc0ce876d082a29fc035409b81a205cc1ea4099953a201203dc07b092d025e1ae83bd03122c6a046c1810359000e22d842307b2110c117803100062d1401589b103ee17040e6859f09be14bc5808bbf0652034404640958336063a038c07103c1023e038875e811b01c454b408b80e213f2043c0711365009601281a6810b091c1ef81a481071c2415487168103048c079407f8d9e1164366407b95ae00ba03ac3bf08ca29ca039c4a502ce0f043b340718c4201c44cc84a50c4101c62dd89b500e204942dd8621046e190c3118621093a193400e83bb0bf901c62dd89b500e601c4219861680df05b4014405f8766049c52f8af1035e06f4078805f15b608c2036c11f03fd01ae3a3806f0dbe01ac01885c50a920964036826100ea09da036c06b00da012c0c880310b7614dc12881b70b52004a03ac219002501be11b806d8e761d0c01884a5047a004a035c1d30dfd018e0e083e900b612cc03180678fc6092c426808e80cb0b1c4ad406380b6018c03282590d22016c032825909aa00ec1f4896f0825019601d8007089615d2031c12f00a2112c031825d007606442ba812f07521f8c4ed86fb006217142a48b070025018e0978051007609742258819075227442dd859515ee1cd2030c26b0511017e459802680bb1c14351829b0e71015e4cf801c809b2c44247804c806718ec019881480a7127c2ea4037887a28f2019c43b012227442528459043628f42e081df135a29cc0f983af09be00cc241402980ae001c014805d006e198c029866707b6026400e405d8cb600dc33180130886014c24f866b085227442dd85910756197202bc013006e198c221821100a619ac214857480a7197402980298cd600dc014866280a700dc331866b094a0fc433580370cc6016c029865504b2291432c40538cd6114c01b86630026084c33340378cd6198401b865b0096004c178844502e22a2c32f866507be0d84257897b03460aaa01bc44f0cd619840098bbb0566199404884a5168a0ef432f83b1036a199a009c74d006e004c381805300aa1cfc02581a10039014e00987030e421fa401d80f50466258439640138e6e09d426a80130de600c42e1858f006e19a40ba8a6112de1cb42eb83b3024e0e62008c6310021013e07b81b8809b0eac10f404988522c5a023c39f0c91011621d806a80870c84112403d888a121a01cc63106d100de01b86688027004c33440378e9a1a8439080f7148216ec2ca80370e7e014401d8749015a2bdc13e81910fc61c0a01bc6a1075a08dc048832d027a0872009c72104c612b4250861d0c321cdc003817509a20ee41de872d06c200dc52486a101ee0a6c12d88171036004c2a18547060a14742c780fd0e2500de13184ad09a20f041df856d0aee15bc4aa85490b162dac13d8ac107aa07d45824035887a0792019c0d1065603fa018c03b13a100be21f8aa88057116c2138bc0805300ec02d401181f60942007c1bb0119002e22c83b508a6002a004c1bb04d60952001c4a7052a101a000c8f5001e004449583cd001224a40238003124e0004492803505aa21a2001c00300022492001c00912520a4c007801112560f34067833105fa0d3c2b389c5015d000600880031106003c49583cd019e0544023800105ba01742918567005205ea008c00f02a2002449480111152011c0158925006e00bc17082cf10d2249c063806109d207c2017c09d002222a40158925006e00244948047005e22e4170886906f600c4493402f8056249400888a9001e15f40178869002222a4071800912520cc402382d100ae249a017c50f09d6))) (q (q (ReplayFast.packedGroup 6 0x24a023cb110065002e04c800a804300844c5818502be082a01ac03104ba012a017c15f0416095a00ec0010039003e1de8be102f20a9c0544009840a01c2000c001012a025c00780090112026a007c001012a13542648001012a025c00781db0289003e04b82568003014403f800300720454053802f0002018c01b8055077a0ba45c28079001e00d412b81bd15e2014c123400f80aa0ba41de805100fe0f6c24f84ad001e124456482530b0209842f18672805f00e4000805100fe000c22c802f009a0ba40e785a50b2e15c4039871914f226e4023402f80061164028807f077a095c0db8a4f0ee10006000803a801f01541748a1306ba001a000c00f023200e41de8003000200bc2ee857b12ba02c402d402f80a201fc1ed83bd17a219cc02a826104a206dc03d8006801f0ef408c805100fe003c03b857f0af616842c5802f0052000c1c4805f144e001a017c02f08c101de00781190162000a007c123023201dc028807f017225bc26a8269001d02e61de805b12ba15fc2c085a10bc6000c02a80af165e29ec26940b185d2291c3f387188137024404d800a8153232c03c409b8136027409b404f807200ec025804f0031024e075820a80db06ec05c80a900222e8c10b845303ce0c5c26a8976807318c422983b501262bc40a38ab5041a0d541ab803900da02c405d8207158900be0178002816b00a407b804a815f116402a40a187720282053c39d07420132005c395001502961cb800a81470e6c005409f8252002a04ec3c70015026e1e4800a813304ac0054097824e002a04ac3b3001502461b0800a8103025404040518c620142047c39f03b1022e120899b104d015e11d88ba8093015c0268049011604640f4408d81ee00a2045c25304c2015c026829b009100be1ed81b7005d013e02780288003000404740878002026203fc0010e810196000806480fb000403f405d8002017203cc0010e8d01d6000813a80e70004202407180020f82035c0011075018e000864e80bf00043df405b80021f2a02bc0010f41015600087e4809b00043ea404b80021a8a024c0010d5d00f600086ce8077000439c4037800220aa01ac0010f3500ce000871480630004372402d80021c12015c0010de900660008722800f00044034005800219f2001c74b0003000411b8001000e00ac17d844f000a002c00e83b1002602444e885c109be0acc00181570d3d001600c8b9f000900ae0028019148216ec2dc85c30ade15ec4aa858f0056002c1de8b1b0236125c51581711186298410a851902aa0ccc17e8201019e1814045402b948216e44aa85bb136a00040258007003a17ec3468693089a05fc5a1869d0eda1a7a00cc01d0d2a001e09e8005094a2af4003812f0002001412d825d062a17fc5dd816903a6026c2d8801300e60e1c03a8a8b16c600ac1a68265010d001e003825b04ba17fc36a8a410b86163c2e084df000a024401480330025001e00283a91479000604880010e7a000400c802d0d3600c437689d10b76001424e870d168e001c13a860f00fa004a018c00100321c34002803b0062170439e84df0446004a003c001005a001c34d402d805a002c56980e1042900b652085c30b1e000400c870d000a0ef42ec8012803300140008a410b76170c2b7857b0b1e00b434d880f0032002c04b871a80330004016869b0032004c13a860f003a2584048873d038201f4376402d8002290400c801304ea16e44aa85c109be16ec056860f000a12744be809100e21cf200cc0010dfa29042de80ad000a127426a896f12161a6a003c6fd04b6091437680310b761c6c0568780800b00040098731046e1b6c2238007147a097400e869880071a745dd86928003016c000801900760fa43ed80310b76165401a8003000a0fbc0c8802d0ade08b403c80f51556017c0054005800a00641ed8710800b00c42dd856f0b2a00ec02689b90139000e00c8035006216ec2ca803b00921f8c0c8809d0fd203d40008199109200ec1f487db006216ec2ca819107de0f5c2b787e10c5a000c3ee84b1000a2aac0054035806a00643834035806216e44aa85bb136a165401d8001006a18c401e880315ee00dc0c88057100100f601a80550322000431880310b82137c2dd803b000600f43ff8057831e0e2c1bb4055806216ec2ca803b15ee1c7a01ac03b003200d401885bb0b2a00b40c883ef07ae29c457b85bd000212740cf819900d612c4155800b02061a24359825b0f4d00964e4853503d50066000805b007600c42dd8595136a015415680630c62015c1568417054a00640124063887a0f6c57b8191045a0744011405580aa016c01d80310b76165457b81910fc6000421e849d000e164411680f50ade13542da800b1556016c01d80310b76165457b81910fc626d421e800107b6190415381d108a6084c08b40558c62000402a805780b6074c01885bd000e000426a85b50016023403180570f662e7c37c408d8d822e7c359406390522e7c401405588a60ed40498af1156a06bc0134049806216ec2ca803b0091000604f8055006216ec2ca803b000201260518af6800302942218063013e015401885bb0b2a00ec11783e90fc621241258191109a069458f8a9307e600040be8187011a24d421680a70a6615640248455083d012601d89350062170426f8049126e25242068932814f) (ReplayFast.packedGroup 4 0x8c02280f5000600a418d81db007e009c11a80ed04a609840648059165602ac17a80a3077200542b88009010e1dc2004c36d06e212340044015800616342d2874f135201f2003c5af0b5a26d44aa8056800b001c00280ad00060054002807f093e000418d85d10b420f6c45d81b704a2098402e4015800201d2003c005015a01fc02f8001007a127c003808d00a200da002cae9049a18c40d0800308a200040418411005206dc03c846b00d60014130801517362b2a00ac03d00be096c0b68238800b068422880830376296c01280010046020407a825301d608d4065801b02d6283c4f0822104162cc44ed800505ea2104488891b10ce012400989190696007a008c01d002200c418d8019006a128403c8003027a01ac54f8a7b0361004600883df0c662d0c048802f13260cfa008c31b05461dd4008838d0b22004c2a18031009600b40378b06802318c400b80110029005e1b280910042013200ac4af02a627a43ec804d013100461b1807f00320b1c2578067002e005400d8bab016e106c50a820b01220dfc1dc809d00a6011c1288011031601a459280de808f00a400183db036e264c0df8419164a018421082db0456011c2c9859b0b3a163c597806480a7259c4ca405185362e740f440219312008405b820a809b08b40d48bab068e)) (q (ReplayFast.packedGroup 3 0x73c2d0802b0bc22f441dc809100160212002c01300320074025802d003a0c6c04680050012128447f8030801309841298119003a0c6c00484a1008200a200ac45900050026009843b0005001e0028007013e09b2003c005000e09ac4b24007800a000411680030012104403c806b008a02cc25581b700260f7421d8007159616842f08a6b04c2094c04c82350196006c17c89ff02d5002603f8229045a03d400280030052000418d80b3036e00ec00480150b1a16942ab874f05ce01f40b783d50692005c057834b0025005e2298059063d005603f831b0ae200641b882a7055200cc22980590085002600281b70002) (q (ReplayFast.packedGroup 2 0x15bc048804b0ac2162c04a830b0bb20b9c05040018032000405a4003800a0b9c01c80450012013c001863100b2001c0cf81a100fe002c1298257014a09840db82b880170164318809f0132009c1568a0100da039a004c01500250016009804f002a18c400381a100fe067c0c8800503a601640098003001a) (ReplayFast.packedGroup 1 0x110026000c0838631003200cc000807f0342114401d834b001e001a000c03b0032000c01982a90026041c1a5800100520dc4047808b0ae6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17037 : (runProg 6 (evenMask 217) (s17037,get4 s17037 0) p17037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h80 h84 h90 h93 h94 h100 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u100 Z2270 100) 107) 108)
  have u112 := (R u108 (R u107 (R u100 Z2273 100) 107) 108)
  have u124 := (R u108 (R u107 (R u100 Z2276 100) 107) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s17037 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5780 u106 106) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u7 Z1149 7),Z2623,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨Z268,(R Z6941 u80 80),Z268,Z268⟩,Z1639,Z2897,(R (R Z4890 u76 76) u117 117)⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z7445 u28 28) u80 80),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,Z1930,Z3390,(R (R (R Z5123 u20 20) u84 84) u117 117)⟩,⟨(R u1 Z823 1),Z2295,Z3739,(R (R Z5308 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5838 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1231 u84 84) u120 120),Z2666,(R (R (R Z4183 u20 20) u84 84) u124 124)⟩,⟨⟨(R u7 Z317 7),(R Z7075 u80 80),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u65 Z1701 65),(R u62 (R u57 Z2971 57) 62),(R (R (R Z4918 u20 20) u84 84) u120 120)⟩,⟨⟨Z629,(R Z7578 u28 28),Z629,Z629⟩,Z1975,Z3469,(R (R (R (R Z5154 u20 20) u84 84) u106 106) u120 120)⟩,⟨(R u90 Z908 90),(R u62 Z2356 62),Z3801,(R Z5606 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6345 u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1388 u89 89),(R u62 Z2781 62),(R Z4641 u124 124)⟩,⟨⟨(R u7 Z336 7),(R Z7250 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1790 u36 36) u43 43),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z5038 u112 112) u117 117)⟩,⟨⟨Z685,(R Z7747 u28 28),Z685,Z685⟩,(R u71 Z2016 71),Z3613,(R (R (R Z5181 u20 20) u84 84) u124 124)⟩,⟨Z1076,(R u63 Z2411 63),Z3862,(R Z5709 u106 106)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z6788 u80 80),(R Z163 u36 36),(R Z163 u36 36)⟩,Z1553,(R u63 Z2839 63),(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112)⟩,⟨⟨Z387,(R Z7304 u80 80),Z387,Z387⟩,(R u108 (R u100 Z1862 100) 108),Z3337,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩,⟨(R u71 Z746 71),(R u121 (R u107 Z2121 107) 121),Z3675,(R Z5271 u106 106)⟩,⟨Z1118,(R u121 Z2541 121),Z3884,(R (R Z5747 u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5817 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u71 Z1165 71),Z2643,(R (R Z4158 u20 20) u84 84)⟩,⟨⟨Z287,Z7016,Z287,Z287⟩,(R (R Z1656 u80 80) u94 94),(R u57 Z2933 57),(R (R (R Z4899 u76 76) u117 117) u124 124)⟩,⟨⟨(R u107 Z535 107),(R (R Z7451 u28 28) u80 80),(R u107 Z535 107),(R u107 Z535 107)⟩,Z1943,Z3422,(R (R Z5140 u20 20) u84 84)⟩,⟨(R u65 Z849 65),(R Z2319 u61 61),Z3758,(R Z5467 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5847 u112 112) u117 117) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2677,(R Z4362 u124 124)⟩,⟨⟨(R u71 Z321 71),(R Z7097 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1729,(R u57 Z3022 57),Z5006⟩,⟨⟨(R u93 Z641 93),(R Z7591 u28 28),(R u93 Z641 93),(R u93 Z641 93)⟩,(R u7 Z1984 7),Z3489,(R (R Z5167 u20 20) u84 84)⟩,⟨(R Z940 u20 20),(R u62 Z2364 62),Z3823,(R (R Z5614 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6745,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1393 u89 89),(R u62 Z2789 62),(R Z4701 u124 124)⟩,⟨⟨(R u7 Z340 7),Z7266,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u108 (R u100 Z1846 100) 108),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z5048 u120 120)⟩,⟨(R (R Z704 u80 80) u94 94),Z2030,Z3619,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120)⟩,⟨Z1081,(R u107 Z2440 107),Z3868,(R (R Z5714 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z6808 u28 28),(R u100 Z180 100),(R u100 Z180 100)⟩,(R u93 Z1580 93),Z2848,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120)⟩,⟨⟨(R u65 Z415 65),(R Z7398 u80 80),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1879,Z3353,(R (R Z5091 u20 20) u84 84)⟩,⟨Z765,(R u121 Z2128 121),Z3692,Z5287⟩,⟨(R Z1127 u94 94),Z2560,(R (R Z3903 u20 20) u84 84),(R Z5762 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5823,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1172 71),Z2655,(R (R Z4167 u20 20) u84 84)⟩,⟨⟨Z292,(R Z7038 u80 80),Z292,Z292⟩,(R u1 Z1666 1),(R u57 Z2947 57),(R (R Z4908 u20 20) u84 84)⟩,⟨⟨Z551,(R Z7467 u80 80),Z551,Z551⟩,Z1957,Z3430,(R (R (R Z5144 u20 20) u84 84) u117 117)⟩,⟨Z864,Z2336,Z3763,(R Z5495 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5855 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1352,(R Z2741 u61 61),(R (R Z4573 u106 106) u117 117)⟩,⟨⟨(R u71 Z327 71),(R Z7195 u80 80),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1744,(R u121 Z3059 121),(R Z5015 u106 106)⟩,⟨⟨Z653,(R Z7596 u28 28),Z653,Z653⟩,(R u7 Z1992 7),Z3505,(R (R (R Z5172 u20 20) u84 84) u112 112)⟩,⟨Z958,(R u126 Z2382 126),Z3829,(R Z5630 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6755,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R u126 Z2816 126),(R (R (R Z4733 u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z344 7),Z7278,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u100 Z1851 100),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5058 u20 20) u84 84)⟩,⟨(R u7 Z714 7),(R Z2053 u36 36),Z3644,(R Z5243 u117 117)⟩,⟨Z1101,(R (R Z2477 u44 44) u64 64),Z3876,(R (R Z5734 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6846 u28 28),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u93 Z1591 93),(R (R Z2876 u120 120) u127 127),(R (R Z4782 u76 76) u124 124)⟩,⟨⟨(R u65 Z431 65),(R Z7409 u80 80),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1902,Z3373,(R (R (R Z5098 u20 20) u84 84) u117 117)⟩,⟨Z774,(R Z2162 u44 44),Z3710,(R (R Z5294 u112 112) u117 117)⟩,⟨(R u7 Z1135 7),Z2585,(R Z3990 u76 76),(R (R Z5768 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5829 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1197,Z2662,(R (R (R Z4177 u20 20) u84 84) u120 120)⟩,⟨⟨Z296,(R Z7069 u80 80),Z296,Z296⟩,(R u65 Z1694 65),(R u121 Z2961 121),(R (R (R Z4914 u20 20) u84 84) u112 112)⟩,⟨⟨Z599,(R Z7478 u80 80),Z599,Z599⟩,Z1971,Z3446,(R (R (R (R Z5150 u20 20) u84 84) u106 106) u112 112)⟩,⟨(R u90 Z895 90),(R Z2346 u125 125),Z3780,(R (R Z5504 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5863 u117 117) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1373,Z2772,Z4625⟩,⟨⟨(R u71 Z332 71),(R Z7217 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1757,(R (R (R Z3094 u28 28) u44 44) u64 64),Z5031⟩,⟨⟨Z676,Z7712,Z676,Z676⟩,(R u7 Z1997 7),Z3534,(R (R (R (R Z5176 u20 20) u84 84) u112 112) u124 124)⟩,⟨Z1046,Z2401,Z3858,(R Z5641 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6780 u80 80),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u62 Z1515 62),(R u63 Z2827 63),(R (R (R Z4755 u20 20) u76 76) u84 84)⟩,⟨⟨(R u71 Z366 71),(R Z7296 u80 80),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u100 Z1857 100),Z3322,(R (R Z5065 u20 20) u84 84)⟩,⟨(R u7 Z723 7),(R (R Z2080 u112 112) u120 120),Z3651,(R Z5264 u117 117)⟩,⟨Z1109,(R u57 Z2509 57),Z3880,(R Z5739 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6912,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R Z1629 u28 28) u64 64),Z2888,(R (R (R Z4864 u76 76) u106 106) u117 117)⟩,⟨⟨(R Z461 u26 26),(R Z7416 u80 80),(R Z461 u26 26),(R Z461 u26 26)⟩,(R Z1923 u117 117),Z3384,(R (R (R Z5117 u20 20) u84 84) u106 106)⟩,⟨Z779,(R u108 (R u107 Z2222 107) 108),Z3733,(R Z5301 u124 124)⟩,⟨(R u7 Z1143 7),(R Z2610 u122 122),(R (R Z4050 u20 20) u84 84),(R (R Z5775 u106 106) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5783 u106 106) u117 117) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1158 71),Z2632,(R (R Z4138 u20 20) u84 84)⟩,⟨⟨Z269,(R Z6961 u28 28),Z269,Z269⟩,Z1641,(R Z2899 u64 64),(R (R Z4891 u76 76) u120 120)⟩,⟨⟨Z493,(R (R Z7446 u28 28) u80 80),Z493,Z493⟩,Z1931,Z3413,(R (R (R Z5124 u20 20) u84 84) u120 120)⟩,⟨(R u65 Z840 65),Z2310,Z3750,(R (R Z5310 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5839 u112 112) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1232 u120 120),Z2667,(R Z4243 u120 120)⟩,⟨⟨(R u71 Z318 71),(R Z7077 u80 80),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u65 Z1703 65),Z3018,(R (R (R Z4919 u20 20) u84 84) u124 124)⟩,⟨⟨(R u93 Z631 93),(R Z7588 u28 28),(R u93 Z631 93),(R u93 Z631 93)⟩,Z1976,Z3471,(R (R (R (R Z5155 u20 20) u84 84) u106 106) u124 124)⟩,⟨(R u90 Z910 90),(R u62 Z2358 62),Z3803,(R (R Z5610 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6733 u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1389 u89 89),(R u62 Z2783 62),(R (R Z4663 u112 112) u120 120)⟩,⟨⟨(R u7 Z337 7),(R Z7254 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1791 u43 43),(R u126 Z3201 126),(R (R Z5039 u112 112) u120 120)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z7753 u28 28),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,(R u71 Z2018 71),Z3615,(R (R (R Z5183 u20 20) u84 84) u117 117)⟩,⟨Z1077,(R u63 Z2415 63),Z3863,(R (R Z5710 u106 106) u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z6790 u80 80),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u63 Z1560 63),(R u63 Z2840 63),(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨(R u1 Z389 1),(R Z7305 u80 80),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u108 (R u100 Z1864 100) 108),Z3341,(R (R (R Z5070 u20 20) u84 84) u120 120)⟩,⟨(R u71 Z748 71),(R u121 (R u107 Z2123 107) 121),Z3689,(R (R Z5273 u106 106) u117 117)⟩,⟨(R Z1123 u94 94),(R u121 Z2542 121),Z3885,(R (R Z5748 u117 117) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5819 u112 112) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u71 Z1167 71),Z2644,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨Z288,Z7017,Z288,Z288⟩,(R (R Z1658 u80 80) u94 94),(R u57 Z2939 57),(R (R (R Z4901 u76 76) u120 120) u124 124)⟩,⟨⟨(R Z540 u76 76),(R (R Z7452 u28 28) u80 80),(R Z540 u76 76),(R Z540 u76 76)⟩,Z1945,Z3424,(R (R (R Z5141 u20 20) u84 84) u112 112)⟩,⟨(R u65 Z853 65),(R Z2320 u61 61),Z3759,(R (R Z5469 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5850 u112 112) u120 120) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R u100 Z2695 100),(R Z4456 u117 117)⟩,⟨⟨(R u71 Z322 71),Z7186,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1735 u36 36),(R u63 (R u57 Z3029 57) 63),(R Z5008 u117 117)⟩,⟨⟨(R u93 Z644 93),(R Z7592 u28 28),(R u93 Z644 93),(R u93 Z644 93)⟩,(R u7 Z1986 7),Z3498,(R (R (R Z5168 u20 20) u84 84) u117 117)⟩,⟨(R Z941 u20 20),(R u62 Z2365 62),Z3825,Z5626⟩⟩,⟨⟨⟨Z88,Z6751,Z88,Z88⟩,(R u90 Z1421 90),(R u62 Z2790 62),(R Z4702 u124 124)⟩,⟨⟨(R u7 Z341 7),Z7267,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u100 Z1847 100),(R u63 Z3231 63),(R (R Z5051 u117 117) u120 120)⟩,⟨(R u7 Z707 7),Z2044,Z3620,(R (R (R (R Z5188 u20 20) u84 84) u117 117) u124 124)⟩,⟨Z1087,(R (R Z2451 u112 112) u127 127),Z3873,(R (R Z5715 u106 106) u124 124)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z6839 u28 28),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u93 Z1581 93),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R (R Z4766 u20 20) u76 76) u84 84) u124 124)⟩,⟨⟨(R u65 Z418 65),(R Z7403 u80 80),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1893,Z3355,(R (R (R Z5095 u20 20) u84 84) u112 112)⟩,⟨Z768,(R Z2157 u44 44),Z3696,(R Z5288 u117 117)⟩,⟨(R Z1128 u94 94),Z2576,(R Z3935 u106 106),(R (R Z5764 u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5824 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1174 71),Z2659,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨Z293,Z7042,Z293,Z293⟩,(R u1 Z1672 1),(R (R u57 Z2948 57) u61 61),(R (R Z4910 u20 20) u84 84)⟩,⟨⟨Z557,(R Z7469 u80 80),Z557,Z557⟩,Z1959,Z3437,(R (R (R Z5145 u20 20) u84 84) u120 120)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z2342 u125 125),Z3775,(R Z5496 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5857 u117 117) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1358,(R Z2743 u61 61),(R (R Z4575 u106 106) u117 117)⟩,⟨⟨(R u71 Z328 71),(R Z7199 u80 80),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u100 Z1750 100),(R u121 (R u107 Z3060 107) 121),(R (R Z5017 u106 106) u117 117)⟩,⟨⟨Z654,(R Z7645 u28 28),Z654,Z654⟩,(R u7 Z1993 7),Z3506,(R (R (R Z5173 u20 20) u84 84) u112 112)⟩,⟨(R Z964 u84 84),(R u126 Z2384 126),Z3830,(R (R Z5634 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6757,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R u126 Z2818 126),(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R u71 Z361 71),Z7285,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u108 (R u100 Z1852 100) 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5060 u20 20) u84 84)⟩,⟨(R u7 Z716 7),(R Z2055 u36 36),Z3645,(R Z5245 u124 124)⟩,⟨Z1103,(R (R Z2479 u44 44) u64 64),Z3877,(R (R Z5735 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6847 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1604 u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z4811 u76 76) u124 124)⟩,⟨⟨(R Z436 u89 89),(R Z7412 u80 80),(R Z436 u89 89),(R Z436 u89 89)⟩,Z1919,Z3375,(R (R (R Z5099 u20 20) u84 84) u120 120)⟩,⟨Z776,(R u108 (R u107 Z2219 107) 108),Z3712,(R (R Z5295 u112 112) u120 120)⟩,⟨(R u7 Z1137 7),Z2586,(R (R Z4010 u76 76) u106 106),(R (R (R Z5770 u106 106) u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5830 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1203 u20 20),Z2663,(R (R (R Z4178 u20 20) u84 84) u120 120)⟩,⟨⟨Z298,(R (R Z7072 u28 28) u80 80),Z298,Z298⟩,(R u65 Z1695 65),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R Z620 u29 29),(R Z7482 u80 80),(R Z620 u29 29),(R Z620 u29 29)⟩,Z1972,Z3447,(R (R (R Z5151 u20 20) u84 84) u106 106)⟩,⟨Z897,(R Z2347 u125 125),Z3782,(R (R Z5506 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5864 u117 117) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1374,(R u62 Z2774 62),Z4627⟩,⟨⟨(R u71 Z333 71),Z7220,(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R Z1787 u36 36) u43 43),(R u62 Z3191 62),(R Z5032 u117 117)⟩,⟨⟨Z677,Z7713,Z677,Z677⟩,(R u71 Z2007 71),Z3545,(R (R Z5178 u20 20) u84 84)⟩,⟨(R u93 Z1051 93),Z2403,Z3859,(R Z5644 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z6783 u28 28) u80 80),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u62 Z1516 62),(R u63 Z2830 63),(R (R (R Z4757 u20 20) u76 76) u84 84)⟩,⟨⟨(R u71 Z367 71),(R Z7299 u80 80),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u108 (R u100 Z1858 100) 108),Z3326,(R (R (R Z5066 u20 20) u84 84) u112 112)⟩,⟨(R u7 Z725 7),Z2083,Z3661,(R Z5265 u120 120)⟩,⟨Z1112,(R u57 Z2512 57),Z3881,(R Z5740 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6915,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R Z1631 u28 28) u64 64),Z2890,(R (R (R Z4865 u76 76) u106 106) u120 120)⟩,⟨⟨(R Z465 u26 26),(R Z7418 u80 80),(R Z465 u26 26),(R Z465 u26 26)⟩,Z1924,Z3385,(R (R (R Z5120 u20 20) u84 84) u112 112)⟩,⟨Z780,(R u108 (R u107 Z2224 107) 108),Z3735,(R Z5303 u117 117)⟩,⟨(R u7 Z1145 7),(R Z2611 u122 122),(R (R Z4052 u20 20) u84 84),(R (R Z5776 u106 106) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5784 u106 106) u117 117) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1161 71),Z2634,(R (R Z4145 u20 20) u84 84)⟩,⟨⟨Z270,Z6985,Z270,Z270⟩,Z1650,(R Z2900 u64 64),(R (R Z4895 u76 76) u120 120)⟩,⟨⟨(R Z515 u43 43),(R (R Z7448 u28 28) u80 80),(R Z515 u43 43),(R Z515 u43 43)⟩,Z1936,Z3415,(R (R (R Z5125 u20 20) u84 84) u124 124)⟩,⟨(R u65 Z843 65),(R Z2316 u61 61),Z3754,(R Z5441 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5840 u112 112) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1233 u84 84) u120 120),Z2668,(R Z4330 u106 106)⟩,⟨⟨(R u71 Z319 71),(R Z7079 u80 80),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u65 Z1704 65),(R u63 (R u57 Z3019 57) 63),(R Z4933 u117 117)⟩,⟨⟨Z632,(R Z7589 u28 28),Z632,Z632⟩,Z1977,Z3472,(R (R (R Z5165 u20 20) u84 84) u112 112)⟩,⟨(R Z913 u84 84),(R u62 Z2360 62),Z3805,(R Z5611 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6737,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1390 u89 89),(R u62 Z2786 62),(R Z4683 u120 120)⟩,⟨⟨(R u7 Z338 7),(R Z7255 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u100 Z1794 100),(R u126 Z3202 126),(R Z5043 u117 117)⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z7807,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,(R u71 Z2019 71),Z3616,(R (R (R Z5184 u20 20) u84 84) u120 120)⟩,⟨Z1078,(R Z2423 u43 43),Z3864,(R Z5711 u106 106)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z6791 u80 80),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,(R u63 Z1571 63),(R u63 Z2842 63),(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨(R u1 Z392 1),(R Z7306 u80 80),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u100 Z1867 100),Z3351,(R (R (R Z5071 u20 20) u84 84) u124 124)⟩,⟨(R u71 Z751 71),(R u121 (R u107 Z2125 107) 121),Z3690,(R (R Z5274 u106 106) u120 120)⟩,⟨(R Z1124 u94 94),(R u121 Z2547 121),Z3886,(R (R Z5750 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5820 u112 112) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u71 Z1169 71),Z2645,(R (R (R Z4162 u20 20) u84 84) u112 112)⟩,⟨⟨Z289,Z7020,Z289,Z289⟩,Z1659,(R u57 Z2940 57),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z547,(R Z7461 u80 80),Z547,Z547⟩,Z1951,Z3425,(R (R Z5142 u20 20) u84 84)⟩,⟨(R u65 Z856 65),Z2325,Z3760,Z5482⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5853 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z4540 u117 117)⟩,⟨⟨(R u71 Z325 71),(R Z7189 u80 80),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u100 Z1739 100),(R u63 (R u57 Z3031 57) 63),(R Z5009 u120 120)⟩,⟨⟨Z647,(R Z7594 u28 28),Z647,Z647⟩,(R u7 Z1987 7),Z3500,(R (R (R Z5169 u20 20) u84 84) u120 120)⟩,⟨Z943,(R u62 Z2367 62),Z3826,(R Z5628 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6753,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1445 u76 76) u84 84) u124 124),(R u62 Z2792 62),(R (R Z4711 u117 117) u120 120)⟩,⟨⟨(R u7 Z342 7),Z7270,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u100 Z1848 100),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5052 u117 117) u124 124)⟩,⟨(R u7 Z710 7),Z2050,Z3633,(R (R (R (R Z5190 u20 20) u84 84) u120 120) u124 124)⟩,⟨Z1088,Z2463,Z3874,(R Z5725 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6841 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u93 Z1582 93),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z4774 u76 76) u106 106)⟩,⟨⟨(R u65 Z422 65),(R Z7404 u80 80),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1894,Z3359,(R (R Z5096 u20 20) u84 84)⟩,⟨Z770,(R Z2159 u44 44),Z3707,(R Z5289 u120 120)⟩,⟨Z1129,Z2581,(R Z3967 u124 124),(R (R Z5765 u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5825 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1175 71),Z2660,(R (R (R Z4174 u20 20) u84 84) u117 117)⟩,⟨⟨Z294,(R Z7043 u28 28),Z294,Z294⟩,(R u1 Z1674 1),(R u121 Z2955 121),(R (R (R Z4911 u20 20) u84 84) u106 106)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z7472 u80 80),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1960,Z3441,(R (R (R Z5146 u20 20) u84 84) u124 124)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z2344 u125 125),Z3776,(R Z5497 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5858 u117 117) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1363 u28 28),(R Z2744 u61 61),(R (R Z4576 u106 106) u117 117)⟩,⟨⟨(R u71 Z329 71),(R Z7200 u80 80),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u100 Z1751 100),(R (R Z3092 u44 44) u64 64),(R (R Z5018 u106 106) u120 120)⟩,⟨⟨Z663,(R Z7650 u28 28),Z663,Z663⟩,(R u7 Z1995 7),Z3519,(R (R (R (R Z5174 u20 20) u84 84) u112 112) u117 117)⟩,⟨(R Z966 u84 84),(R u126 Z2394 126),Z3837,(R Z5639 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6761,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2825,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨(R u71 Z363 71),Z7286,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u108 (R u100 Z1853 100) 108),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R Z5062 u20 20) u84 84)⟩,⟨(R u7 Z719 7),(R u100 Z2057 100),Z3647,(R Z5261 u112 112)⟩,⟨Z1105,(R (R Z2480 u44 44) u64 64),Z3878,(R (R Z5736 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6909,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1606,Z2884,(R (R Z4834 u76 76) u117 117)⟩,⟨⟨Z440,(R (R Z7413 u28 28) u80 80),Z440,Z440⟩,(R Z1920 u117 117),Z3380,(R (R (R Z5100 u20 20) u84 84) u124 124)⟩,⟨Z777,(R u108 (R u107 Z2220 107) 108),Z3713,(R Z5299 u117 117)⟩,⟨(R u7 Z1139 7),(R Z2607 u122 122),(R Z4030 u76 76),(R (R (R Z5771 u106 106) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5832 u117 117) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1205 u20 20),Z2664,(R (R (R Z4179 u20 20) u84 84) u120 120)⟩,⟨⟨(R u7 Z305 7),(R Z7073 u80 80),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u65 Z1698 65),(R u62 (R u57 Z2966 57) 62),(R (R Z4916 u20 20) u84 84)⟩,⟨⟨Z621,(R Z7491 u28 28),Z621,Z621⟩,Z1973,Z3452,(R (R (R Z5152 u20 20) u84 84) u106 106)⟩,⟨(R u90 Z899 90),(R u62 Z2351 62),Z3784,(R Z5604 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5866 u120 120) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1375,(R u62 Z2777 62),Z4630⟩,⟨⟨Z334,Z7246,Z334,Z334⟩,(R Z1788 u36 36),(R u62 Z3192 62),(R Z5033 u120 120)⟩,⟨⟨Z678,(R Z7734 u28 28),Z678,Z678⟩,(R u71 Z2010 71),Z3572,(R (R (R Z5179 u20 20) u84 84) u117 117)⟩,⟨(R u93 Z1054 93),(R u63 Z2404 63),Z3860,(R (R Z5648 u117 117) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z6785 u80 80),Z141,Z141⟩,(R u62 Z1520 62),(R u63 Z2834 63),(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106)⟩,⟨⟨(R u71 Z370 71),(R Z7301 u80 80),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u108 (R u100 Z1859 100) 108),Z3328,(R (R Z5067 u20 20) u84 84)⟩,⟨(R u71 Z742 71),(R u57 Z2089 57),Z3663,(R Z5266 u124 124)⟩,⟨Z1114,(R u57 Z2518 57),Z3882,(R Z5743 u117 117)⟩⟩,⟨⟨⟨Z247,Z6925,Z247,Z247⟩,(R (R Z1632 u28 28) u64 64),Z2891,(R (R Z4881 u76 76) u124 124)⟩,⟨⟨(R u90 Z472 90),(R Z7421 u80 80),(R u90 Z472 90),(R u90 Z472 90)⟩,Z1925,Z3386,(R (R Z5121 u20 20) u84 84)⟩,⟨Z811,(R u108 (R u107 Z2225 107) 108),Z3737,(R Z5304 u120 120)⟩,⟨(R u7 Z1146 7),(R Z2612 u122 122),(R Z4111 u120 120),(R (R Z5777 u106 106) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5786 u106 106) u120 120) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1163 71),Z2635,(R (R (R Z4150 u20 20) u84 84) u106 106)⟩,⟨⟨Z271,(R Z6999 u28 28),Z271,Z271⟩,(R (R Z1653 u80 80) u94 94),(R Z2904 u64 64),(R (R (R Z4898 u76 76) u117 117) u120 120)⟩,⟨⟨(R Z519 u43 43),(R (R Z7450 u28 28) u80 80),(R Z519 u43 43),(R Z519 u43 43)⟩,Z1937,Z3417,(R (R (R Z5138 u20 20) u84 84) u106 106)⟩,⟨(R u65 Z847 65),(R Z2318 u61 61),Z3756,(R Z5462 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5841 u112 112) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u90 Z1328 90),Z2671,Z4338⟩,⟨⟨(R u71 Z320 71),(R Z7080 u80 80),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1712,(R u57 Z3020 57),(R Z4987 u117 117)⟩,⟨⟨(R u93 Z635 93),(R Z7590 u28 28),(R u93 Z635 93),(R u93 Z635 93)⟩,(R u7 Z1981 7),Z3488,(R (R Z5166 u20 20) u84 84)⟩,⟨(R Z938 u20 20),(R u62 Z2362 62),Z3806,(R (R Z5613 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6738 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1391 u89 89),(R u62 Z2787 62),(R Z4698 u120 120)⟩,⟨⟨(R u7 Z339 7),(R Z7256 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u107 (R u100 Z1799 100) 107),(R u126 Z3207 126),(R Z5044 u120 120)⟩,⟨⟨(R Z703 u94 94),Z7818,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u71 Z2023 71),Z3618,(R (R (R Z5185 u20 20) u84 84) u124 124)⟩,⟨Z1079,(R u107 Z2438 107),Z3866,(R (R Z5713 u106 106) u117 117)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z6792 u80 80),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,(R u63 Z1572 63),(R u63 Z2843 63),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117)⟩,⟨⟨(R u1 Z398 1),(R Z7322 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1871,Z3352,(R (R Z5089 u20 20) u84 84)⟩,⟨Z762,(R u121 Z2126 121),Z3691,Z5286⟩,⟨(R Z1126 u94 94),(R u121 Z2548 121),(R Z3895 u76 76),(R (R Z5761 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5821 u112 112) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1171 71),Z2652,(R (R Z4165 u20 20) u84 84)⟩,⟨⟨Z291,Z7022,Z291,Z291⟩,(R u1 Z1663 1),(R u57 Z2945 57),(R (R Z4906 u20 20) u84 84)⟩,⟨⟨Z548,(R Z7463 u80 80),Z548,Z548⟩,Z1954,Z3427,(R (R Z5143 u20 20) u84 84)⟩,⟨(R Z859 u89 89),Z2330,Z3762,(R Z5486 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5854 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1341,(R Z2740 u61 61),(R Z4570 u106 106)⟩,⟨⟨(R u71 Z326 71),(R (R Z7192 u28 28) u80 80),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u100 Z1741 100),(R u121 (R u107 Z3058 107) 121),(R Z5010 u124 124)⟩,⟨⟨Z652,(R Z7595 u28 28),Z652,Z652⟩,(R u7 Z1990 7),Z3501,(R (R (R Z5170 u20 20) u84 84) u124 124)⟩,⟨Z954,(R u62 Z2368 62),Z3827,(R Z5629 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6754 u28 28),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u93 Z1487 93),(R u126 Z2815 126),(R (R Z4724 u120 120) u124 124)⟩,⟨⟨(R u7 Z343 7),Z7276,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u108 (R u100 Z1849 100) 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5054 u120 120) u124 124)⟩,⟨(R u7 Z713 7),(R Z2052 u36 36),Z3642,(R Z5220 u124 124)⟩,⟨Z1098,(R (R Z2475 u44 44) u64 64),Z3875,(R Z5732 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6845 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u93 Z1590 93),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z4780 u76 76) u117 117)⟩,⟨⟨(R u65 Z424 65),(R Z7406 u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1899,Z3372,(R (R Z5097 u20 20) u84 84)⟩,⟨Z771,Z2161,Z3708,(R Z5290 u124 124)⟩,⟨(R u7 Z1132 7),Z2582,(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R Z5766 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5826 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1182,Z2661,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩,⟨⟨Z295,Z7050,Z295,Z295⟩,(R u65 Z1692 65),(R u121 Z2956 121),(R (R Z4913 u20 20) u84 84)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z7474 u80 80),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1965,Z3443,(R (R (R Z5149 u20 20) u84 84) u106 106)⟩,⟨(R (R Z890 u20 20) u26 26),(R Z2345 u125 125),Z3778,(R (R Z5503 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5860 u120 120) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1372,(R Z2745 u61 61),(R (R Z4582 u106 106) u124 124)⟩,⟨⟨(R u71 Z330 71),(R Z7201 u80 80),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u100 Z1754 100),(R (R Z3093 u28 28) u64 64),Z5030⟩,⟨⟨Z675,(R Z7651 u28 28),Z675,Z675⟩,(R u7 Z1996 7),Z3528,(R (R (R (R Z5175 u20 20) u84 84) u112 112) u120 120)⟩,⟨Z1023,(R (R Z2396 u106 106) u112 112),Z3854,(R Z5640 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6762,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2826,(R (R (R Z4753 u20 20) u76 76) u84 84)⟩,⟨⟨(R u71 Z364 71),Z7292,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u108 (R u100 Z1855 100) 108),Z3318,(R (R (R Z5063 u20 20) u84 84) u106 106)⟩,⟨(R u7 Z720 7),(R u100 Z2069 100),Z3649,Z5262⟩,⟨Z1108,Z2507,Z3879,Z5738⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6911,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R Z1628 u28 28) u64 64),Z2885,(R (R Z4857 u76 76) u124 124)⟩,⟨⟨Z453,(R Z7415 u80 80),Z453,Z453⟩,(R Z1921 u117 117),Z3382,(R (R Z5116 u20 20) u84 84)⟩,⟨Z778,(R u108 (R u107 Z2221 107) 108),Z3715,(R Z5300 u120 120)⟩,⟨(R u7 Z1141 7),(R Z2608 u122 122),(R (R Z4042 u76 76) u124 124),(R (R (R Z5772 u106 106) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5833 u117 117) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1207 u20 20),Z2665,(R (R (R Z4182 u20 20) u84 84) u124 124)⟩,⟨⟨(R u7 Z314 7),(R Z7074 u80 80),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u65 Z1700 65),(R u62 (R u57 Z2970 57) 62),(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨(R u93 Z628 93),(R Z7568 u28 28),(R u93 Z628 93),(R u93 Z628 93)⟩,Z1974,Z3456,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117)⟩,⟨(R u90 Z907 90),(R u62 Z2354 62),Z3789,(R Z5605 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5869 u117 117) u120 120) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1386,(R u62 Z2780 62),(R Z4638 u120 120)⟩,⟨⟨(R u7 Z335 7),(R Z7248 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1789 u36 36) u43 43),(R u62 Z3193 62),(R Z5036 u112 112)⟩,⟨⟨Z683,(R Z7741 u28 28),Z683,Z683⟩,(R u71 Z2013 71),Z3603,(R (R (R Z5180 u20 20) u84 84) u120 120)⟩,⟨(R Z1072 u117 117),(R u63 Z2409 63),Z3861,(R (R Z5650 u120 120) u124 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z6786 u80 80),(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R Z1521 u26 26) u29 29),(R u63 Z2836 63),(R (R (R Z4760 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z386 u80 80),(R Z7302 u80 80),(R Z386 u80 80),(R Z386 u80 80)⟩,(R u108 (R u100 Z1861 100) 108),Z3335,(R (R Z5068 u20 20) u84 84)⟩,⟨(R u71 Z745 71),(R u57 Z2100 57),Z3670,(R Z5269 u106 106)⟩,⟨Z1115,(R u121 Z2535 121),Z3883,(R Z5744 u120 120)⟩⟩,⟨⟨⟨Z267,(R Z6933 u80 80),Z267,Z267⟩,Z1637,Z2894,(R (R (R Z4885 u76 76) u112 112) u117 117)⟩,⟨⟨(R u90 Z483 90),(R (R Z7444 u28 28) u80 80),(R u90 Z483 90),(R u90 Z483 90)⟩,Z1928,Z3388,(R (R Z5122 u20 20) u84 84)⟩,⟨(R u1 Z814 1),(R u107 Z2241 107),Z3738,(R (R Z5307 u117 117) u120 120)⟩,⟨(R u7 Z1148 7),Z2613,(R (R Z4121 u20 20) u84 84),(R (R Z5779 u106 106) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17037 ok17037)
