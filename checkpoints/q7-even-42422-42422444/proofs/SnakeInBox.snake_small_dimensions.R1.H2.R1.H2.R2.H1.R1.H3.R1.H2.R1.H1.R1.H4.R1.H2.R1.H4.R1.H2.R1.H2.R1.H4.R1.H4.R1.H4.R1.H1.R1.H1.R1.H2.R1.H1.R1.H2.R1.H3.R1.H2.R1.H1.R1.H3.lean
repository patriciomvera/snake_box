import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s33667 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162479) (lf 57349) (lf 57349)) (node (lf 1333122667527872548) (lf 1053954470104891416) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 8634058123378647646346) (lf 8633941017687197483062) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9224435015574619766954) (lf 1130525566756962392) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 112710479126669) (lf 116558702215179) (lf 112710479126669) (lf 112710479126669)) (node (lf 11215908654132681310224) (lf 126454307012666) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 102762974726248130400632852) (lf 1053962166686400570) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 101165136936982) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 128652189450298) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 1053942375476805672) (lf 4362575917) (lf 4362575917)) (node (lf 52232909840411) (lf 8486457149184428113996) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 972881980096708670) (lf 3211543) (lf 3211543))) (node (node (lf 14966579351) (lf 136349911810072) (lf 14966579351) (lf 14966579351)) (node (lf 117111747322053) (lf 900814488306401324) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 1130496975025029142) (lf 1876069) (lf 1876069)) (lf 3178821))) (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 1117012562409111576) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097464516) (lf 8486457137089800208438) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906676941) (lf 666609717644263436) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302673) (lf 3892641803) (lf 1302673) (lf 1302673)) (node (lf 12416606373) (lf 1026930676673052744) (lf 12416606373) (lf 12416606373)) (node (lf 65426780905495) (lf 7896125303430559924288) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693419988264583272) (lf 828759099465662500) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 963870386419851410) (lf 963880277192015879) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1581121) (lf 1026926274868150312) (lf 1581121) (lf 1581121)) (node (lf 6241869909) (lf 8043744303011894837332) (lf 6241869909) (lf 6241869909)) (lf 3326241)) (node (node (lf 864779649745649808) (lf 918828887084204056) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1630279) (lf 8633941012189639344172) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 1130514567479771162) (lf 57731273252903) (lf 57731273252903)) (lf 3490125))) (node (node (node (lf 1613957) (lf 3473791) (lf 1613957) (lf 1613957)) (node (lf 1062946280693907620) (lf 126454307012648) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449862223) (lf 918839882200645690) (lf 7449862223) (lf 7449862223)) (node (lf 1949932) (lf 7231889365801174908940) (lf 1949932) (lf 1949932))) (node (node (lf 5436219409) (lf 918828887084204043) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 1117009266290393172) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076770979996205891734) (lf 8412697187890150195264) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056413) (lf 972878685722574886) (lf 2056413) (lf 2056413))) (node (node (lf 981871590655615114) (lf 1117009263874179083) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1597507) (lf 1053954470104891432) (lf 1597507) (lf 1597507)) (node (lf 6376087631) (lf 8634058128869695373398) (lf 6376087631) (lf 6376087631)) (lf 3309867)) (node (node (lf 1351717) (lf 1053942375476805656) (lf 1351717) (lf 1351717)) (node (lf 1035945575865450695) (lf 8412670155297269645356) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1108016365720617126) (lf 137999715794980) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3490135))) (node (node (node (lf 1138699) (lf 128652189450264) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 864791194482769974) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 954875276826345530) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 6272631656766815633428) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 1026920777309929483) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 94561892663336) (lf 16711622839) (lf 16711622839)) (node (lf 119311441764553) (lf 7896161336625625464904) (lf 119311441764553) (lf 119311441764553)) (node (lf 3383707) (lf 855777393057972266) (lf 3383707) (lf 3383707))) (node (node (lf 4228128799) (lf 1117019160754192486) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021443) (lf 1035953265466703912) (lf 55531042021443) (lf 55531042021443)) (node (lf 14899937440) (lf 138001460928574) (lf 14899937440) (lf 14899937440)) (lf 3522871)) (node (node (lf 88859811084653856798556166) (lf 981890277923356696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979623499) (lf 9150638997438796218412) (lf 58829979623499) (lf 58829979623499)) (node (lf 59930564976683) (lf 138003206307928) (lf 59930564976683) (lf 59930564976683)) (lf 3391845)))) (node (node (node (node (lf 548871) (lf 3482023) (lf 548871) (lf 548871)) (node (lf 90068884478223274941366282) (lf 1026937269984591896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 7896107283534492270646) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742797) (lf 6051198665889813790732) (lf 7315742797) (lf 7315742797))) (node (node (lf 112711552966797) (lf 119857237147659) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460909) (lf 918839887569453120) (lf 12953460909) (lf 12953460909)) (node (lf 121510330671253) (lf 1117018059967332410) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798679) (lf 6272631660065350516762) (lf 7986798679) (lf 7986798679))) (node (node (lf 47830836387863) (lf 954868679756480523) (lf 47830836387863) (lf 47830836387863)) (node (lf 35738356211759) (lf 112155286781992) (lf 35738356211759) (lf 35738356211759)) (node (lf 12765570287405265141786) (lf 8634040108973627719756) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326231)) (node (node (lf 35736342700049) (lf 105557411561496) (lf 35736342700049) (lf 35736342700049)) (node (lf 117111478853765) (lf 981879282807029804) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678058756990325784612) (lf 1130514567211335702) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3162439))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 1117019159478976536) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 8412679167994082541622) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960551) (lf 7453160222693544607756) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433739) (lf 125351036780555) (lf 1433739) (lf 1433739)) (node (lf 101167016476820) (lf 954875281658249292) (lf 101167016476820) (lf 101167016476820)) (node (lf 122610110881991) (lf 8633995066380284166208) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712122552) (lf 101166076461092) (lf 16712122552) (lf 16712122552))) (node (node (lf 48930482233365) (lf 1035937872303685643) (lf 48930482233365) (lf 48930482233365)) (node (lf 1441187619047702560) (lf 918844280247222312) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1810651) (lf 9150548947436481200212) (lf 1810651) (lf 1810651)) (lf 3227943)) (node (node (lf 2886000675) (lf 1026915279751708696) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 7896107278036934131756) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214755541699262988326) (lf 137999044902938) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3260753))) (node (node (node (lf 11074183301) (lf 10470121496) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 94568469446700) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 1026926274868150330) (lf 14966972615) (lf 14966972615)) (node (lf 1933488) (lf 792710507210866700) (lf 1933488) (lf 1933488))) (node (node (lf 1319057) (lf 981879282806915083) (lf 1319057) (lf 1319057)) (node (lf 100617327796375) (lf 1117010365802020950) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603593) (lf 8486529200181396406336) (lf 48934106603593) (lf 48934106603593)) (node (lf 7449862207) (lf 7969849215037097885734) (lf 7449862207) (lf 7449862207))) (node (node (lf 88521223397517) (lf 1117010363385823243) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 1026937269984591912) (lf 13356277955) (lf 13356277955)) (node (lf 14967070927) (lf 9150639020528540401750) (lf 14967070927) (lf 14967070927)) (lf 3457325)) (node (node (lf 11611185315) (lf 112155286781976) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852103) (lf 8043744281021662281772) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273498665) (lf 1130514568285077542) (lf 57731273498665) (lf 57731273498665)) (lf 3440987))) (node (node (node (lf 614411) (lf 94568469331979) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 963870386285101110) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 1117004865827602490) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 7453367392674450538516) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 105562444922938) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638710399019) (lf 1026915279751708712) (lf 34638710399019) (lf 34638710399019)) (node (lf 136903762043081) (lf 8412679177889687191624) (lf 136903762043081) (lf 136903762043081)) (node (lf 3260685) (lf 855785096081817648) (lf 3260685) (lf 3260685))) (node (node (lf 6375596059) (lf 10469310488) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 1117019159478976552) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 1130491476795719692) (lf 7181475939) (lf 7181475939)) (lf 3473723)) (node (node (lf 127005875364007) (lf 918844280247222296) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 954863182198292534) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164705535475754) (lf 138001460625470) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3539301)))) (node (node (node (node (lf 286739) (lf 3473779) (lf 286739) (lf 286739)) (node (lf 129204227498147) (lf 981902372551442456) (lf 129204227498147) (lf 129204227498147)) (node (lf 51132727140421) (lf 9150485880549023481910) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315497005) (lf 828743704692031500) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046286980775231620) (lf 126454307012619) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 1026926278626541632) (lf 1466419) (lf 1466419)) (node (lf 990909030104334484) (lf 7822320312737077985344) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130775) (lf 828753601236353050) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546408279848181766) (lf 1035933476740448320) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115691372719) (lf 126450682773544) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245066907) (lf 8634058123372137234508) (lf 122610245066907) (lf 122610245066907)) (lf 3195163)) (node (node (lf 10625612834976808763408) (lf 125351036780568) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125907840311429) (lf 1116987273641410604) (lf 125907840311429) (lf 125907840311429)) (node (lf 129757741859012) (lf 1130491477735243802) (lf 129757741859012) (lf 129757741859012)) (lf 3293511))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238059478307602444) (lf 10469457960) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465223) (lf 8486484158687564480566) (lf 5436465223) (lf 5436465223)) (node (lf 16040943847) (lf 7010456379322219577356) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695919) (lf 128649974317063) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 1035940074951065676) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 8412670166292385923136) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056411) (lf 7010528451209908797478) (lf 2056411) (lf 2056411))) (node (node (lf 50031738740763) (lf 1035940071326973963) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389089) (lf 1026930672914726952) (lf 106115691389089) (lf 106115691389089)) (node (lf 1810645) (lf 9150566961834990714964) (lf 1810645) (lf 1810645)) (lf 3375401)) (node (node (lf 11476967587) (lf 100059450884120) (lf 11476967587) (lf 11476967587)) (node (lf 118211393167559) (lf 7822338316140471222316) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805726941383) (lf 1130496975696117792) (lf 135805726941383) (lf 135805726941383)) (lf 3391829))) (node (node (node (lf 319495) (lf 105557411430407) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 954857689472204844) (lf 7449485359) (lf 7449485359)) (node (lf 12396576851988690042896) (lf 918844280247222330) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958515) (lf 855760901994168332) (lf 958515) (lf 958515))) (node (node (lf 1543675923) (lf 1116987273641295883) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 1117012564825276506) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106505241) (lf 9150620994035402981440) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 7010555475006696325162) (lf 3187075) (lf 3187075))) (node (node (lf 720662262378037388) (lf 1117012562409111563) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624729795) (lf 981902372551442472) (lf 13624729795) (lf 13624729795)) (node (lf 122610245099679) (lf 8634112174264247173210) (lf 122610245099679) (lf 122610245099679)) (lf 3260721)) (node (node (lf 15369347237) (lf 125351036928024) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874309) (lf 8412697176895033917484) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 1130512369530224682) (lf 66527500738633) (lf 66527500738633)) (lf 3195229))) (node (node (node (lf 1663115) (lf 10469457931) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 1116992773615976502) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 1035944469373550650) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 6051225692985136201750) (lf 1728691) (lf 1728691))) (node (node (lf 10537312403) (lf 117653516009483) (lf 10537312403) (lf 10537312403)) (node (lf 34638576050203) (lf 100059450884136) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885001) (lf 9150566955237920948296) (lf 16711885001) (lf 16711885001)) (node (lf 3244303) (lf 972881985465417790) (lf 3244303) (lf 3244303))) (node (node (lf 10805829787) (lf 105563585773592) (lf 10805829787) (lf 10805829787)) (node (lf 97926681079912863791333380) (lf 7379517379178834346028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 137998105182220) (lf 15369789635) (lf 15369789635)) (lf 3277119)) (node (node (lf 126456052433063) (lf 1026930672914726936) (lf 126456052433063) (lf 126456052433063)) (node (lf 120410282221763) (lf 1053942375476838454) (lf 120410282221763) (lf 120410282221763)) (node (lf 130307900137643) (lf 1130534361105285182) (lf 130307900137643) (lf 130307900137643)) (lf 3228009)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 1053936882281627786) (lf 1117010363385823256) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 51132458639373) (lf 9150503894947532996662) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726061) (lf 7453151215494289850380) (lf 15906726061) (lf 15906726061))) (node (node (lf 647199) (lf 136349911810059) (lf 647199) (lf 647199)) (node (lf 1466531) (lf 918844285615964232) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 8486403099391829803072) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577650871) (lf 828753601639006240) (lf 16577650871) (lf 16577650871))) (node (node (lf 100066162565266) (lf 1116998270033264704) (lf 100066162565266) (lf 100066162565266)) (node (lf 105565935550622) (lf 918839882200645672) (lf 105565935550622) (lf 105565935550622)) (node (lf 9224371956933029609626) (lf 9150611993433217990732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326235)) (node (node (lf 106113677893777) (lf 819749693805658136) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412634141899923931268) (lf 7896071249239915102252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 129757741613220) (lf 1130500273828397082) (lf 129757741613220) (lf 129757741613220)) (lf 3342667))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 116558702215208) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989323) (lf 9150611981338590085174) (lf 6375989323) (lf 6375989323)) (node (lf 16040911023) (lf 7231871351402665394188) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 136348770959400) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503480342) (lf 981901277469032532) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804116066455) (lf 8043744292016778559552) (lf 135804116066455) (lf 135804116066455)) (node (lf 892989) (lf 882806693175001126) (lf 892989) (lf 892989))) (node (node (lf 120407194837147) (lf 1026937269984591883) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115624272048) (lf 954875276826345512) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832803997) (lf 9150621005030519259220) (lf 14832803997) (lf 14832803997)) (lf 3522857)) (node (node (lf 12013854883) (lf 954863182198259736) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 8486421102795223040044) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108016365720846534) (lf 137999447359520) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3539285))) (node (node (node (lf 13422952580) (lf 125353654517784) (lf 13422952580) (lf 13422952580)) (node (lf 4228243495) (lf 1035922482765021228) (lf 4228243495) (lf 4228243495)) (node (lf 1513254010118275088) (lf 1026930672914726970) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 811091) (lf 7969903243938975268876) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 864791193341919286) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 1053968767111741542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865689) (lf 8043699260418551283784) (lf 66526426865689) (lf 66526426865689)) (node (lf 3350935) (lf 909828291207708714) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489035404) (lf 1117018059967332363) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235375299) (lf 1026940568519524392) (lf 15235375299) (lf 15235375299)) (node (lf 14832836769) (lf 9150639028225121796196) (lf 14832836769) (lf 14832836769)) (lf 3408183)) (node (node (lf 1368103) (lf 900825483422728216) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 8486529189186280128556) (lf 14564270279) (lf 14564270279)) (node (lf 13282196222757368004680) (lf 138000118644778) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3318163))) (node (node (node (lf 81000834017446539126980612) (lf 109961632899144) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416572945) (lf 116558702215226) (lf 35737416572945) (lf 35737416572945)) (node (lf 51132995625029) (lf 1026938369496236090) (lf 51132995625029) (lf 51132995625029)) (node (lf 958549) (lf 747680008495218710) (lf 958549) (lf 958549))) (node (node (lf 117108525670533) (lf 125351036928011) (lf 117108525670533) (lf 117108525670533)) (node (lf 11584834534455803985946) (lf 954863182198259752) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 52233044189211) (lf 9150620998433449492552) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195157) (lf 1071965575314260038) (lf 3195157) (lf 3195157))) (node (node (lf 10671579287) (lf 117658213859352) (lf 10671579287) (lf 10671579287)) (node (lf 125907571876035) (lf 8412535047308448284716) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 138001058529300) (lf 15504007331) (lf 15504007331)) (lf 3408193)) (node (node (lf 57727649128487) (lf 954875276826345496) (lf 57727649128487) (lf 57727649128487)) (node (lf 129207314768067) (lf 7822284278442500816950) (lf 129207314768067) (lf 129207314768067)) (node (lf 129207851638955) (lf 138002265931850) (lf 129207851638955) (lf 129207851638955)) (lf 3391851))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 1117004865827602456) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 9150449851752004452406) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444022773874507946) (lf 5534689831825006821388) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 95118293049477) (lf 116558702665812) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702701) (lf 128653330300986) (lf 11879702701) (lf 11879702701)) (node (lf 102762974708232082422267924) (lf 1117012562409111610) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974951) (lf 972859989864153110) (lf 974951) (lf 974951))) (node (node (lf 30238247673875) (lf 136347495383051) (lf 30238247673875) (lf 30238247673875)) (node (lf 1564735) (lf 1116992771199516712) (lf 1564735) (lf 1564735)) (node (lf 12765570287955625001034) (lf 8634031101774372962380) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3227927) (lf 972888577166475338) (lf 3227927) (lf 3227927))) (node (node (lf 14966841503) (lf 94560953106456) (lf 14966841503) (lf 14966841503)) (node (lf 125907840344261) (lf 918828887084318764) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139018789) (lf 138001058545686) (lf 57731139018789) (lf 57731139018789)) (lf 3195205))) (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 1035953265466703896) (lf 24741897609229) (lf 24741897609229)) (node (lf 990904631520952460) (lf 8634031089679745056822) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906676909) (lf 8781316788803793485836) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433745) (lf 116553870016523) (lf 1433745) (lf 1433745)) (node (lf 12416491669) (lf 1035937875927810120) (lf 12416491669) (lf 12416491669)) (node (lf 103367511432038939215151126) (lf 8043699256020504772672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693419988264583256) (lf 7010555471708161441828) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 18143619768341) (lf 963880280748900424) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356162593) (lf 1035933474257109032) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241869901) (lf 8412679184486756958292) (lf 6241869901) (lf 6241869901)) (lf 3227941)) (node (node (lf 1335331) (lf 954857684640038936) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 9150449846254446313516) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 137999044706330) (lf 61029808136231) (lf 61029808136231)) (lf 3178833))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907596) (lf 128653330300968) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893198023) (lf 954868679756480570) (lf 13893198023) (lf 13893198023)) (node (lf 15973843120) (lf 7969759128750899150860) (lf 15973843120) (lf 15973843120))) (node (node (lf 1187981) (lf 918828891312324652) (lf 1187981) (lf 1187981)) (node (lf 101717107859607) (lf 981902376980660310) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 8486484164185122619456) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1941725) (lf 999900283486847014) (lf 1941725) (lf 1941725))) (node (node (lf 981870491076804746) (lf 1117009265149542484) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4765294659) (lf 1117004865827602472) (lf 4765294659) (lf 4765294659)) (node (lf 6376087583) (lf 8634103164865969160278) (lf 6376087583) (lf 6376087583)) (lf 3326251)) (node (node (lf 55528088969251) (lf 1116992771199516696) (lf 55528088969251) (lf 55528088969251)) (node (lf 1035945575865442498) (lf 8486457131592242069548) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9076870067985174806694) (lf 1130496976098770982) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342681))) (node (node (node (lf 106507) (lf 136348770959384) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 900819991501799478) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 981896874993221690) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 6493992585651732906004) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 1026920779927552054) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184567) (lf 900814488306286632) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762043093) (lf 8412670170690432434248) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178765) (lf 8781505956480817807402) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 1117021358502264839) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 1053967664244621352) (lf 46734412161093) (lf 46734412161093)) (node (lf 14765719712) (lf 666609718516678668) (lf 14765719712) (lf 14765719712)) (lf 3359035)) (node (node (lf 88859811120685952419553286) (lf 1026926274868150296) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99739700883462732043010058) (lf 864791188308705334) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 16845832296) (lf 61030076604459) (lf 61030076604459)) (lf 3424613)))) (node (node (node (node (lf 155659) (lf 3359091) (lf 155659) (lf 155659)) (node (lf 90068884532267570048622602) (lf 1035944469373550616) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 51132458688581) (lf 8043681236124437119030) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742765) (lf 6124985642184786214924) (lf 7315742765) (lf 7315742765))) (node (node (lf 6346382602072256233604) (lf 119857237549146) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686289) (lf 954868684588482624) (lf 11879686289) (lf 11879686289)) (node (lf 990910679573217476) (lf 1117019159478976570) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986798647) (lf 6493992588950267789338) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447000599) (lf 954868683447631936) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362592311) (lf 116553870164008) (lf 4362592311) (lf 4362592311)) (node (lf 122610379350219) (lf 9150548943038434689100) (lf 122610379350219) (lf 122610379350219)) (lf 3490073)) (node (node (lf 10625612834976808763408) (lf 112155286634520) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125907571875973) (lf 1026915279751823404) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076771388835266596) (lf 1130522263792844822) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211591))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 90673421184014633310388236) (lf 1117021358502264856) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1062970472097415308) (lf 8634040096878999814198) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449960527) (lf 6051225687487578062860) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695883) (lf 125353654517800) (lf 1695883) (lf 1695883)) (node (lf 11946721428) (lf 963882480913006668) (lf 11946721428) (lf 11946721428)) (node (lf 122610110881943) (lf 9150503900445091135552) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905708208312) (lf 855774096133701668) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10330573015638421454868) (lf 1117002666804314123) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11806208975238779502624) (lf 954873077803057192) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 14832853205) (lf 8412697198885266473044) (lf 14832853205) (lf 14832853205)) (lf 3260711)) (node (node (lf 3422871587) (lf 1035922479140667416) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768159698950) (lf 8412616112101741101100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 1130534358689366042) (lf 131407143526599) (lf 131407143526599)) (lf 3293521))) (node (node (node (lf 13221666949) (lf 2684551179) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 864785696924631084) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 1035933474257109050) (lf 16040714439) (lf 16040714439)) (node (lf 974965) (lf 882806691430170636) (lf 974965) (lf 974965))) (node (node (lf 1450129) (lf 1026915279751708683) (lf 1450129) (lf 1450129)) (node (lf 105015642742935) (lf 1026940572277702746) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882133) (lf 8634103152771341254720) (lf 66526426882133) (lf 66526426882133)) (node (lf 210014640652382) (lf 855775195645329446) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 86322065875085) (lf 1026940571136852058) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 1035944469373550632) (lf 13624713411) (lf 13624713411)) (node (lf 14967038159) (lf 8486529214475047567450) (lf 14967038159) (lf 14967038159)) (lf 3522861)) (node (node (lf 125905692565667) (lf 116553870163992) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874311) (lf 8412679162496524402732) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755017) (lf 1130525563401519142) (lf 66527500755017) (lf 66527500755017)) (lf 3473755))) (node (node (node (lf 1155211) (lf 94568470110252) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 981884784794615862) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 963886874261880890) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 882786896194338836) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 112155286781963) (lf 1220629) (lf 1220629)) (node (lf 34638710399003) (lf 1035922479140667432) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564368585) (lf 8486466154184659615816) (lf 14564368585) (lf 14564368585)) (node (lf 3326221) (lf 101166881767472) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 94568469331992) (lf 4228112407) (lf 4228112407)) (node (lf 55530505150469) (lf 1117021358502264872) (lf 55530505150469) (lf 55530505150469)) (node (lf 7181492323) (lf 1130496974353940492) (lf 7181492323) (lf 7181492323)) (lf 3506491)) (node (node (lf 100067236438178) (lf 954873077803057176) (lf 100067236438178) (lf 100067236438178)) (node (lf 113813212455107) (lf 963870381587251254) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355938164705535279146) (lf 1130522266477199422) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3359079)))) (node (node (node (node (lf 548883) (lf 3506547) (lf 548883) (lf 548883)) (node (lf 783720904639398026) (lf 1026938369496236056) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928820162629) (lf 7822338321638029361206) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941739) (lf 7010429357724455305228) (lf 1941739) (lf 1941739))) (node (node (lf 385041) (lf 128653330300939) (lf 385041) (lf 385041)) (node (lf 3959873587) (lf 1035933477881299008) (lf 3959873587) (lf 3959873587)) (node (lf 990910679573102740) (lf 7896107289032050409536) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16712130743) (lf 828755800259641370) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279781031942) (lf 1053947873035026443) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691372703) (lf 128649974464552) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245001371) (lf 9150566957436944203852) (lf 122610245001371) (lf 122610245001371)) (lf 3244315)) (node (node (lf 106113677910173) (lf 126450682626072) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377182341) (lf 7379562415175108132908) (lf 125908377182341) (lf 125908377182341)) (node (lf 129757741858980) (lf 1130493676758532122) (lf 129757741858980) (lf 129757741858980)) (lf 3342663))) (node (node (node (lf 2483134469) (lf 3473789) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 105563585773608) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 8634058111277509328950) (lf 6376005711) (lf 6376005711)) (node (lf 16040943823) (lf 7010501415318493364236) (lf 16040943823) (lf 16040943823))) (node (node (lf 927837191354318986) (lf 128649974317067) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11437260579116744491030) (lf 1053954473460580428) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804653068487) (lf 8486457142587358347328) (lf 135804653068487) (lf 135804653068487)) (node (lf 958557) (lf 7453250308979743342630) (lf 958557) (lf 958557))) (node (node (lf 10404224882845061103626) (lf 1053954470104891403) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691323553) (lf 1035937872303685672) (lf 106115691323553) (lf 106115691323553)) (node (lf 1810637) (lf 8486529211176512684116) (lf 1810637) (lf 1810637)) (lf 3408169)) (node (node (lf 12013838499) (lf 864791188308672536) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 7896125292435443646508) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805726941351) (lf 1130507970812559392) (lf 135805726941351) (lf 135805726941351)) (lf 3424597))) (node (node (node (lf 581639) (lf 105562444922904) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 963864888726962220) (lf 3154468903) (lf 3154468903)) (node (lf 12396576851988690042896) (lf 954873077803057210) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974947) (lf 7453367388276404027404) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 1116987274916986924) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 1035953269090599012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882073) (lf 9150639008433912496192) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195139) (lf 792726999885283370) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489084564) (lf 1117012563684425818) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161600707) (lf 1026938369496236072) (lf 14161600707) (lf 14161600707)) (node (lf 1004422578034032798) (lf 9150639022727563657306) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3309873)) (node (node (lf 125905692565637) (lf 126450682773528) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 8486484153190006341676) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500738601) (lf 1130514568553513002) (lf 66527500738601) (lf 66527500738601)) (lf 3211615))) (node (node (node (lf 1155085) (lf 10470121530) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 105563585773626) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1053958868151468090) (lf 14698569875) (lf 14698569875)) (node (lf 1126035161941164210) (lf 6125012669280108625942) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 117108525670547) (lf 119852807700491) (lf 117108525670547) (lf 117108525670547)) (node (lf 32439015923739) (lf 864791188308672552) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117012018962530504) (lf 8486529204579442917448) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3260687) (lf 104465953521726) (lf 3260687) (lf 3260687))) (node (node (lf 10805829783) (lf 109961632350232) (lf 10805829783) (lf 10805829783)) (node (lf 97926681115943860034904068) (lf 7527091331768779194412) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369789603) (lf 1130485979774369812) (lf 15369789603) (lf 15369789603)) (lf 3309887)) (node (node (lf 1035927981531652258) (lf 1035937872303685656) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129206375243971) (lf 1116992771199549494) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 1130514570432561222) (lf 131407411962059) (lf 131407411962059)) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 1053937981793255562) (lf 1026940568519524376) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928551661581) (lf 7896161326730020814902) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941733) (lf 666609716033650700) (lf 1941733) (lf 1941733))) (node (node (lf 647215) (lf 136349911965816) (lf 647215) (lf 647215)) (node (lf 1466515) (lf 954873082634993736) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 8633977051981774651456) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 828753601907441700) (lf 2039929) (lf 2039929))) (node (node (lf 117658348609682) (lf 918844284475113544) (lf 117658348609682) (lf 117658348609682)) (node (lf 105565935485086) (lf 954868679756480552) (lf 105565935485086) (lf 105565935485086)) (node (lf 9224362949183415074970) (lf 8634112166567665778764) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178785)) (node (node (lf 10805813393) (lf 94561892663320) (lf 10805813393) (lf 10805813393)) (node (lf 8412670170696942895236) (lf 8043645201829859950636) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 138001058578458) (lf 1892455) (lf 1892455)) (lf 3375437))) (node (node (node (lf 1155205) (lf 3383707) (lf 1155205) (lf 1155205)) (node (lf 130304007577741) (lf 117658213859368) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731147) (lf 8634112154473037873206) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994831) (lf 7969741114352389636108) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5435957261) (lf 819749699509993516) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 1026937273742819412) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 8412679173491640680512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 761917) (lf 891813892429758502) (lf 761917) (lf 761917))) (node (node (lf 120407060603027) (lf 1026937272601968724) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115624272032) (lf 981896874993221672) (lf 106115624272032) (lf 106115624272032)) (node (lf 14832738461) (lf 9150639019429028773972) (lf 14832738461) (lf 14832738461)) (lf 3195179)) (node (node (lf 15235080355) (lf 963870381587218456) (lf 15235080355) (lf 15235080355)) (node (lf 963883583378350274) (lf 8633995055385167888428) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1108016365720846502) (lf 137999447556128) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359063))) (node (node (node (lf 1638532) (lf 126450682494987) (lf 1638532) (lf 1638532)) (node (lf 7449468967) (lf 1053936881274535980) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1035937872303685690) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 76972793921548) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 918834388870463542) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1117019161895043174) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426767385) (lf 8412634141893413404744) (lf 66526426767385) (lf 66526426767385)) (node (lf 3449251) (lf 101166478917674) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 1117018061242564708) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 1035947767908483112) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14899970264) (lf 9150639029324633423974) (lf 14899970264) (lf 14899970264)) (lf 3424567)) (node (node (lf 30239321546787) (lf 918839882200645656) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564270277) (lf 8634103141776224976940) (lf 14564270277) (lf 14564270277)) (node (lf 13282128667113555558440) (lf 1130507971886301232) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342687))) (node (node (node (lf 9887797121270329483274) (lf 112160655638535) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 91880723694654925561987088) (lf 117658213859386) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51133264076869) (lf 1053959967663112250) (lf 51133264076869) (lf 51133264076869)) (node (lf 991351) (lf 7453250300183650320406) (lf 991351) (lf 991351))) (node (node (lf 14295474325) (lf 125353654517818) (lf 14295474325) (lf 14295474325)) (node (lf 11584834533905444192282) (lf 981884780365135912) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 51133398278171) (lf 9150639012831959007304) (lf 51133398278171) (lf 51133398278171)) (node (lf 3227925) (lf 111063023091786) (lf 3227925) (lf 3227925))) (node (node (lf 12819095707) (lf 119857237147672) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289283) (lf 8633895976193365557292) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442819) (lf 1130507970007253012) (lf 15772442819) (lf 15772442819)) (lf 3440961)) (node (node (lf 57727649128485) (lf 963882476215304216) (lf 57727649128485) (lf 57727649128485)) (node (lf 8043708269824413548682) (lf 7896071254737473241142) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224444023324234498250) (lf 1130522267282505802) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3441003))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 286725) (lf 286725)) (node (lf 58827831877675) (lf 963886874261880856) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 7527172402059630149686) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 5682263784414951669772) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093893) (lf 117658213859339) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953460911) (lf 136349911810106) (lf 12953460911) (lf 12953460911)) (node (lf 102762974726246480931749908) (lf 1035953265466703930) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974935) (lf 6125039693076896153626) (lf 974935) (lf 974935))) (node (node (lf 47830433718291) (lf 136348770959418) (lf 47830433718291) (lf 47830433718291)) (node (lf 35738356244535) (lf 105557411708968) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765570287955625000986) (lf 9150539935839179931724) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3277079) (lf 118754235842640) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 100059182333976) (lf 1318945) (lf 1318945)) (node (lf 112713432342661) (lf 954857684640153644) (lf 112713432342661) (lf 112713432342661)) (node (lf 107598678076773038304280644) (lf 1130507970141470742) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227973))) (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 1053967664244621336) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 9150539923744552026166) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906480301) (lf 5682272791614206427148) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695889) (lf 119852807553031) (lf 1695889) (lf 1695889)) (node (lf 12349489316) (lf 1053952274437324872) (lf 12349489316) (lf 12349489316)) (node (lf 122610110882003) (lf 8412634137495366893632) (lf 122610110882003) (lf 122610110882003)) (node (lf 1693419988130267224) (lf 792723701350400036) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 48929945346069) (lf 1026930672914726919) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738221944865) (lf 1053947873035026472) (lf 35738221944865) (lf 35738221944865)) (node (lf 6241820749) (lf 8486466160781729382484) (lf 6241820749) (lf 6241820749)) (lf 3162407)) (node (node (lf 2617548835) (lf 963864884028997656) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 7527172396562072010796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798918) (lf 1130522264061280282) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211601))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 136349911810088) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972619) (lf 963875879145439290) (lf 14966972619) (lf 14966972619)) (node (lf 15973843120) (lf 765688909446594572) (lf 15973843120) (lf 15973843120))) (node (node (lf 10805715085) (lf 954857684640038923) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669479) (lf 1026938373254447190) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 8634058116775067467840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16779149532) (lf 101166210678822) (lf 16779149532) (lf 16779149532))) (node (node (lf 981871590588432522) (lf 1035945568885194763) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033730115) (lf 963886874261880872) (lf 5033730115) (lf 5033730115)) (node (lf 12913148743045081579550) (lf 9150611998930776129622) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3375405)) (node (node (lf 55528357437477) (lf 105557411708952) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 8634031084182186917932) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 138001058676774) (lf 66527500755045) (lf 66527500755045)) (lf 3359067))) (node (node (node (lf 221195) (lf 10469310475) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 918834390011314230) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 1026932871938015290) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 828753600833699860) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 1035927976698888203) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 918828887084204072) (lf 16711688377) (lf 16711688377)) (node (lf 14564384969) (lf 8634031099575349706824) (lf 14564384969) (lf 14564384969)) (node (lf 3195149) (lf 909820590197129258) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 1117021358502264843) (lf 2080595991) (lf 2080595991)) (node (lf 55530505183301) (lf 1117018059967332392) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 1130484879725854732) (lf 1859683) (lf 1859683)) (lf 3391803)) (node (node (lf 88859811120685952352403462) (lf 1053947873035026456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 900819985864540214) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 58830516477995) (lf 1130512370872401982) (lf 58830516477995) (lf 58830516477995)) (lf 3457381)))) (node (node (node (node (lf 286731) (lf 3391859) (lf 286731) (lf 286731)) (node (lf 90068884532267569981440010) (lf 1053958868151468056) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551710789) (lf 8412616117599299239990) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315693645) (lf 6272559594774731063308) (lf 7315693645) (lf 7315693645))) (node (node (lf 7526974222789667537028) (lf 125354795368459) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953460881) (lf 963875883843240000) (lf 12953460881) (lf 12953460881)) (node (lf 990910679573217428) (lf 1117021358502264890) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7986667575) (lf 7010501423015074758682) (lf 7986667575) (lf 7986667575))) (node (node (lf 84022336846697872777953286) (lf 1026926274868150283) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228341815) (lf 119852807700520) (lf 4228341815) (lf 4228341815)) (node (lf 122610379350171) (lf 8412697194487219961932) (lf 122610379350171) (lf 122610379350171)) (lf 3522841)) (node (node (lf 1297054836638023696) (lf 116553870016536) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 125908377247941) (lf 1035922479140782124) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304034852) (lf 1130525562327777302) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3227975))) (node (node (node (lf 873787397950750852) (lf 3391869) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 90673421238059478307651596) (lf 94568469332008) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695823) (lf 9150548930943806783542) (lf 1695823) (lf 1695823)) (node (lf 7449960495) (lf 6125012663782550487052) (lf 7449960495) (lf 7449960495))) (node (node (lf 1433759) (lf 126450682626059) (lf 1433759) (lf 1433759)) (node (lf 12349374612) (lf 981896879422521420) (lf 12349374612) (lf 12349374612)) (node (lf 135804250415303) (lf 7896161332227578953792) (lf 135804250415303) (lf 135804250415303)) (node (lf 16711876792) (lf 972867686445547556) (lf 16711876792) (lf 16711876792))) (node (node (lf 1261056275853262868) (lf 954875280517398604) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1441187618913386528) (lf 963880277192015912) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14832853197) (lf 8486484175180238897236) (lf 14832853197) (lf 14832853197)) (lf 3309863)) (node (node (lf 6644097059) (lf 1053936877918584856) (lf 6644097059) (lf 6644097059)) (node (lf 118210990497987) (lf 8633977040986658373676) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407143526567) (lf 1130493677161185312) (lf 131407143526567) (lf 131407143526567)) (lf 3342673))) (node (node (node (lf 13221798021) (lf 100059182202891) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 900814493943660588) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 1053947873035026490) (lf 16040845519) (lf 16040845519)) (node (lf 958563) (lf 909828289194442764) (lf 958563) (lf 958563))) (node (node (lf 11879587985) (lf 1026915282369413164) (lf 11879587985) (lf 11879587985)) (node (lf 135802505322663) (lf 1035947771532460122) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603545) (lf 9150611986836148224064) (lf 48934106603545) (lf 48934106603545)) (node (lf 210014640652350) (lf 972868785957175334) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 88521223348365) (lf 1035947767908483083) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 1053958868151468072) (lf 14161584323) (lf 14161584323)) (node (lf 14967038111) (lf 8634103167064992415834) (lf 14967038111) (lf 14967038111)) (lf 3178801)) (node (node (lf 15369281699) (lf 117653516009496) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745223) (lf 8634040091381441675308) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500754985) (lf 138001058709546) (lf 66527500754985) (lf 66527500754985)) (lf 3490139))) (node (node (node (lf 1269899) (lf 100066027552779) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 1026920781068402742) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 981901273039798330) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 909808493958610964) (lf 1859795) (lf 1859795))) (node (node (lf 10182981044251920580612) (lf 112159514787898) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33539064422427) (lf 1053936877918584872) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885013) (lf 8634040106774604464200) (lf 16711885013) (lf 16711885013)) (node (lf 3162383) (lf 972874283515314224) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 100066027552792) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021381) (lf 819749694074175532) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504023779) (lf 1130507969470382092) (lf 15504023779) (lf 15504023779)) (lf 3522875)) (node (node (lf 126455515504802) (lf 963880277192015896) (lf 126455515504802) (lf 126455515504802)) (node (lf 120410416455883) (lf 981884780365168694) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355929156955920744490) (lf 1130525565012131902) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3457383)))) (node (node (node (node (lf 548899) (lf 3539315) (lf 548899) (lf 548899)) (node (lf 8633859947400709554314) (lf 1035945568885194776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 8412634131997808754742) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726117) (lf 7231790286609372577804) (lf 15906726117) (lf 15906726117))) (node (node (lf 385035) (lf 128653330571370) (lf 385035) (lf 385035)) (node (lf 3959840787) (lf 1053947876390813760) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 8043681241621995257920) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 909828290133966874) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145171) (lf 1053947875249963072) (lf 118209782145171) (lf 118209782145171)) (node (lf 864796144030826654) (lf 136347495383080) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224371956933029675210) (lf 8486529206778466173004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277083)) (node (node (lf 10805829789) (lf 128649974317080) (lf 10805829789) (lf 10805829789)) (node (lf 8412670172896167502018) (lf 7527136367765052981292) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 125909249589412) (lf 1130494776270176282) (lf 125909249589412) (lf 125909249589412)) (lf 3162443))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 109961632350248) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 9150566945342316298294) (lf 7449747535) (lf 7449747535)) (node (lf 16040943791) (lf 738667311682322444) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 128652189450280) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 1117004868243882060) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976533143) (lf 8634031095177303195712) (lf 122609976533143) (lf 122609976533143)) (node (lf 958525) (lf 828759099599880230) (lf 958525) (lf 958525))) (node (node (lf 10404368998033136959498) (lf 1117004865827602443) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115288670369) (lf 1053952271081603112) (lf 106115288670369) (lf 106115288670369)) (node (lf 1810589) (lf 8634103163766457532500) (lf 1810589) (lf 1810589)) (lf 3424553)) (node (node (lf 15235063971) (lf 900819985864507416) (lf 15235063971) (lf 15235063971)) (node (lf 127008023060679) (lf 8043699245025388494892) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143297191) (lf 1130512368859136032) (lf 131407143297191) (lf 131407143297191)) (lf 3473749))) (node (node (node (lf 1179780) (lf 109960491499544) (lf 1179780) (lf 1179780)) (node (lf 4228243499) (lf 981879287236476972) (lf 4228243499) (lf 4228243499)) (node (lf 1513254010252525584) (lf 963880277192015930) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 974931) (lf 7969885229540465754124) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 100059450884107) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 1053967667600113764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865737) (lf 7822338331533634011208) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 855785095679164458) (lf 3227907) (lf 3227907))) (node (node (lf 990879889489084556) (lf 1035953265466703883) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235342531) (lf 1053959967663112232) (lf 15235342531) (lf 15235342531)) (node (lf 14967087265) (lf 8634112179761805312100) (lf 14967087265) (lf 14967087265)) (lf 3326257)) (node (node (lf 15369281669) (lf 128649974464536) (lf 15369281669) (lf 15369281669)) (node (lf 119310502125765) (lf 8634058105779951190060) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731139051561) (lf 138000118448170) (lf 57731139051561) (lf 57731139051561)) (lf 3244383))) (node (node (node (lf 9887652990688889487364) (lf 105563585773579) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416622125) (lf 109961632350266) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 1117009263874179130) (lf 1744981) (lf 1744981)) (node (lf 991349) (lf 6125039690877872898070) (lf 991349) (lf 991349))) (node (node (lf 14295408787) (lf 119856096297018) (lf 14295408787) (lf 14295408787)) (node (lf 11584834534455804051498) (lf 900819985864507432) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1794139) (lf 8634103157169387765832) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 909834889216999492) (lf 3293455) (lf 3293455))) (node (node (lf 12819112095) (lf 112160655638552) (lf 12819112095) (lf 12819112095)) (node (lf 112713432342723) (lf 7822239236948668891180) (lf 112713432342723) (lf 112713432342723)) (node (lf 15772475619) (lf 1130488178797658132) (lf 15772475619) (lf 15772475619)) (lf 3350935)) (node (node (lf 26940786663461) (lf 1053952271081603096) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314784459) (lf 7379562420672666271798) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962027) (lf 138001997496390) (lf 131407411962027) (lf 131407411962027)) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 1035947767908483096) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 8043735279319965663286) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941709) (lf 7969660049559096819724) (lf 1941709) (lf 1941709))) (node (node (lf 81605370723245044590002182) (lf 100064886702120) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 963880281889751112) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470535) (lf 9150485886046581620800) (lf 52232641470535) (lf 52232641470535)) (node (lf 66528440295513) (lf 7010528450110397169700) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 117659959222418) (lf 954873077803057159) (lf 117659959222418) (lf 117659959222418)) (node (lf 864796144030826654) (lf 963875879145439272) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224371956382669815962) (lf 9150621000632472748108) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244321)) (node (node (lf 12953329821) (lf 864785690750451736) (lf 12953329821) (lf 12953329821)) (node (lf 8412670172895966150788) (lf 8412580083304722071596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616135) (lf 1130507970409906202) (lf 61029942616135) (lf 61029942616135)) (lf 3391821))) (node (node (node (lf 1220741) (lf 3408255) (lf 1220741) (lf 1220741)) (node (lf 130303739076749) (lf 119857237147688) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 9150639002936354357302) (lf 6375989319) (lf 6375989319)) (node (lf 1076488969238724782) (lf 828755799320117260) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3288604689) (lf 94561892663303) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957911) (lf 1035944472997576788) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 8634040102376557953088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711431637323710524) (lf 909828290939273254) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 711654513434574986) (lf 1035944469373550603) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115624206496) (lf 1026932871938015272) (lf 106115624206496) (lf 106115624206496)) (node (lf 1826911) (lf 8412697199984778100822) (lf 1826911) (lf 1826911)) (lf 3244331)) (node (node (lf 12013887651) (lf 981884780365135896) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177416278210) (lf 9150503889449974857772) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1071983720075411622) (lf 1130507971080994852) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408215))) (node (node (node (lf 1638544) (lf 128649974185991) (lf 1638544) (lf 1638544)) (node (lf 7449600047) (lf 1116987276057837612) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 1053952271081603130) (lf 5839167571) (lf 5839167571)) (node (lf 13651122103079349665842) (lf 972854492306014220) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14161191059) (lf 954863182198259723) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1117021360918298730) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900403601361141784) (lf 8633995070778330677320) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3514795) (lf 101166479114282) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 1053968763756265483) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 1053962166686400552) (lf 1613893) (lf 1613893)) (node (lf 122060556402848) (lf 137998776573974) (lf 122060556402848) (lf 122060556402848)) (lf 3473719)) (node (node (lf 56628540153895) (lf 954868679756480536) (lf 56628540153895) (lf 56628540153895)) (node (lf 118760746303684) (lf 9150611975841031946284) (lf 118760746303684) (lf 118760746303684)) (node (lf 1925227) (lf 138001461477438) (lf 1925227) (lf 1925227)) (lf 3514795))) (node (node (node (lf 95117487743109) (lf 112160655638539) (lf 95117487743109) (lf 95117487743109)) (node (lf 11215841098488869093392) (lf 119857237147706) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972254741) (lf 1117010363385823290) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 855785094336987158) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295408773) (lf 126450682773515) (lf 14295408773) (lf 14295408773)) (node (lf 4362575931) (lf 1026920777309929512) (lf 4362575931) (lf 4362575931)) (node (lf 52232909905995) (lf 7896161338824648720460) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326229) (lf 118759604682840) (lf 3326229) (lf 3326229))) (node (node (lf 14966579355) (lf 125354795368472) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311491) (lf 9150404810258172526636) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442787) (lf 1130522263658627092) (lf 15772442787) (lf 15772442787)) (lf 3522881)) (node (node (lf 10920940892388331929636) (lf 981896874993221656) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8634004080183119200394) (lf 8043645207327418089526) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234498218) (lf 1130525565817438282) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3457387))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 548869) (lf 548869)) (node (lf 90067113590792198824411146) (lf 981901273039798296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 7822320307239519846454) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742821) (lf 5903624713299868942348) (lf 7315742821) (lf 7315742821))) (node (node (lf 112711552835717) (lf 117658214293590) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751766673) (lf 900825489059938368) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400518164) (lf 1053967664244621370) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974903) (lf 6125057707475405668378) (lf 974903) (lf 974903))) (node (node (lf 30238650343447) (lf 900825483422728203) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362592315) (lf 109955995090984) (lf 4362592315) (lf 4362592315)) (node (lf 12765561280206010400794) (lf 8412679180088710447180) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293463) (lf 1071975465952804952) (lf 3293463) (lf 3293463))) (node (node (lf 35736342749209) (lf 3892641816) (lf 35736342749209) (lf 35736342749209)) (node (lf 125908377215173) (lf 963864884029112364) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076773038304280612) (lf 1130512368188047382) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342661))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 90671650296583557193433100) (lf 1117018059967332376) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1062970472097464460) (lf 8043744286519220420662) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 7231799293808627335180) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 119856096297000) (lf 1302667) (lf 1302667)) (node (lf 12349489300) (lf 1117002669220626504) (lf 12349489300) (lf 12349489300)) (node (lf 119311441748167) (lf 8486421113790339317824) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712122584) (lf 855785095276511268) (lf 16712122584) (lf 16712122584))) (node (node (lf 48930482233367) (lf 1026930672914726923) (lf 48930482233367) (lf 48930482233367)) (node (lf 1441187619047702576) (lf 1116998268757737512) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1567303803656110156) (lf 8634040113371674230868) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3211559)) (node (node (lf 2885984291) (lf 981879282806915096) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 7822320301741961707564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798886) (lf 1130525562596212762) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244369))) (node (node (node (lf 13221601413) (lf 9328607239) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693858444) (lf 819749700650844204) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714443) (lf 981890277923356730) (lf 16040714443) (lf 16040714443)) (node (lf 1949872) (lf 7010555458514021908492) (lf 1949872) (lf 1949872))) (node (node (lf 11879456909) (lf 981879282806915079) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841239) (lf 1053959971018719318) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 9150566950839874437184) (lf 1777753) (lf 1777753)) (node (lf 7986733119) (lf 1071957877524906022) (lf 7986733119) (lf 7986733119))) (node (node (lf 88521223397525) (lf 1053959969877868630) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 981901273039798312) (lf 5033746499) (lf 5033746499)) (node (lf 14967070935) (lf 9150621006130030886998) (lf 14967070935) (lf 14967070935)) (lf 3391789)) (node (node (lf 88255274378863047984037892) (lf 109955995090968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 9150539918246993887276) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498697) (lf 1130507971215212582) (lf 57731273498697) (lf 57731273498697)) (lf 3391835))) (node (node (node (lf 352267) (lf 10470121512) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 954863187030343734) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 1053954470104891450) (lf 14295916739) (lf 14295916739)) (node (lf 2056419) (lf 6494019607249497178132) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 1053942377691824182) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 981879282806915112) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885015) (lf 9150539933640156676168) (lf 16711885015) (lf 16711885015)) (node (lf 3244301) (lf 972870984980430890) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 1117021359777448042) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 1053968763756265512) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 1130488178260787212) (lf 6913040483) (lf 6913040483)) (lf 3440955)) (node (node (lf 127005875298467) (lf 1116998268757737496) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385855918090) (lf 918834384642457654) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355938164705535475786) (lf 1130514569895690302) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3506533)))) (node (node (node (node (lf 548875) (lf 3424627) (lf 548875) (lf 548875)) (node (lf 96218878664867) (lf 1117009263874179096) (lf 96218878664867) (lf 96218878664867)) (node (lf 42336231399437) (lf 8633977046484216512566) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 6493920523659648335884) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046280383705464964) (lf 125354795688036) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 981890282352754752) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 972894631594852500) (lf 7527172407557188288576) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712130791) (lf 738675008263716890) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517438318590189256710) (lf 1035933474257109003) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 96111964126363120197550110) (lf 125351036928040) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245066955) (lf 8486484170782192386124) (lf 122610245066955) (lf 122610245066955)) (lf 3162395)) (node (node (lf 1297071879269629968) (lf 117653515862040) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 117111747289221) (lf 1053936877918699564) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307497435301) (lf 137998776467478) (lf 130307497435301) (lf 130307497435301)) (lf 3260743))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 100066027552808) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436465227) (lf 8412697182392592056374) (lf 5436465227) (lf 5436465227)) (node (lf 13503516619794991923246) (lf 6493947545257412608012) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695903) (lf 126453166161960) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 1026932875696308300) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 8043735284817523802176) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056427) (lf 828755801064947750) (lf 2056427) (lf 2056427))) (node (node (lf 1269787) (lf 981896878281670732) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 981894675969933352) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832853149) (lf 8634058127770183745620) (lf 14832853149) (lf 14832853149)) (lf 3326247)) (node (node (lf 11208532131) (lf 1116987273641295896) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 9150485875051465343020) (lf 127007083520195) (lf 127007083520195)) (node (lf 127008828350631) (lf 1130494776672829472) (lf 127008828350631) (lf 127008828350631)) (lf 3375445))) (node (node (node (lf 188423) (lf 9328607256) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 918828892453175340) (lf 4228259887) (lf 4228259887)) (node (lf 1513254010252525640) (lf 1116998268757737530) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 958547) (lf 101164465651724) (lf 958547) (lf 958547))) (node (node (lf 1204243) (lf 1035922479140667403) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 1053962170041974874) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882121) (lf 8634112159970596012096) (lf 66526426882121) (lf 66526426882121)) (node (lf 210014640521278) (lf 999890383721447462) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 121506840682645) (lf 1035947770391609434) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235326147) (lf 1117009263874179112) (lf 15235326147) (lf 15235326147)) (node (lf 122610245099727) (lf 9150612001129799385178) (lf 122610245099727) (lf 122610245099727)) (lf 3244337)) (node (node (lf 11611185285) (lf 119852807700504) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852101) (lf 9150548925446248644652) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273269289) (lf 1130507971483648042) (lf 57731273269289) (lf 57731273269289)) (lf 3539291))) (node (node (node (lf 1400971) (lf 100066028249142) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 1053942378832674870) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 1026937269984591930) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 972858890352525332) (lf 1859763) (lf 1859763))) (node (node (lf 1243039678253408260) (lf 116553870163979) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 34638576115755) (lf 1116987273641295912) (lf 34638576115755) (lf 34638576115755)) (node (lf 136903762026697) (lf 9150548940839411433544) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211535) (lf 882809992917844030) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 10469457944) (lf 6375858207) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 7084369473998944649260) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772459235) (lf 1130514566540247052) (lf 15772459235) (lf 15772459235)) (lf 3244351)) (node (node (lf 126456052375714) (lf 981894675969933336) (lf 126456052375714) (lf 126456052375714)) (node (lf 129206509478091) (lf 1026920777309962294) (lf 129206509478091) (lf 129206509478091)) (node (lf 13355938164155175485482) (lf 138001460822078) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3539303)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053937981860438154) (lf 1053959967663112216) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 51132727140365) (lf 8633995060882726027318) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906726093) (lf 7305577262904345001996) (lf 15906726093) (lf 15906726093))) (node (node (lf 647179) (lf 136349911810055) (lf 647179) (lf 647179)) (node (lf 1499315) (lf 1116998271174115392) (lf 1499315) (lf 1499315)) (node (lf 52232775721031) (lf 8412616123096857378880) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781943) (lf 972862188887408666) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782210711) (lf 1116998268757737483) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565935550638) (lf 900825483422728232) (lf 105565935550638) (lf 105565935550638)) (node (lf 9224371956933029675162) (lf 8634103159368411021388) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293467)) (node (node (lf 12953329823) (lf 136347495235608) (lf 12953329823) (lf 12953329823)) (node (lf 7822338331541218279556) (lf 7822284272944942678060) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1062975421309026468) (lf 1130496975293464602) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3195211))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 112160655638568) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 8634103147273783115830) (lf 5302214727) (lf 5302214727)) (node (lf 16040911055) (lf 828753600296828940) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731789) (lf 136347495235595) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 963886878959517780) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804653068439) (lf 9150539929242110165056) (lf 135804653068439) (lf 135804653068439)) (node (lf 893021) (lf 855785095410728998) (lf 893021) (lf 893021))) (node (node (lf 85232590957989897410068490) (lf 981901276328181844) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 869299194036617376) (lf 1117002666804314152) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14832804045) (lf 9150611997831264501844) (lf 14832804045) (lf 14832804045)) (lf 3457321)) (node (node (lf 11476983971) (lf 918834384642424856) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 8412634126500250615852) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 1130514567882424352) (lf 135805189808295) (lf 135805189808295)) (lf 3490133))) (node (node (node (lf 13422952580) (lf 125351036649483) (lf 13422952580) (lf 13422952580)) (node (lf 7449468971) (lf 1026915283510263852) (lf 7449468971) (lf 7449468971)) (node (lf 1513254010252492816) (lf 981894675969933370) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 974899) (lf 909804095912099852) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 100064886734902) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1117018062383415396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972287513) (lf 7896125307828606435400) (lf 48933972287513) (lf 48933972287513)) (node (lf 3318163) (lf 882806693443436586) (lf 3318163) (lf 3318163))) (node (node (lf 990878240020267148) (lf 1035953267949748324) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161633475) (lf 1117010363385823272) (lf 14161633475) (lf 14161633475)) (node (lf 14967054497) (lf 9150621013826612281444) (lf 14967054497) (lf 14967054497)) (lf 3359031)) (node (node (lf 1026915284114751620) (lf 136347495383064) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512069) (lf 9150566939844758159404) (lf 13490512069) (lf 13490512069)) (node (lf 66527500509225) (lf 1130525563669954602) (lf 66527500509225) (lf 66527500509225)) (lf 3277151))) (node (node (node (lf 9887797105876965343236) (lf 109961632350219) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416605737) (lf 112160655638586) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972369477) (lf 981902372551442490) (lf 48933972369477) (lf 48933972369477)) (node (lf 958565) (lf 828753600967917590) (lf 958565) (lf 958565))) (node (node (lf 10537312389) (lf 125351036928007) (lf 10537312389) (lf 10537312389)) (node (lf 11584834534455804051482) (lf 918834384642424872) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52233044189259) (lf 9150611991234194735176) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326223) (lf 107764488208452) (lf 3326223) (lf 3326223))) (node (node (lf 14966595743) (lf 116558702215192) (lf 14966595743) (lf 14966595743)) (node (lf 117111478853827) (lf 8043600165833586163756) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 1130494775867523092) (lf 15504007363) (lf 15504007363)) (lf 3375425)) (node (node (lf 57727112241189) (lf 1117002666804314136) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314800843) (lf 7527136373262611120182) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411765419) (lf 1130525565549002822) (lf 131407411765419) (lf 131407411765419)) (lf 3359083)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 1053962166686400536) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 8412670160794827784246) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941677) (lf 8191020978444014092300) (lf 1941677) (lf 1941677))) (node (node (lf 1187979) (lf 3892641799) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 981894680399265864) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 7822338327135587500096) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466164312) (lf 765702103586127908) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117659959279767) (lf 954873077803057163) (lf 117659959279767) (lf 117659959279767)) (node (lf 105015575691422) (lf 981890277923356712) (lf 105015575691422) (lf 105015575691422)) (node (lf 1810525) (lf 9150639015030982262860) (lf 1810525) (lf 1810525)) (lf 3277089)) (node (node (lf 12953329809) (lf 900814488306286616) (lf 12953329809) (lf 12953329809)) (node (lf 8412670172896167501956) (lf 8486367059599694495788) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029942616103) (lf 1130512368456482842) (lf 61029942616103) (lf 61029942616103)) (lf 3440973))) (node (node (node (lf 1351813) (lf 3441023) (lf 1351813) (lf 1351813)) (node (lf 792728653582860428) (lf 125354795368488) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731143) (lf 900825483422728250) (lf 7449731143) (lf 7449731143)) (node (lf 16040960177) (lf 7010528436916257636364) (lf 16040960177) (lf 16040960177))) (node (node (lf 5436088337) (lf 94561892663307) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 1053958871507091540) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 9150548936441364922432) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056429) (lf 101166210482214) (lf 2056429) (lf 2056429))) (node (node (lf 8043492070650799079562) (lf 1053958868151468043) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115221553312) (lf 1035940071326973992) (lf 106115221553312) (lf 106115221553312)) (node (lf 6376087639) (lf 8486484176279750525014) (lf 6376087639) (lf 6376087639)) (lf 3260715)) (node (node (lf 15235113123) (lf 1026920777309929496) (lf 15235113123) (lf 15235113123)) (node (lf 1035945575462789314) (lf 7896161321232462676012) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1108012517094375590) (lf 1130512369127571492) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424599))) (node (node (node (lf 13422952580) (lf 128649974185995) (lf 13422952580) (lf 13422952580)) (node (lf 11879702699) (lf 100066027585590) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 1117002666804314170) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 8781623033578455236620) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 981884783653765174) (lf 10403111059) (lf 10403111059)) (node (lf 12953526455) (lf 819749693805658152) (lf 12953526455) (lf 12953526455)) (node (lf 14564384981) (lf 9150503904843137646664) (lf 14564384981) (lf 14564384981)) (node (lf 3547567) (lf 7453340383171314171946) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 1117019159478976523) (lf 2214846487) (lf 2214846487)) (node (lf 55530505150531) (lf 1117012562409111592) (lf 55530505150531) (lf 55530505150531)) (node (lf 14899970208) (lf 137999045009434) (lf 14899970208) (lf 14899970208)) (lf 3506487)) (node (node (lf 88858040197222780681601030) (lf 963875879145439256) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 9150620983040286703660) (lf 1663051) (lf 1663051)) (node (lf 61030211084331) (lf 138002266783818) (lf 61030211084331) (lf 61030211084331)) (lf 3375461))) (node (node (node (lf 95118293082253) (lf 112160656154700) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215908654132681342992) (lf 125354795368506) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726248130400632900) (lf 1026940568519524410) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147479) (lf 882806692101259286) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 128649974464523) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094124077) (lf 1035927976698888232) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905947) (lf 8412670172889455689804) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162391) (lf 7969876249829001691198) (lf 3162391) (lf 3162391))) (node (node (lf 12819095703) (lf 128653330300952) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 864785690750566444) (lf 125908377182403) (lf 125908377182403)) (node (lf 8634112179769926238370) (lf 1130488178931875862) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3547567)) (node (node (lf 1333122667058085924) (lf 1026932871938015256) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 8634058124478226456714) (lf 8412580088802280210486) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9224444023324234301610) (lf 138002266128458) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506539))))))
set_option maxRecDepth 524288 in
private def p33667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35ca576cd831fda366a459c7c10fba210a41cc3250d5e1ac45ae88b306420c5c4ca812702462bb46be8df116aa1a1429f86cf107220ec40c8f1720470b845b54d7d9b4a419c6be4df189ce137c5b58b4d0cea19ec351845f0a42206c24087b1905e1ec2459c3250d5e2c94459866b1af30a9c8338d9a95db048c6cd90671af122ce357832f15da22cc6f8907295db1abc58982ff15da290c80d807f010601526f8c6af0cf619d43b1883b10321a8c0938994864b36746d98fed1b0a0c943578995024635ec6edc0cb205d22ce3578b1320ea22c616f8b00864b36cc6ce8fed1b0a1abc19e8ddb164a0c9410e907d1b9e08844598d6c864b376c19280bd1b3a3fb46c2815f0d5e1afc57688b1048622ce83b8d7b02462652458cd9d1fda1abc58988b50cd6197c10182f90eda1dfc42288b11be21b34135868720460b7458048b18eda1dfc42287cf0d621abc5ae88b1088210ec36786550a1122c612886af116622c47f5508386421abc8449082a1171abc6269089861a1abc1838c00a10f0bf483a9085864e3ed67da8762a1070c2c5f85081833a0cf283ec06d0d5e41f283fc17b063d41f610c8217004e02b47eb501f82e2407a83dc5c51e5941e67f3833e9fdb05e47f6507780da1ac406c814b028541d6149830d05ed3f9e0628fe6a0e70b945b55071804e006c837c1d7055541b66cb85e31b4141ae22f8f309fb702840648fdaa0d305fc160831ea0cf036480150658a7a157a831c27320c31afc3244ff982fe3fe282fd05502b141761608fe500a9416e1049059813a404c39d5057902e1ca282ac0c300a9414e027809d205a044a828c0c10139413e41d87628dcb20a43724feb9fd609f2798c65d0d7a3cc4405504da0921b3a825c6751f82412635e8f3110713ffe2c3865d1ffe1f7a823c04501154116414873aa05740ac3945043833a0cfa81bc051206d40ce2249032a083057404e8077207f1bb441386e2a07b015c81dc6c1007600f40ab46d98f26027436c86f68de31bc404e478d902e1e3281cc4450aa540de0d481e0a06b0d1c24f83aaa0671ac425a85529fdb01b47f650318d7e1912817c03d00a91d4e3a9809c8e07205c381502d8e0640ae40b86f08ea71bcc7b1810c8daf1b5c3a9502980ca019c6cb4fe780d605347f35027809e4012812c26d057e07aa38ac8030e29408e35781b7043540860b2810ca03f0524806501d90521c4280dc6bf0d5e4066121824700de09a480bc1b1043540564138788a02720a4377501182ea098c807c33306353fa67f4871aa01b1ac4805c06d02814026050828ea00f05d4198831aa00b0274368c6ed0da21c6c0c6500382f63f5a800c0d702311c1638288030e551be641486f89fff20ec4054ff580de3fd27abc0711ead1cb636b872c9ffb00ec02a4ffb907a1fe641787f89ff30b0408c4ff78e5a027436b86f49fdb1ac47f64ff584d2085a7f9c3db00b53fc60368fec9fdf06a40ef4fed81be051213dc27b1fd702743a68fe9904e1bb27f3c04301153f9605080a3063d3f8e0d781ea9fc30b843544fdf84da3f760d781ec9fb7028c065833f06353f6601f80410b2d3f5e3588fd580da05127e9c4490aa53c7e33d8f1e86331afc3204317863202b418b4fd18d5e09c431e8fcf815e0c6a7e6c3810ec314dc24546df8dbe1d827e5c4e30d553f260dc81bb0ce53f1e27786a69f8b12043db86a30dbb1b744114fc38eee0ca2370c8190dc220e47e0c67b0d9d3e4e7c987629f7f191413983269f7b0a5c1534fbb8d260b843554fb98d260b8c3554fb79eb600b27dac6e10eed3ece3bb86e110723eba7d8c46309c63eaa7d7c6870d9d3eb623185391f5703ec2464fa986520adc7d3c7771f4b20ec3ab4fa3876e0d6a7d0c6750d453e7e29686c49f3b042c15b4f9b8a763e6630e86c4901f203c32e47b3903e1eca7cbc0e50ce51c2e36e870a9f2b01240eb47c590761f127c9c83b10313e46066828e9f1f06742b146db8db61d6c15b4f8d8f5e3e2e41d87ba850b0a3414280b29f13009c014857e9f0f042c2514f858cce3cca7c1c26904253e0613382149eff13b43534f7d8c2e14b41fa84209ef71644361848a9ef31a1c18582b49eef19e4264845d08fd3dd600d8029072d3dce025839e9ee312d425880e89edf032c02a4f3986a23ce27b6c07108860d442014f6b967234142e98cfe8e4b09f439288270e993da61de869507753d9e06480569ecb1e3c7b1c8030e093d86055802c9ebf19dc2c68f5d8d7a1f8c40f88309eb706cc0da8672897b1a5425e844307793d6622183ba9eaf11142014f55819205cc0d04f538c8219241328f51889a02ca7a7c533084d3d36330866d097d3d2e21784549e93032402a4f4781920f6c02b4f4581ae03fa7a1c53308553d0627886ac9e7f032c02c4f3d8f123cee41387a29e7301c422183fa8987130c33184bc9e6f1af4193882d105e1de279ac1d5039a00b2799c53b0d893cc641d882a9e5f06dc10945eb8c120f842f54f2d8cea1a842c38f2b90361f8641787e09e5319a4793c6251e4b14cc3624f238ce2198c0bc817b05ad3c8629183e10a0d3c7e3508f1d8d9a3c6e40c8f19907620e278bc6750cfe134c3514f158cda198c2df85b904de07aa789c6750d021a8a788c46708d200b2787c293060a3c3617e82f49e1711842814f0983ba07f234fc6750d3d) (ReplayFast.packedGroup 6 0xcd46ef509780de1abc135821b00561ac42238402a12b16fc31e4d8da08e37d237bc6f7013936266c685011b11424e35886af1bca37b47b685011bcd41b68368daaa123178c1f4508f874e40968128788a08f1abc82346d98db20ea2846c6ed01393fde7fb81e0a11303ec248480d905e203432e5087860e2bc283bc30b17d540ee185903a8e371ac45fe830d188d1bfe37f88270e360642839c289067941a6178830ea0bf200c38f818ca0bb0a8c19d50478b6a18f281fc323050140ae81581e2a0771ac41838bec9fd302747f48190a027005c04e90130da5405e03790168ec70b043b1503184ca18f2812c82720471e8c22b5003830212ac08d4785902e1e123c9c7750f253fb681f809c9f8b1bbc04e4f3b886637c604e84571e761bb26dec2650c811d5e03787569b5f06bc812420785e2081a6d2c2630635366e03382069b2735840fe87371041358633a8d609b1f18dc18c432d860209dc1964d8b85fa0c1c19347578d5e1d5a6bec16d02d63f0417b8d7b907a1d9641787649af3189c18c4141828241826bac03d1e9105060a08ddb1ae935de3d687750dd51f1e0638237051d0c9603580c7046e411a0a0c7c71b26050407586af064a00fc02a80a301422a54541831b060e3672576cb550ef51f1e075866b0f77070415543258d82055c81d9054828303ac19281408eaf06dc133821a864b19ac16f82a682831d5c192830d15da06140a087bb0d82054c3578a6e82831d5c3dd8aed030a1f1c036908321160c0c0c2833d0d821ac40a08fd702b2006c06380549ae709840f54d5d8d4231ee35e881b105e20b239bc8090e6d2bb65768325061a1d5a576caed0f7603243358055164b00fc1554aed8d5e239c3dd87572106422c18186c10d620cf46c880cb00aa20e600d803b02b2050a3e3c17d0d451eee3ab908321160c0c01e80550196032419e4777814240ba192c777064a35fc3dd80d7023205cc0c086a28f770c943ab908321161b0435787bb02a62a0a3ddc6af033a2a0a351c6c10abd0c963578a830d820c9406c81471fae05f42af43258eee3fb43578bf10d8219a4192848d0d5e13b464684c71aba1a1c3588c810d46206441d87bb09be31ec230853f09450c967f686af18e61ddc57686b10d5e3204290845f1aba2fc434387572106422c19282e513aa323426c8d8b0d46206c41787c70a0a14fc63d84e518ba175c6c747778eae1abc5f882b10d0e24043588c812106422c18189d5021631ec3bb833b067a0b94646883901d62c4c63980fb01ea050c6c8812709be3692589c67508be13642908fc48dbb1b743db48398cd60aac40e8daf024635da40ec2611fc51dde35789010d621d5c841908b1ae61d5c841908b1b360cd483047578eae20723b1c32f062d1d5e3578763120235e435787630cd60aac3bb87571af62c4c4ea47778cd60aac3578763062e27546f88d7c8ec71abc3bb876318022c9440e832f1b7a20e26ccc66b055520e63578c01065e20e47f286b10d5e30cc32f866920d20c7c0c18da70a7e30ac25f84e500b92c966ee87570d5e1d8c59282a31af62c4c4e04d618cf61a823b1c7771ac21d8c18b8ddd0eae1abc1518d7b162627923b1c81d1ac21ac435782a305ca36643ab8d9d1af601b45898a2b0ec635cc19e47638eae35ec58982930d820cd480182f70ec61db441d877f103221147898fc1098e401e29e855ca0071b0435782ff135a25fc11b81589b3335841988df105461b043578d7d02a625fa6b0c777064a19ac15282ab1ac22c94833832f1b2636640fd8da8964b19ac15586b11b3a01b45924d6185ce1abc1728317122a35846ce4fc3905e1f1a589c03f162537c61978dbd82f620e418f4d7d9b3a35d41988d91024635fc01f905c9af335846ce8fe5205d35863588b2581b2050c7eb80f7116b028402a481d8cd635e46ee477785fa22d414982f70eda1dfc4228321062e0c946ee875702020b9c7d7881d05fa0a4c17b8767103e1d6c3b1883b0eee37743ab90871ef20ca40fa81231b7a0a8c6bd481d8a7a1ac432f86af0cd2287c29f881d142d22d619083171bba3674036875702021ac435789c105ce22d46f6817d028a006c06c8d7b1627048c7a48db2916b1ac43578c330cbe19a429e853f1856207627384be8d6b1c0c39e43258d5e2c4c19281850d6a2c9418382fd103a2c04458d0750ec620ec7e1481d9afa1ac435788b5064a05c40a280d916261ad459282fd060e22c408081850cd6197c6f88d6105ae35ec19487790ef620bc40f8765103a0bdc4ca8657024a1a8c8114df1864a35f40b886b5063609c418c4d7d8d5e2c4c35a8b25060e0c946ce901102ea20e418d46b5864a1ad46be8d9d0662366a6bec3250d621abc45a8d7382e206740a046b5916204043578b130cd6197c181830d16021ad416b4b55903e2072458c8b115d91bd637a809c91631abc1928b130d6a1d5c8089007107309c481847579b3a3fb46c246b5860e0c344588b24864b1abc589832506060c1c1868b2516020b7c19d43258d5e22d436086b1064a1ad46c890670ead1ad6357899510720c9435788b50d821ac45768b5501d604a435a82c11afe1d5e0bd90030282006c82f46b595da1abc5898b01062e0a4c34382b70eae1d6441d882f10321d9417b86b50d4641ca5aacb5502fe3fb4160811901ae35d25aacd7f20ce)) (q (ReplayFast.packedGroup 6 0x42c2480c0d5009e408247bd083211523d629c8fb091db1a447e548e780de3e0245ec06f1f050fee03883fa812301ac048408f80d6023a1fec07107f9100603884008bfb1abc2fe421b80de086a109c06f042508560378214842f01bc10b48b580de3cba10cc06f0431145e35885168c031abc30045198d62146228dc6b10a3514563588514811b01ac046408b80d6022a2ffc6af0bfd180e35786028bf71abc2fd413f80da04fa09ec06d0279050e03681428a3b1ac428e489f8d1e1a9a423c3511eb120e601f8f3e8f8f01047a347998af600b23a4c8090e911e2630986488ee705cc08c44e989d21dc634886a68bc3019c0b382f10bc11dbe0b9903c8e8307d413e45e1841a17843a0473b8f461152394c5590d891c6e0bb85528e231f643b9470f84b201440b390691fde1ca440b876e8da30c1c5f841458eea1e6202bc8270e1d0016002806d0d62015c0b890bb02890ba605e80690da21c6a02bc0050e220ba4360805520aa028402b471181b21ddc7eb46f3803a009c45a8fd68ddf00a41ce42e9807a01b436086b11071015e0ac900c800b41840028da100ae1d5c7aa88e71b3e10dc6ce8d9704aa40a40658da31b520f2c37782e91b211bbe0298161017e37c2376c03d055500168308057000a0334174cffd019a09843ab86bf05d20cd438b8245051d0ba606682610cd6197c174801d003235cc0f682d71b1e1a8e0b980b285d3033402a420b835e075a002d061000a0c6204ec3b509810016351805704c21abc22688e70c7a166c0028de7218237a46d98de51bde014c1a383cb211d001602b88e70eae40a40b380051ba637e46db8df31bfe09540298431079637c2002c05704c21abc351844d0c7a166c47387572052032c44f86f3051e08743b8825505e21e24002809d1b7236d46dd80bb068e0f2c6b483a70f8e1e2c6d68829034e1cec103409d84aa0874473889f01960984357863d0b3602fc05b88bd1b1a211c01d8347034e016410383c50e861e4c1d3400585e2095410e889f02ce027437788290e221cec1058207002200140d3813707c20ba437688479b8208dc6b8478991ce11340278053108e361c0c090a28ddb0bc412a889f02ce027437686ef104e20a43d187110e76082c10380111e9604da3b8c89f0eae36c43c48dd48de7015c473889f0eae40a435782610d46113431e859b0cce1afc19082890d8e164c47682f10ee21bcc2f288bd1b7202ec6b448bd817e02dc6b8489f886e37d23b8c053113e23dc45e81c51b7d1bce12a80cb02ce027437988030ee241a415782ef1ae523b606588e70eae36c46ea909b0f1337646e880bf0796014c1a383a70f12209c3d184530812431a474d0590419239e225904691bf09ac31e48db807e016246bc6f30139015e02b90608e3710bc8284717807e3d2202bc057014219ac02a877716491b1e01f8f6e8bcb00ec7b745e18fb21c5c09944fda10e2bca02bc05709fa097c85544fd814a1abc037825f04360bbe00e805485d33fb403c405780ae0c620a0ca5f061629ca02bc66b0cbe015c16e86c10d7e099438d81411b3a36846ca8d971afe368c06582b105d2112c059806b11b6359a174cd951afe0ac40a085e50bc2357c358865f0cd2430c6cf84c51b4e127c5f58c270d8e0ba417784fc8e370994335865f00ae0b7436086b10d7e1abc46f871b0742112c31e88e7213e154c03584a9076a109c2b188d71bce37a46f78d6d1bd610241e9891a91af1ac435782f111ae23d448088ed06160f846ef88e891cf0994335865f05ba1b0435886bf019602cc035842711ce379c8498de9217235b2473c6b10d5e0bc446b88f5120223b46c483e10562372238dc66b0cbe0b743588669212a430c262871b1bce371c6f28ded1b0a127c2808c2716a2077431b8d3e8e3719a432f90c3098a0bc4351871b1b12239c6e48df31bfa0ac424f8bea8e371ac438d8bed18ee0cd44e7810b1b05239e334865f098a1b0435f86af1b1214046e58df705622fc45f583e109362f9c7008427084200ec7a348df84ca19ac32f82dd0d821ac435f86af1b9e374c6e18d8101960ac4819844b016601ac47388df11b7109c1f088daa0673604358865f0cd2430c6e884c51bae127c2808c269eab41b40a0405786321abc1329033019a3d5484a863d0166006406690c9076a015a7aad033019a19ac32f8669089a112c86484bb1eaa0cd416a903da17604627aacf5509ca40f2864c11b2177006c7a45033a176425436090330abd36de6fc80bf1b6d36ce6f480bf1b65431e7fe8d6a80bf010402f50c580764152861c44d212943062168437208e379227ec4fd09ee3cc281dc06720a5359e36086b10d7e01b403580711ace109c85c8da09e970f847a5471ba0761c6a85fcf6d0b8542f624a8552a1771b04226855ea173102449750b7868e424285ac53d0d4542ce33a8f1ea05740ac04e50b184a63fba857c78b0f2f20a43cb50ad80de097c05943ff80e20ffa855c6af00de085c854c28b016540b604e902d021d429e165831ea14b1ac4357840380e2100a851c26101654256333865f0d5e4252850c0710d621abc201834b07fe1afc13080b3018e3d0a823c26f208d42660b38065213142561329094a13f1b0435884490aa602cc254909d819a158a84dd09b1be637d62178df4a13710dc2188df8a133035415890529bbf) (ReplayFast.packedGroup 6 0xb84472506989a2216a4aec52b08ca1232456c95d1036358484388ad12a9257684389550ff241a44ae90478c0e411a834cfc320d21fe481a90e4a1db1ec43f085850cb211fa863c52506d2107285bc06500d2116c2328463129a2514284c53f0a11421e85b908710363f0c83490c7126243b4877c61b0d8943b603280690d6243bc4a6838d21d943d62328490a1e70c1c17c50c7a10e206c30d876521e61aec8638890a1e7421c40d8fc320d21e7485b806900c643a420e835d21de1b12878c1d1055543be03280690cd21ac4248894d21db40ac49e50e385fe23f286fc69905ad433e231848ea10f42dc86f90e3210e433c875c3870925421e33d9086a1d31824873c95d21cb1abc36250e38a62433e49e90cf2155437e33d892921be3e82870c8130ffa17b286fd0b7098e1354267893d128a14c486ec4630919436e3fb8744a1b3206c85548ad8ba622b285bd0b711221aec86c881b0eca431e86388fca1b342ac85c90cf1279435e1c68596a19f136442d50b79122433c4a680eb01f624f442d84d9216d433e0348063219e4334869c61b206a18744aa87ff12621e8486950d5898e156a869c41d06d22244868c0fb1279433e30290cd8a52432e35886c4a19315bc2fd50c780ca019c83a82f911ca0c0c183890f05be430e0ce833aa18314b41fa85149ef70e1c7bd50b981f6224285bc06500d240ac22f87c921631ecc24050ab8cf63e82854c3830855427e3c187a4a13703e424850998ae615c4016509388ca1452848c283215140ae290902aa11f2bb4194508d83360654059508b819a0682843c4c71f41420e0e0907f81f60aaa836c6c5206b181481a506980ca01a428f85290a622534815893ca0bf147c36250598512192263dcc7b0d3d41560d88214a0a3185c310895d12aa411e03480672065410611781c5115940fe5aa87faa07b2d547d0503580d2019c30d861312aa2574819c5690bd90bee149830d05f540ae22f8506a05309a483f502780a21e443c6872d0de200340f0502180d210ec3ee500d8a5a146a7fec34907aa0eea7fbc3ff08060d2c7a14805809e127c4028f6502251c462ba85fa861f093c19186f50e220c3a7f7c53502b13fb601d808c8a9f153c23585149f9705e406f813c9f6318942144f858b3a18ba7c1c0e502793e060bc81189eb305ac158810c9eab11ac29485470a293d4606c8171028e04f27a5c1d705320a9a7a3c63f0d893cfe24c81128f3315f43cc4f2f8b5616c43394e018afe19ca6ffc5390d8937f61aa83530ce523a6033825505e223a26fcc533084137de13180cd06660a3a6fac297054937ce22483c29bdf10cc3ee4ded8f5a115a6f5c181023137a630b86009bcf3e9c1934ddf865e0c526d4c6131b51376600d80549bab006402a4dd18ade16426e7c265051d372e05681a09b9301d482f86e89b8f14dc3624dc38c3e09126e0c1831b5936fe07f80db054936ee27084631f9936e61a183a49b6f18cc0594db58a4a1af26d9c1e1002a0e9a6d8c24d0b3e18ba6d6c2711ea136a62b786009b4f1c140f14da38c2618026cec41500ed36463bc83269b1b03140d04d898146028418d423d847a1b126c3d04f102936161a483969b070abc18f4d8180560e626bfcf5b03ad1c96126859f0e4a07826bec49f022535c60ba831a85e70bcc7984d6d892a35a62cd83c2906700fc02a473d90661cf239dc7dd0e75359e2d08d5f86860e9a69fc619048131de3be86bc984f415c3d34bf18c2e1b125a8cf5d0b152c961c186211f0a164241dc6bd0efa0ca241bc34f069a19ca41ac5e1023520ce82b891a8bc31a6416a42db81a61782169c2d30cca0b6a418c169204d20be0288ff6905701448154829816e4102413c1651af912f625e84be8bc309542f0420780ce081a40fc43308ad205e127903e901f01a4848480980d242da403c2592131201621c90348b1319dc2c4458b8cee162a099c0650265077e02881de80f3018c03c420980ce082209ac065026904de0328136874f014c1d3407580c601d21f2c06907c90e9602983a48757014c1d543a980a60ea20f2c05103c9078602881e083c701440f14113809e044a087c04f021d04460278110821b013c08643e380d20f8a1f3c06907cd01de031807680f7018c03d44838cf2120a243c679090d121633c8484890319e4240420d80ce08321f4c06907d11a8633a86a08d4b19d4352447f8cf211fa2c6c6770b19161633b85848b0f19dc2c34803903e203a3dfc81f0f7d1d6e40f875a8e6b207c39a47e3903e1f8a400c82f10551e76417879c8e8f20bc3a34017902e005a3f8c8170fe11c8e40b87228df7205c37d47dd904e42323cac82710011dfe41387948efb1dfc3be476d8efe1db23a5c77f0e951ce63bf87388e1b1dfc38647cd8fba1f323e0c7dd0f811ede3ee87b68f431f743d047fd90121ff23f6c8090fd91f9640487e48dab20ec36a47f790761fda3f5c83b0fd51dd63ba88068feb1dd43fa47db8eea1f6a3e1c7750f851eb63ba87ac8f0f1dd43c347d98fb220123f9c7d90fe51f5e40187d68e3f200c38f45279052149a369c8290da51e0e41487828d7b20dc35e482d906a1af2415c82d0d79205641586bc902720cc35e481190621af232ec8150cb9202e409865c8fa3204432e46d590161972293c7d10a4d005e36a80168da71b4c00b491b80a2))) (q (q (ReplayFast.packedGroup 6 0xa2489b486790ce38ae75988729c4b01ac036853901f6055a04ec695013937562658e2e91c714c426f90dc90cf0b9476f8eb31cf6219c038806f1b5221bc44a912d0526147c33a91189157027c6ea486791560b9476f8eb311c6219c10e80230032075c71281c5111d38960378e9e92af19d41868f1e91c70874011801903ae02a40f580a7063e255c47185d3061a2272471c30d11c5255e0378e9d1d6207dc43348ab9cf61b0c88f82e51dbe3acc011821d00e201ac00c806f040a38ac19788951b5217fc0eb86311c4a0bc471689571156171445749578b9a174c4ab4e2d9ca2088c7554e25843a008c00c81d7015207ac035806d1c4a227447185d3038a3a3a712ce25044639c47464e259c4a38b41588e309c5739ec75980a9014e38ac8a14e2fa07a2042715c2050d86087403583311c560bc47238ea31c6538ae361821d1c5e38ac751c2a322522252723c223043e391a717c06b00da088c10f8e2e9c6738cc1108ea2a24701c403584269cf7447c1728edf1d66450436291230152008c0f5886f1cf6184c44a4e7b8526219c30282ff040a39ec18182f50ece1f8c30d888f0ba607148a2c5690b0d39ee038806f1cf6187443f512385ca3b7c75991410d8a181417f807100da222c28c8e870a7a1874437888310fe14948915143863e0cf28a0c0a9014e01c418f8004a27f20445aa90aaa25301c400c806f004644a289ec3e10a0544ee22f84809d0f01c4036852b1d0d3e763468f9ca273117426684809dbf3acc44d4e7b840a0f8473d8ede9d6714d489c4e7b9cf60ac4759513980d601b40ce81549d1715a41028e8987c217b2715c06b00de01b47158e8904423a2a743c4650a3539c674382b11ce144de30f8242a26b1ff43b4513390261f942c251318ffa17a2897c1d1048944b6186886ea2570adc89286a0a0934124366511985fe4462894cda90c02075c33782aaa24f1a0489346db8db620fa893c2b71f42449636f8824a2470c348254fa985fa1a0414983051f511b7636e8480a2431a44355511f8042029c08c50b1a1622042843d08708fd31ee33a8c7aa23b099c0db81eca23709847ee4b3996922ce41b28b2aa233182c1028815209e0bd20dec1bd037e19ca88bc5a30751445606a902ca2270ff4201852d112144461638118a21f1a0c366510d819a442e0ba80b2a21303340bb80b2a20f097c11991058362084a881cf2b0d41440618083289f5714d426f84631f5543fe2b4858aa1fb10242038e14a1f743cc17346038c06185c1fd50f38d22139c35342b9818a386a159c2b30cae0ae2873c40900ed438e28083e2a1a71c543748076a1a3138c1cb50b984c60a3a85bc06f04d202ca836c6170bf941a606880d51c0940b6027902ca0a301340164d9b834e088c6cd50418aee1a5c3395035887e16741d34fff816202940f6801d00b13dce0bc80df02410f0622483c0883f110c20f495f82f609a418a4955861a3c4c78d86ce929b14ec0448158928b098c18f493d8ace161a3f5c7eb0fbd24c62b38ffe925314c436248fd8a62122a456c67b1625224623585168fff036409e439f873e22423dfc289067d0e7e456839f0ffe40d21cfc8ad0c0a14d447e839f0f7e2534032806900c61e843e6902b127a42dc7e6848b12620d74291841c915b14d4456895f11fa3dca487c65f0d8923f6456895f0f7e253447e890f00ca01a40ce84e709da251449e86850a7e40ac3e688430d9e0b94181833a91fb22b44af806500d2139c2768945127a1a1429f902b0f9a210c367830711f9233e2328fcc8f7f233c29786b10f7e1b1430e89310a4a4342467c8cf0a5e1ac4456895f10b61b1449e85250c3a24c2467c52f0d621b14302861f0c3640d446789550ffa438c33b881290b713b44ae47c985fa43ca3dfc06900c61b1430290d28f3f184c362441f86a20ef21cfd069083e233c1cf830111223e3c487441fa0d2107c244c61f0d890e7e4949069073e1efc075848912aa107c3e4879f12791f2624590b70f961d24820479f8c1e19dc8368367210e216c2434489915a257c35390690cbe43ba20fc8ad0f3e257a1cfc39f0f9224f43df8489083e233c31290509bf71f8c3fd47c9873e107c4678625125241a43e490cb12991f2603280690f9240aa20fc7bf217224f46fd90e3083d37ee83486050c16439a20fd069073e37ec1a5841f0ab6111485286c49bf70d74494885b0f7e03ac834867900d237ec8369087090d4106307806300ce410287cc61b0c910e7e3df90b9073d43a630c86c4a0a322b44af8f738d8a1e7e32f86a6873f24c43df804b06ba24a40348063127a3dcc1cb90690a4a0d2c30d839f21d210721cfc06500d21e7c3cd87b30f8a3ddc81589451eaa25321cac395003e0e7a472c6a70cc2164a3dfc9290f7e24f4834806500d22394815894d0d62414436250f78cde165a843c7b71059414649487bf127a41a4034806511ca40ac4a686b120da19e4031860520a224c41b1841d0f361fdc81a50518c0a189482888cf0ffa438c409506d8a4a3e6449848e58f7e24f483487c9129a1ac43e587fd20d91f26456895f0f920d741b389550c3623923e4c52108be1f243d9847f10b7135c42d50698a6a2242472c5910cc21a9a3dfc53112ba2534246845b08c642dc4a287c90d0a14fc3df90690946198c456895f0d5622b44af885b0216) (ReplayFast.packedGroup 6 0x49260df81b10b25491e10d802b080548d691a883ea48b0e0c715524386ba1212920c46f0ce50a1e1438246865731dc19546e18dc23e8291fc56b0c5217ba91ec307191148ee278855aa4731d9c1498802870b0e142155237a11e3c4a91acb551ac148ce0b880b2a4630a24322522f9002206c6b0514fa07e453a916c67b1e5948ae40d869ea45319dc9105227836e099c10d522583ba364a911cd7b0d994886303856921c1486e29a915a92ab1a1c4aa4dc9816e3722474c16711d1477e22391dea2a317148a84e4781920172719ce471c6548260608280900b05b44024f85887e3e12392c1f90e4947ee30391fa9b5b01ac6d651af806646ba8b3c16922cd450630391409cff14b473f4f3f82da3cfa88bc43f222d367605d8d9ca21b098c886450988c214228dec61d0c91081e12a8206903f02fc40f4817817a205a404c437101138c62988e30a36f06e4904519782fa46f287fc031236d429e29d91969f0305cc08d4dab8c0e43fa6d0c17f214d367e1858fae9b2f037c7c04d9580ca1abc35880691b423db46cf80671b2e1d5c6ca90971b56199c32f921aa43f1ac40a180290d5e402c057840302f60012864c615219114460be8510916b099c45a521d8cb2141a90dc5a30b860e7a90cc44909523ff290bc4eb0ab548560ce912ea4271384245521189d6483e23288fca41b1d1c116520b8b920714307893c8e6709840f841ff8b92071430781ff127a1f843995209857607ba903c1af03dd48162b786150b25180e30185fca40719c416c4331866243ea900c33523a9457e0d4915ea3ff29e417e8a8aa3fb0bf454651f98a4247e28fdc36921fd47e62928aaca3ef25dc4b984d5130147d6298848ca3e703342b051f18d2e15b42dc51ef8d3212d416c51ed86d20d9c5944fd389623f4a288c0e70a2136b60618daca3d71c140884fed81863fb28f4ca4f14ae0da452851e78362075a8f2c52908ca145a8f1c17d0ffd47862bc802ca3bf17dc88948e7836e239a8eec03907a2160c1b851db81be3fe28ecc6170af60fcc2fd51d78c3e0a3a8eac0cd03420a3c8e9c53509110af606b82bd0231474613081eca39f093c0608df0a39b011c04551cb8f4e11428e4c05d00b602948e3c01f077547163068584a2a319f42b391510d4145be3068f2c8e47168c8b741c78dce1c8c0e351c38a6e12428e0c52108be11fa8dfc6cb1e363e8289dc1a5227546f6289813ea377127c08751b9817e06328dbc0b700ed46d63368490a367061483251b18d2a13128d7c22500f146b630d8e2aa357081478751a9835220ba81bc253206d469e3708d60a27707d48ba4191824e057c0c841ad8a4244ea0d5c1ad03561b528d2c5690c0e161a8d1c56d0b25468633686610981467e18d82dc9053019441445c18ace16122dec5c10cc216f2742c15f1d094676313919b8cf61b2a8ccc3f50bf5465e3128089085546561838fc0a3270d1c1f1511582ca44528c8c52b0d891e7e30e861307f9120e346845d0f3e120a8c7c61b0b213a363078e8c85c71a4c17186a8a31b188c362518b8d2246128c4c45d08fd461e0f287050225461617286a8a3070c2c7d79181864e1f063be88448ebf1f043af517f8a5e1b1287bc62303a243dc152517d8ada16fa8bdc05522f300740f551778bee17e42dc5175849a20ba8b9c52f02b145c60d2916f84b607823a1c03b0e853fce0208ff2a14f09b4853516d814a028c31e516b86960fea288c5111fa945a67e481eaa2cf140409b516582ca03540895163809e05b437a516186b219ca8afc25303c9153e29683ed0a9d1d0e0618058841308243a187750c5d4576272855aa2b705547f780d91fa9456622385f306b20ff28abd08d225d1f2e3fe87caa2ab046c16e515383da008c059515190361f842c2514f8cfa1a7a8a6c46322971a64339512d8c1a44b28a4c03d00b5451e2338398a2830d9c89bc5690b0944be29a855ea25b0d942e88584a25305d485b51218d86447e0aa81530086023a73fc3f5085138ae2b68590915f1a6425d4895853603d415548878c4a0224121488386f20e2c01646ef80361bba43fc60f0602071413b823090f30c2c8804091808e0242433c6290b4d212671686ab8d5638aa3cfc7af1f16128a355c8af1d661e7c43588671d66447c05480a700de1aac44a8205063e0c3476a46ab90fe221c0388025003201bc6d49121111e1aac27684f11106212443c839b02160d9c73f512180e201bc3308da28f3f3acc3cf889aa07b14cc5f84f1f8fc61d9a758c5930cde0a92746c1c50b193a2e34786a89ce319c415348af9d6621ba43fc4e722411e7e759886f1ce23acc3cf8e87111614c4758868105fe19d4433807100de3a3443f85231002206c35088af111e36a481e8894915f3ac417f86750a4620543fb8e8b0ba6171445788948f3f39c47598f1f110645043cf8e8d10fd1e7e14986750a4a1e7c44a830d22313c7e4338e711d6601c403785290a6644a4102888b1e3e21fa894ceb30d8622544338071003201bc0118da90c0219bc0eb82a4a07b081478fc3e11db13b7e40587b708fd3ac6038806f0c16183c44a8da9111d3aae29d84269d47189c36648af80e201bc30986010aea22ba747c8011cf7206c352486790ce39ea746c61d224539ee7168e719d6621aa728c06b00de188c8974e3189d6122a716c06b00de)) (q (ReplayFast.packedGroup 6 0x4ede29785149ef30a4c0ee8f78a76b038426048e9835223a290dc52324c1423684680b300fe486a9d9c4730a2d48d691a919aa76318649d5c6af273f14d43624cbf997e32da4efd3ab09964eac26c89de94234e7c26584d914214ebe33d9102a75b19ec33b910308f648ba9d2d3a50996136450b53ab995a134c4ee539f940e134c69044c9a73e132426b84cd19dd0fae1f58f4e997f32fc26689e687d73fdc1f58f56a7534ea426a84d9133d4ea65d384db13454e9e9d384d509b227d29d3cce509b62832502c4d509b628124d2d3a7099613644d253a7977e134c4d153a59a4e134c50653a386ce4cca9ccc8cf27314e8634a85baa73f34a450784d119cd13264fb84c914314e765e38bcf099a26ba6f5c4c11bd612ea9cdd27100a944b62b4912ca73314d41c08fcd0926119c29a85630ab605347ab8422a727080c9c953979442148c50153958d06351a9c9c3df0bd94e4605180a106394e3e2b485e6a71b03ec9a14f878a7e3e1a947c67b107a4a3a9aac4e526a94e2e34b85baa71307049be538788be117465c4f8788c23e1a9b7c36926dd4e160ce8535270713942b144559aee11529c0c53d0ac14dfe34986a6a6fb0b9c152537b8d0a1a1c61653798f821b329bbc68f0d4d4dd62788562a6e702942a95371a6e214842918d04a6e334c42928d12a6df0d9c66f536d86ca1754746536b88be118469453238a72123292dd32324b54da6142833ea6cf131c78952f98a464be29b2c6950ce647862bb91e0a6c718741c08420a6c34b8c01652f586ba4bd29afc68125694d761bd8490916722cc25152b58ad2181c95a46e18cf61b82941d2830b0d4d163039344a6b7138486e5359809a35fa95ac5d325694d5e1398228a6ab0ed41ee53538c3a10aa9a8c7470ef14d3e1b4927f23f54d362369040a697183c3038be0a69335dc22846dd8dba1a929a3c5d315f145160e291450d494a2e33b928aa68b1a7c8a2cf2b22894cee3f087b1228a4cec240534385ce0a9a63bc30118ee4402870d0e123f54d061858326a67f235c3eb8544a67b0ed42de533b81d61eea99cc6931fc14cde1ae8428a66b15a42f453339eba44da998c1dd03fd4cbe0648158a263204c2b491308b4f07742d3528d99820c045e85161888e458420147cb8f96179a945d28d1021345e9458d16a65b2e6c0e28b1ea6571b1c32453299bfa0f0a993c369238243842c6516984de45a278ecf1d1f41490e290845f0556165c0759242a64b11b479a5323888a0ffa990c46d0ce54c7e1ef835d08414c761708fbca63703dc0ea82aaa63303140238156a62f1a0c6755315888a0ff27bbc3631eed4c4e2b6930ea5f706c497d53118ada1652987c3b524e9375633f8dd4a61b1a5c982530b8c36468a984c6270a7a466a983c61b0b314c161da85be9a07340c30886091789340e681860b176103160a98157018a023a981c45f1e414c067b684baa5ff09dc1934e2f8cea38ba844c5390c3616443369088a5fb1a0433f8bfaa4b73db41ff925b09894bee12f8214a5f320543e28f20a5ef0d2c1fe5181a3021b3297ac45b09154bce29f919aa5e316fc2dd92ef88960eea922c62124894bb61a58400a5d7046426252e98c4e190a973cad50c1e296a972c2771b254b8e34b85790ce54b8629b8085071e10aa96fc5d1162d4b761ae8490a5b73cac34f52d98ba62bda96bc52b08ca122c4ae92d58696012c1cc513f8cea44fa969c6950ce54b46303860b14ad4ac630392b09f673ecc19452cf8a561194026804909214b361858f36a59709dc79b4d019a5a148c6804ffb8c524a447fd910ea593186c32052318c3e48c2963c64123ae191a962c62704e61912927d24f0975440e3039103226d453e30392910b8a453a961c60f10014b0629085251a194afe94483fea57b1f8c3bd52bb8c521a0c36552b988be421a95bc36921d94ad60e28f2ca567080c12250d58a664352958c60b17394abe6de926ea55b111c32052ab8a66156a954c49f1c3d4a9e3f98790a4ff49fc3f352a5803a35ca3d0c52506021e82951c525102548ee361923aa0f7159c33e907aa54309cc32452218c4e48826decdbd0c9140c68188648a53f1a5c16c529d88d622ba94dc0cd1b960a3a843c679210d4a661ae807308554a5e34a83b5097545062e89140a52b189c32046a789e21a9a910c2730c8d1e861b486090cf220b440892210f421f8c20e822323f545861ab9160a527468c2de864723e22072945c60725154a2605880a525114a462b586290bcd4a3e7518640a51b1f8c8fd4d179a2e183c3068bba9a2f2f6c3088d16a517182c3048bb6a5130a3c93c528784e60902942c6090c0e3462941cf2b0d494a063048607155d49fe3db8486a4fb43b473d527b825e224293cc4470c8904ae0c2812aa4ef18348a852758d2a16e2939c35108860ff2938c04107b949be223863ca4db0c2c60e526b8cf61a0c6ab52699eba161a933c2710c89491e05180a5248d49962eb85cb16c1498e3f18daaa4c31a1429f904ca4bf14dc1c7909aa4bb0c1491b525b815e046292cc0270052086c0588402a4af02b40579246a4ab18a46a55253804e3f52928c383214d493e33685b8a067181c819524d8d0e0c2c366521d8d021a82870c7b70fcd193e223826b248d141e870864d0c9e17b43e58506a1c3205487087c52439492e1ac834b0b21) (q (ReplayFast.packedGroup 6 0x7745de8ba5176e1a9c2748bb31e82268408582e5172a197c330918f06ba0e1c18590ef17620acc28f84cd28f61d62171c2e326722ef2171cae50b9a174c5dc8bb726161a5c57282e317663f845de85d30bae2edc5d291ad0c360d741c38bb12652147c29090cb17690b8e34b82e320c63f845de42e395ca0a5c46182e3292e0b7c5de80490ba6175c5db8ba50ada46b499283791b1e429400294b19fb60152831c9a1052e230c5ca8ae50b9a174c2eb8bb9176e2e942b691ad26164c941ae838717622e0c26c82fd20c552be2bb83b70b7d1b7622e84cb0db952b607d8fbca95719f431486ca86b319b428b851b06b24c528bfc6b122fd52a622283faa94f19c433284bea94b03ec4ae539d934a4e723e9c545026a40743e954a38a6e10aaa50c5750b75527e788848a90831fb4420549d87f21452a4dc6272461526623784c0a92f0b7c7de549585be37d2a3fc5690fca1ff4a3f85869f3f1ac47cf53019eae4c02a3ec04d282144c633b9130a653132ca3e90aa8db71a1c36d8faea3bb35643068d1ea12f05c409e500f8182114a327c175201d18fe84b863f04d617dc223864f043600ac7cf83fca36f101c8ee42c5a36e0f0c994802b058a07baa49c437068e0e920dfc217042606fc2fd519781be465a6bec16d1af952462b785fca91f1e141b85489a9120b72a46c3df0bf5522e2fb83fca9130c0c370548785260ad2a42c627237d3d767ae91c4a9070a4436a548185260c1415a547fa66a07041018240a8fb206ca3dc7b1231138ae30d83871c5551e61ff861d1fed51de0c1831ea8eb09ac0de821aa86716d49e8520984a24822a06c12328194e3e30994329f6302247d853638c0e4e3a99ac607266946be29b93628c9f17dc32751378c0e44da86bc62121ad36b60c18dac817302e48d74e7f8c2e39fa95fc529257d4ece29793b28397188c0e5483181ae3e023a9c04f0ea50c3e0b0830e884b01944184423884a1b0c211540d82be503288ac06522293ede01f8fb6a58719dc96154738a4620427bac04b1eea03faa38c7e10b1951be33f84d30d3d3dde2928f76a8db07042c6508fa11e1a82a35c265221140c68188640850f01fc14354698bfa22d42e1546780d601c4214546580da01c428d5463822a4682a30d3d727c1517e31b9274a8bb198c33280e8a8b7030c04754598ae20dfc2c85289a512328c2928cae925f1484292892ea573148495c4c99993218a464d5457a02200129cac67b272951562d98672a8a706747f7545188be1212a27c307136151360c1831aa88b1a5c2df505d8e8641740e89444839715cc0e58592a897489c2dd86310c72086aa24c1711fa9511e1ff8004a88b186c1228593249215bca1f54438ae6506a990c699264151068b68644a87f09141238283043550ee0ea93eaa0830a5c8205439840a1f22a12c635284a1912a1bc20504514afe2a38890a51314842918c9ea0bb186c82e8743257e3d0c7a7837d2512429479952bfa86e186c82e939f0d624afca1e80051b12236a831c6b10cf63e84412877d10361ec4a1c943b060e418c193543d8c364e7c3338592a8772e148e08b88a8732e5c8e08b9aa86f186c9d5543586fe119c24854338c6217f2920d4190c8d3a76308860b195138fe34a92409c6738cc7688e3f044a3a72a18cfd502a950460389410a85f0c2c1838b6ca85b0c1c17b4b0996121494585542b813e02a414754298b7a4e8442353b382764ecaa13c25f042d452e235914aa83302c4a0c542584be09942fe5423840a0bd2a10c04100b5507e0bc811aa83b09dc10053b985364ee2804c0ad201142e66c490b89b9f45b46e7541b8c36164aa0cc0a5051d41763a1861b0a6a067482e4d9d806a367282ec6c50cce504c82e8596a82f06c410c505d82aa0564833905ca82b05ec7ea541382aa056403686f301b2419c025800528230d2c016540f821e002c3ee540d81a2043aa05c289048d5026134821aa80f4294002540586ae0feaa01c2d905aa05fc08d5325a64a4fda9f4c30127d14c969f09324a5ff0c0497f537381424dca27fc765101a13fc17b53958d0a4e52a00c26d03d94ffe138863ca7fb11241de53fba2da191a747c6751d1d374630d8dd0a7f30bf41838328a7bf15bc30d90c90c0206c49ef53f7852e452a9fac2ff20e94fce1f88420906b20d416953f18c3607442cc53b78a5e11cc09d93b727df4c5428d53b78a5e4edc28b83fd02763d829f6c1390a2d4fae79a93d927d54f0634b93d70ce5468e30d81d12345300e9e08c02a7d703c415353d3860e2f9227ed3d309f94fa613b8226a7cf09dc0fe53e585b24f8e0718672a7c31a6492053df8c0218d410953dd8b2619bc2b8857305564f6e078802ca7b30a6414d802ca7af0a7414f802ca7ab18f432353d386160c3458253d184de07b27e8cfd100093c7633d8f1ca79f3b9c78082f11d2d46fe33d91be8cab195423f4c03989e0c346014d7b860e0bf43678d7b05f14f3644a82ab053200b265fc0fb0559277e4ef8cbea7971a64237829f0ce54f2629c8f11005a03cc24653c7855a0aac14b82e69d57022475548af915e1a6433882d4a78b0c1c17e922305f141de18390769e1b0c1c78653c398860c345fc53c186160c1c5f953bf8eb620fa9dec0db01ba19ca9bdc67b26f542a629d90a8a7770a7c16a4fb18a763ec29dccfd502a1) (ReplayFast.packedGroup 6 0x56c455824d1aca3e14702816502d2380c70f84b50a1e142c9f5811b023e006c15793c103c615d439783590f5a10148074f858a26387c0b68e031bdb476c70847959c4209fe2188053079637b43ca920903f207ec7088e0b1c121c5c6d78e071c26058413f9035001e473a13fcded0f2a48240fd8e091c221c5c70381f91c1636bc70981610182094413f821d0862014c3c8878d0fb21bc47c280670bba239c70647958f2a07e40fd8e111c16382438b8daf1c0e0c8c70947958b3a0f2c06084310f2a40941d35023a04a0ea23cac0c1079610c43ca87a708ad1e561a18e15002a09440608ded04fa08742ce83cb0862415c3f881e10bb6382c2c080410416382410f8e0d11ce17747c28795204537b61e580c1086237b43aa558982fe047c2558e1d079a38823b9c4311c350cc60ad95891c0e1dcc06f811f1c0a059c1988e12ab1305746cb8e04ab0f38840fb95858d8e3822ac1c4b52b031b2470f557f8b460d0c21f83aa80ff01fc0ac51218c3a4482abec2a51f7a55ee02480fea47b48f4666557999620c1c6375577aaee2ffc1868c48aaef0c2c1838bee895b12b42538672a85f50bc5b7830d16fd1ad625884b31f91081e10386b522c955d625c8672aae7045c34c84bea7db14bc9f64e6d8a761082735d0fd1cd524064808e6d081e386a480c415080e3862184c0bf009e049c1e984570f4e1e8c3d487030fba1c7c4808309032155c6a2b91d4a8bf0ecca2f556f889650cc2da802b078555b60af849b022155ae21883c908ad55a600f83bcaacf00740465565880e55842f195638f4a1e5c1f25561880e173aaafc68f294318c4a5047338e6652cc9c7555d82fa1434805544fa89e26caaadc611100106fe0df85fea7a70c2c9e955598c26555e3578928aaab184411754258c265092aa9c2fd14e94c5e3429316aaa318345d2554f86022932aa6c6130c92552e065805c9b5348148838da8aa93184c87255358c261abca9a52f98c124be2969c46325a5551e33a8f36aa8b11742658480aa831884aa055439e263e4c787493b89d6158a42cc85909b224eaaa0c537071a519aa9fc3872425370e035806f1b8524de27591f4925f1af43be93f886570bf4195492d925e24dc291892caa7b027c02a47cb8a5e1ac4244450387c218243e58502aa7701c40358383084554e630e8640aa6f0b947454e638446088473155358a521b12a99c61f0c8154c6309863c9dc70814771552f8cca19bc2dc552d840a2412a95c0a9014e0c6aa94c715026938ce035806f1c65549e70485831c295496294851a9dc718a47714da380e201bc6d1552388c6137c26055218f1a0e9a842c7932109547e3108590a36b14dc1c691b521ad4b6e96d9136aa3b29f42908a78aa371ac4640551980de01c46d45517848a031c0465379860e4de49fc55158ab6544e3618640aa230da489b4f2b9e561622a87c4e50a8e156aa86c44b0d451fbe068816d021d141636f87ee85d70bac282550b833a1572a84d0150f01541e25a93eaa667181c999508f8d02423a8aec54b22b95416a358640aa07136450955018c72190aa7fc69705b953f630c94fb8aea17f22d3c68b0b4d53e65d987330c8553de17e83051e1e0c9c1019286a9eb0c1417e8f36a76b4ed46f554f3838a4692a78c4a9108d53be1ab850f080553b69de802ca01b40348f18514a86f0bfca1b4d81803a3602a75c299054953a63118592a9cf14dc1c6848aa8c35184016546b889a51aa892c30d0d021734a4391251ac1527e1b185250c1a174493e548783ba521a667cb9f199e081462551918d624642459c68511661b3aa2dc539293d00ee01d945aa9cb501c1a58004a9c7238c29884df29c3012c24554df861a0a4c17a54dd88c244f29c7c575271d536e3108598a9b3036406e8516a9af14e4248521388c6484aa6ac6310e2128a66a38a29099a34e21f8c25903c50d6e1f8835aa10b058405f86f69dd709ac10d4ea99e1e0c148424ea19d423aa477581f51d893a8675081fb03ee3ad2750cea103f23a6aa69c537092553461b291c4a99f007c02c41c7806608940e380b8a99b0a8c19f54cb804a0e62a64c0d5021d531e0de8212a98b11148b554c3a5ae146aa5cc01b2971530614982f6a97f05f409e54bd8302047aa5dc6d7102d52e601483988dff057ca5b86ff021952de0918e108f0f1e1c37554b58c461642a59c1b704ce07aaa48cfe3007e028c02a547b82e6054aa0fc0df283d4fae221835107854e061059329852e0b7c02482a68feb167c8b8872f0fea176a992d027074e485e0078015105d434608187d2a1970f24228506386964c5282fc61529213f8630f82409e830fd48064bb781ae04725d9c26f03e1230e2a4855a8b9f10bc22942e38a62485a159c8c315ca0acc17185cf177a174c2eb8bb7174a4c2c8d681d506f24fac5274bb18f8249322e7c2e31d160aca171c2b315ca0b8c32f868f0d2a2ef45d985d30bae2edc5d291ad0c360e1c1ae8bb120be4ca2171c2b315ca0b8c2e78bbd0ba6175c5db8ba50ada4c2c8d6861b070e2ec417389a109b219243208335103a189c2df83d5270246fa2e7c2b315ca0b8c2e78bb70baa4ddc5d245cf913e0b942b6930b235a186c0ea85cf0c92506440e85bf069243441dd45cf8c3646b4985856d113e0f54324881d0b7d0ace57282e316e62ee42e685cf0b92))))) (q (q (q (ReplayFast.packedGroup 6 0x15402e803f00820f1470a95270686386c21881a685df02841774f67815e02841ec91c700b1369e6d38e031e7f02840568055003a56340f54da79b4e0284056917a9b4f369c05081e7020238840178e0f03f620cc7044da7814202b417781ec915f14c42484857893e0ea23fac0ad037207aa3c7c2af03d5180e287860329dd1b4e0db8e0d092a00ac01182571c461b4c6e08e1f093e385c2da876f88960f0a369c24b2b5504860bf81208bb3111470f402f819609840f6802f00a90c26ab587ad0e1100be34b8e0302e2381c9538e21003e00bc01f80412a4e4c4470882bf1c2638547108e1b07a205c470380bf009e032c130805d06120f6470b8431068640d43c5878f0f1a1e0c3eb959d06e23834202890122ee4c542008e1f09ea127c2a243099c36381c71088ab1c3a0f7409385b50766215c71180b30ac210d40be83091c090f2606686a282e317641e481711c2d17661e48e171c421c5c70486d31c350f2601c80c90792387c0bb88ab089202cc13790a30c8d0f262ec83c88c7f1b2471145d9807206e4a1943c99c4600e46d382078d92384a01cce0b1c42032401c8e23040e383c363805d00aa38241e2804103ee0f22103c2071c2e38840fc80c900ba1c5c1e283d71c120f26a9387f48073382c71080c90072383c1038e171e7e017438b83d72a4e4c1c31f42079c4207e40b8c1712b3238720b8ce210192017438b8e1b07b238241e48e1680733884064817100ba386c1ec80391c2d05c61328e0b115603242ec8171066a0ccc169950d115d05c62ec82af1c3a3884455946b1c3e09940648f91043a386c01c8e1708963cfc88695a10d46383470981711c0606a47028499040d176670e8e21115651ac70f82650ede380c24c85d91f22087470d80391c2e112c79f910d2b423834709817103520ac41038e04915f0b4c0b98f490032006ca3588af02350f261e495992b29369e708826d057e45e47a441119b4e044279fc44b019201bc894826b1c2602cc351825902ee05c47018e1f1c0a0ac48348f3f0e0e1cb4ad981a503be07dc7104f3fa2ca3cfc24a8e1d07b23d9c00f92eeab671c5c70447758b36030670d82671c1a019c1308e0f04de388c0278249016202b406084350dee3f143ba901d0c5e178c3648e191c3e154c27a85131c0a41a4ad8c2f1026d461e0b5804f0562002c378905320ae00440f2400b801600348c346d9892a166c1e283b51c2e014c36c55939c4610fc220843b1c2e387c70c938f0a8e3db2953c15f02c2380c1658e1284fb019c2da8e1700a6388405a80a50142028c04f80c92b42386c7038e0f0862092c10f81fb1fd609f40b187551c3e1eb4ac992a6ab5f087c13e55ad859604849f1c0e127c54e461578321272142dea92855285d3060c22490b705d256ae0658e0eab530abc6ef8e109b5f38446d78e08a48f032406583d91f2f1924361856285d314442248183216e35941748e19108e144c92384b31faa17e47cb42e98892060c85b80b504d2013c034842f0dee05141748e1d243212a470a90fd07760d141f2802b2b4f177410d42e9809e049c17455a58b3e3882ad1d54b1c1d503e3d387a30e06503aad0c0cb0165465e7f79196ab3f058412787dcab3b019c12a86f0a0a320dc8285035874e40d42cd85a11c46382c17793d0ab3703041e387a72ac1564e0ad815f02ba380c70284ab01be046a954c18102354a9eab58e1ca13f0f1c3f9ce1500820f1402d47918b42388235ac4351c4506e60d781b9055518fe7068e091c1e08fc10f87908b2b359400e802b037606e431f81b71c1a070405280c90196383c11f821f0d6a0f5c71085952a4e1e460fd8ae88d6b00ac6b283bb0d6a158231fc3d9095a0eec05280588bb30cd470843c986860f2421888ab0bb200e42c18e0f0182069c2d08e0b04de18fc1d28791088e3864ab0909f236d1e4606486a30166380c0bb92a88c7f160c1a1878b0f0646dc31f8e188da707ec01c8e0e8c7f1e443f983c90bb200e42238e0f0bb6167471185a11c1609bc3c688ab0862014c0609593019202cc0ad81750de2093c70941a7a54e0e9a01cce112b3238743e38e150d8e382401c85d9115651ac70f826506860f2421880531aca0cd48ea817102e63814701806501aa127c1d2878b0f061b4c8db81a71c3218fc70645d9ab3238743e38e1506860f24711827f0b3a40d470787910d8e1fcca9385d90d36384419a93c6ab3303241d084c72b320f7402e559980823d22acbc0c108ad0f261e483c72b2b38743e38e14ab27166c0348e1900ce383413f8e232b2309ac223958f8bee18f23a0c21f0e8156361618e10a54f4a9c2ed52a5a54a0162104c2570411562e11982aaa4131114a7751db857e38428e7c347068a385c70a83d700bd46a602886f7105e051400a83e8a04b019c8d44f8583f23882286c0bd02c6085a03fc07f1c1a40dc39787750c5e17742f18e190a263db203fc4490306359413490b701921444703815f1c0612d47f88fcb1ee61434167807f298d1c9621a8e1a842f167c0fc824d0a16019c0068e0d0e4a0784134821d0e5e085c3ba8db18bba18ba285c24d00a220bc7f581a30352087445e8e0c86b3026470d827f1c2e142c6d883591c2536c60b781671c3e144c702450b86a2110c79c8403080a17742298db10fb21eaa1acce1b04fe385c1a8859f0132) (ReplayFast.packedGroup 6 0x35943398575043638340d482f1059608342f18e190e4a235c38a813709ea3d5cac042cb80ca024c067873f208a1c547e28137087e10ec27a8e171eda386213ed58d059509762d785b70ce5026ead383e881270924013809303d6097471182d11c2e09f4049809b019e00446b282af053e1bfc2cd85ad0c76096471093e101c611cc70185531c3e35f4384879310ae0f2c70d46ff81260924327c02703d909760498249004e07ac12e864f1c250b4604982d1206a0a7c13e80930052359412e82551c4638342da85f527c21dba327d1db01250b4604982490597009c0f5427d8126092401381eb012609f4711825d206909f60498249019e009c13e844b089a111c70d8e171c3e386432781f3055e427c1658e03093e35f47b294928597009c04982490c9e07cc6b280e305a20b2c70994750ea5193e13e859b088e38642268e1f0896385c0498249019e009c008821b1c1a0954709831f1b420abc4028e0284fb024c1248021004e0044059821b1c1a095470981ed04fa36ba12dc1ed04b316b4a2a40939c16094c706824d1c1e0964709825b1c46024c12480cf004e00446b2831f0c9e0c6c10d82af053e381c190832f0bea4f9416786ff1c05236e22385f322251fc60b6816902de380c7028ded1c251f5e21a8e1912020fc42f183452ac51e0e0b18f3a8ea7095470647519c2e1d442ce8e208ea3385c1a18431078a0e9c3c687a7103d1cae70a8e17068610c40298071078a369c00884450e56388c0b88e070196568485190ad04c6382c7068e130b460584a90959c8e57111400885db84ca56822e7cda7096655ac70b44b3878a064440f8e1e83230d441e28da71aca565c22c8435080a388c8ac8f390322143c704803f09661dbc9ec8f2e896735942598fb7053619ca1f8cda70613386448085ce832338840fd88ab03820f141eb8e152a4e064470992471b8106466d38323102e1d3c3a887550fe21c7c3d685db032211642cd8e032a0e2402174c44b0022099445595a083ef093405e815f034a0784393872b0e5a1e0c3eb81f71c3e10cc8b1902500d2383470c85f7108e3db424a84f50a8907de22584a929e248641dd8e191c2a0d048db8e20834f09c40b9c0111bbd00e6710803906a20d2470a8e1b084624041e889e8807311240b88e0727fa0eec24a84a9096a387470180391c1616d47118e211156044470d8095886a0252088c011049209440ad409582be013c6d383d3281e115a01cce210222386c22481711c0e00444558039012a0924126815bab42383a04ad3fd0b3611241dd8495096a380c0af80951c26369c81291151c1a0ba470241119c3605c47038449077612d4701815f092a4ff42cd8011013610d47118e210072025470982711b06044204ac2b123d60fc201cc1f703f2382441c8e0e802300441e28f3e8023386c008842f1c3210cc70f81731c2e00e470e83d929e100e60d38e0b1c3600442198e1f0306384c0c08e0302ee381c0be906902e6385c2178e1906a210d47118da7024e3d6438487ad08b210149398f390c6215443b740119c36369c0ad83090072381c0088e1302fe05ec0c18e0320d2387c04a87531c3a12640878db90e111d4e0b98e1707b23cfa04ac0951c36369c0b98e17034e382c0ad80a1024e38741ec88db2a96382489d8e0e8023386c6d38309012a00e470381a71c1601440ad82590022380c0c08f3b1c3d00460d38e0b00a2386c6d3809502b60964378905702e6385c158918703ca12540088f670ea645e60938e1c812b386c6d381731c2e069c70580af00d2019404a8e191c0a0d440bc817b02fa380c7098e1f230e125424c83bb20470f6470e4db98f5a207a6d3c0bf05dd0c262cd81731c2e069c70580af015a369c1eb8e211c2a167c711830902e6385c70d81a71c1601440ad8db927d6125481188d70fba1f5c3d18451080a3ce427a85510a8a387a811c1731c2e0d440d38e0b04b2094c7098e0d02f6060c8ef4db99c36069c705805102b602b470c8901068a11443d387a50f461e143cb87dd236e0f94129824d1c1217747068e0f036208cc10a4da782e6385c05780a1299e0ef2184c06700d23834ac78e1882e705cc79f41b9878e36e20b9ce1b0372380c0bc8e0500ca056c0d38e0b00a205cc70380bf02fe384c12c81811c3e0f1479d41b99c3610c40d38e0b00a2056c0dc8e1d0072381c05f8309093e387c0c1817d1c26381412c80650de21e3479f8d67878a0f6c7108d671c290c2670d80391c0e02fc21881a71c1601440ad80a10612384c0bd8e0500ca369c81186f10f1a0ea4894c3c500b9408e6d38e1b0072381c21880bf034e382c1268e0f2a960f148114da7834e1e4470543099c3600e47038431017e069c70582590f22461a01cc1a7007106e60d381b90072381a0dcce1b017e0c2409381a71c1655b40dc8da69e7f028402e4ea985fa3aa26d3c2b11c251fd670c85f704351b2636186488c0702f4177c1711c0d06e60ad817f02f6060c70190692376387a0d3cf3f05de388c6d380a11c4206e470b859d034d06e63fa82ef1c06013c05681b903da00bc34b85af1c1e3844711825102e2381c05e8da702b602bc6b282bf0576384c6fe8673102e1d348108e190d92387c258860329de143c1dd85f11e720f5c7a15035a3b6384a177cda7014202b417781ed2866166c70b81a79c42)) (q (ReplayFast.packedGroup 6 0x207a089c0df1c06024c067801b014a10b422484431c3e386470d816d00d2369c089902d00b209f4701411381be380c2248e1f0052125424c9023077d043606f8e03009e024c0678029021a10b422484431c3e386470d816d00d2369c37b90530f5a125424c8e1d02260efc1e283d52ac23852089c10d014a006c1d98058821b386c014810d0776037c70181131c3e12a470e82d182e200e40938e068227369c014810d077a166c1dd846f092a037c7018093019e35940b6843320a601940058e051c16039412e410d821a1c243d683c5004205c41eb83d91c0e386c70a8e1d07e2173c707811305d21ad2086c0df1c060434165c15f05dd043606f8e03019e043413ec17107b245e4703411381be380c0278093019e00a413e826104c6097c7058e131c1a05ac03381130b6e1bc215cc70522bd09f601080112b410856013878e82271c0c82b81131ada457a0f1d05302d30abc0f741378e4a388a06fc0df0263028c6ec40e38f2a386a06fc0df1c0a00a4010801104fa382c10a80b3016a0b440988e2301c638640f18e170596381c1e48e0f026e05a470f84b507760f141ac8e20826f0084008821501660b2c70382b90262388c1e48e0f086a0b4405a81371c2609f470580df1c0a0194198850a859704c4711872505950cc60988e2304fa569470542cb81be38140ae827d1c1604c471195a504fa382c06f8e0500ca024c0108011042a02cc05a82d1026e0d1470941e38262388c16880210022085405980b5026e384c13e8e0b01be381403280930b4610fc0b88e0702ba0d12071c011026e384c0718115063d038e0f18e170262388c21d83df05a200840088215016602d409b8e1304fa382c06f8e0501c6024c01483c30b360f9c85b8e1e83c704c4711827d1c16168c25c413185a200840088215016602d409b8e1304fa382c02880df1c0a019407180e1012600a46b281e30bba114c70c850105961d4c33985f5063e383415781150352246c3939057208a1e5c378820d02620cc2165c011026e0b2c70945019aca004407080e3026e384c0f184531c32166c79784b91c2d114e2f982cb0ce5078e16880210022085405980b5026e384c13e8e0b01c6038406f8093005235949ff859b1e5e385c71084b91c32215c1fe840528ee386c15784310796114c61381e289730b440108011042a02cc05a81371c2609f470580df1c0a024c21b83e71c3e12e40ae82ee897301944159325055e56221f3c06502d20d166c1882a866317742ba83e90ede0d1c70b42d18042085413e8e0b059f056c71042cb859e0c7a10ac1371c2609f470582151f0a383c3b18e10842b09f470585b7042a383406f8e0501c60b4470b84490886112c70f851d1c32388c0b485010bc60b2c5ae42d184fa382c2db82151c1a10b402880df1c0a019404980cf05a2388c22684471c3e38640b485012a52235a168c1a9085a037c702809300361c8c2d1872f204a1e4c0b482d11c3e0d1c2228e18842b04dc70982151c220b041984215885a09f4705805101be381403280e10126006c37a86f10dee1cb43ec878d028a026c71183450886385c2d182d1002a1c8c7c28e0f1b62009cac5821485a310b405282d1074d0d1606f8e0500ca024c216827d1c16014437b81450136009c165821a85a30f1402c42cb9c32388c21680650126014437b81450dea1f642ee90c90596140470f84491c2e168c31742cb885a00a400d83e907ce0d1c1a284051c2e38541eb8398813710b4013844b089a111c70b8e1f1c3214041a3809a826f09f4705805101be38140328093019e009c0b382cb0b6e18ec38a8137085a112c22684470dee385c70f8e19028a14048b3834705e20b441f441378c761c5416585b701be38140b3827d1c16019407180e10126008401380111aca12e42cd8f2f1c2e38840ad81371c1a086c3f985dd0bee387c70c843d0a0246a209bc1670126033c01481a905e2409481b8137086e1c9c27a8e19208a100c2ee820c82b700440fc815a8fe7086c2fa85f70ce6549446d44b98c761c5416585b701be38140b3827d1c16038c07080cf0052009c3a984b90fe63864402821b1eae383427a95b08fe700a416584b90dfe385c2db80df1c0a0194049816704fa382c02880e101c61d4c37b8145068e18f402880111aca17741f484f511b619cc2fa87f291b712dc2a944b9859616dc06f8e0500ca024c0b3827d1c16014401480e101c61d4c37b81450c761c5406780271aca387c46d8e190a02459c1788e0d043617d42ee867307d20d1c70b84b90edd236e702880510af100c1fe852d0a2d201602885dd0bee1fce4748e0c8ea735943a98e1f087a10e470b8e190ede236caba47538dfe1cfe3b98e168dff12d43b7463b859616dc06f8e0502ce09f4705805100ca038c07080931aca235c31d8e1f1c3610c42178e171c3212d479793ea8c7710cc70d42cb859616de6d38e1a85a3177410d8e0c8597388c06f8e0502ce09f4705805100ca024c16582d10de21e342db84952b06385cabf87f3222d16deac082d1005237cc70b94bd04fa382c2d1805101be3814032809302ce1bd439682af22be07944158e0d034a3e1470491071c1d0b4607080df088210fc21d8e1f1c2e38647b893ea8597004416586950d2e047a165ce2301be38140b3827d1c16014403280e301c2024c0678029004e) (q (ReplayFast.packedGroup 6 0x46a01cc619048d00be01c8e170ee60bbc04d80c11c46069c2db8095005e382c01c8e1701be380c0278093019e006c0af81728183006c0608f6f1c1d030601c8e17005e382c2d185b7012a037c70180931f0a0b2c060409b812a00bc70580391c2e037c70180930b6e026c71185a3230e384c13180e2813702540178e0b01be380c04980cf04e209ac7098e0d02d60ac481d40958b6e00e470b80df1c06126c70e81131c3e02540af810c812b00bc70580391c2e0514709809504c609a41388e0f1c1a388c03381a90b463e148ba4095892a03940178e0b0262384415781451c2600e470b80110f22026c7c28094813700bc705809b1c0a037c701804f0126009c812882f1c1a069445e895f1c12441c10e832104f6383a098c0391c2e12540178e0b022604c470f41458072385c06f8e03092a00bc70581131c3e0ac4098c131028a388c0d3844d0f22024c0178e0b00420b3c4154145826200bc70580391c2e037c701804f0126168c07286f11056415c7c281e51c1e0694ac240e58226387c04d8e05004200440348e19088a144c9b980b2805f00bc07282671c1a019c04982611c1e180c06f8e0304da384c0b5801b0eea1b6402d40e58226387c01782671c1a09bc711806701260984707860301be380c027826d1c2605ac37b814501ca02c40678027002242f40f140e58136381401c8e1709ea144c4048e18805f386c072802f1c45039604d8e0501ce03940138d6504b500be01c8e1701be009c0f58e21005e09fc7074113804e044c705816904da1e3c0898e0b02d209b406f8e0302da00e470b849f0136381407380e50126033c0138d651afa1c243c985b720a6019c034800f1c1a38641d5859b244e07cc2fc82cd0ce505a62db8e130072385c06780df1c0605a46be87030226382c0b6849f009e024c829959d1c1a099c0d3863e82d3044c70582af01be380c0b680390a7a026c70280e7004e07bc0f591b10ee9044e06f8e0302d20ac40898e1282d300e470b81691c46168c06f8e0302da127c04980cf0b6e002c82941138226383c01c8e1702d2388c2d181ab002256a20d5c0391c2e037c70180cf04be098c7068e1305620ae46be41698226383c06f8e0302da00e470b849f0126033c00882650b6e069c8298169055e0ac47038e1306660c520d3c02700ce01a43fa8e0c82d3044c70785b701be380c0b680391c2e127c04980cf205a414ca5b82af0562069c709411381be380c0b680391c2e127c0278093019e006c30181711c0e044c711816902e740b437b81270f2638746b3805a82d3009c03380691c1a386409bc5f71dd5044e30180df1c0605b401c8e17093e024c2d18f850183409c90b83aa813700e470b87730136384c0898e0f026e00446c180650182382c06f8e0302ca044c707860302d2166c0498f851055026e0898e0f0182382c06f8e030562026a089c1131c46008400882650b6e56840898e2301be380c0b280650072385c0278093085a111c22686f71c32387c70d8793068e127c84f83a482d3037c70180c11c1605a41588e13055e383c09b8011063d05a601c8e170ee6383c04d8e130c06044c71180df1c06059403280391c2e024c067802120a6127c70f8dc1021f1e248b6409b826e180c0898e230182382c06f8e0302ca019401c8e17009e024c0108027002205a47e28807021e1e5c24a849f1c1a387c04d821b016617742fb8e19068e0fa427a937282d300e439f41378c06044c71180c11c16037c70180391c2e09c41358e131c1a0ac43b9810e822700e470b80e30226030470580df1c06098c70982b10b6e04da089c5b70072385c08980e381c6383a089c0df1c06030470581371c220ac4709811302e504de01c8e17087e037c70181650126019402786f70f261bd439680c11c16168c41581e51f0a00540d28e0f074e38241e28838822700e470b843f0182382c2d180df025e380c0b28065009e024c0678d63055e0a7c074845b0b6e1bd437b905310561cb43c984a11f0a079400a81a503560e9c3988e1b07960802060c0270182044c30191d11c1d044e09780c10226009c09b826704da09847068e131c1e05a408741378182193a089c0391c2e037c0108027002210b421f843d1c46387c13781f301660a7c074847308de4dca087c0391c2e037c701806502ca033c04990530936387424f8e1f009e0bc4187810d8aae381a060c0391c2e1dcc06f8039025e030413785b70b5a380c0b280651c2e013c04980cf0052006c01080270022359446b8f63042a35f48b28e1f092a11342a98473278207aa060d45d2a5e16e433680e8812b377c7074039812a166c08682af01be380c01381711c0e057c01c8e130562382c08781eb076a030201cc10f01be380c0b88e0702be00e404a802100220ecc9238e1b1c4202cc6d3827104c609b47118e0f042e382a087c01b00b500e606f8e030036044c709810f0071044e04c80950b36043415780df1c06009c1588e0b0b6a52cc0f59593018100e62168021002200e40598271026d00e692380391c3610cc70f410f84fa016a04ace1b0052044c1e183311c3e12a470e83bd078a125406f8e030126033c010817107ae09f47038e211c2a057c04a810f1c461c2417487ad1c1e12cc1f843319b4e00a408983bd078a0f0c24a80df1c06013c049816d086605c413e8e07281e) (ReplayFast.packedGroup 6 0x131ca5241a5856e12647d74191861a0a4c08584d3224d05ce1028293061a0bfc17a417186164bfa0b5c4cb022505a6155815b86ba51b20a2c35d214d04c61818f1c822711741b4852508fd044618092c2821b006c07880c481cb0fd46f440e3839e03f415540c18c4a3aaa04dc66f0cc20b5204cc2712215024ea27830b061a271203fc07f1da6088c752407f844a088474f402f817e37ba008c1af20a1003ea59881d048900367e481ec8017024c2cd800d00160394707400b9c360034049859b0016385c03f8e231c4222ac00884310796026413780b3088e030470c87a7068e5482006c0930b36002c70b807f1c463884455802f1aca028c0658e0f1c3610c41e5800d1c1616cc00781fb1c12384401f8fe3035e0aec016825920a20d041ab8e15074e38643c6959a801f024c03f8e23001a382c2d985ad1c42032c7078e1b0016385c1e584310b3605c470380111aca003c70195970f4e1eac3c686d70752205c24a95ad1c25003e0068e0b1c42032c7078e1b0016385c1e58431016a024c2cd805302e2381c017815f2b2e1e9c3d587a30f1a1b5c1d380df0752205c00783471c2a384c3ee8e1900821b4ca08400d8016385c7108e1b0196383c05280a31156056c00640938016385c71088ab0126382c04d80a3014a032c0ad8e0f001a386a04dc00b1c2e38840498e0b0b4201fc71188ab002202640718e0e8133382c0058e21115600440fc80990166026c70d40999c4207e40058e170b4201fc71181711c0e09ac1388e0d1c26026481b40e58016385c03f8e231c4222ac00880e381ca386c70c8da708620f2c1a383a70f1a1e9c22890fd012f010402a409380fe388c0b88e0704de2ecc88e93d11fba4a9c706801d1c120154033800b1c2e014c71080b50196383c70d824b043e07ec2188fea801701fc71180930016038c70480971c1616549e840979c4201fc71182e91c1e024c0718e0903f605c470380970f561b5c40b8e130f4e415c301824d034a0a049c881de81c7038c04940978016388403f8e2305d2383c0498e1b0c06112c04b92470779002e710807f1c460ba47078e1b0c0622ac017859b0b6a382c12681f900161d3c3aa90570f5a07840d181a51c1200fc016809786920d4470a8e1907a25582005c10d1c1a01fc71182e91c1e38842da8e0b03f216c42cd80931c3622ac0b88e07005e359404b8e03248e38440888e0903ee002c70e4111807e06c401682a11bf9043603f8e2305d2383c71085b51c1607e4126859b0126180c81b90570e9e1d0470480e3807e491c02d409380fe388c1748e0f0896388445581711c0e0044059824904de09ac1388e0b1c1a384c0fc81a90126166c0f08099a0ae1d3c40b409382e2381c03f8e2304e2384c0b0826b1c1a019c1748e0f1c4209bc70581f900a209243018e1b102e1d3c3a690570fba246c21784330562386470f8e0306a21bfa03fce21115600bc03f859b0b3e16747058e17223a383470d8da7086a0264704803f035e3f7401680a306820d241a880931c2a38641e295648133388403f859d1c2e167c705859b0132028c2ca81ec8133388403f859b0b3a385c70d84351b4e167c705911d1c1a095c455801101260f141eb8e1508ae1f5c3d584430dae428c70781fb2b5d024e02c8fff2ad101fe70d807f1c2e388413f8e0f2a96024c70e807f1c2e388413f8e0f0796369c0b88e0707b6385406f87510f1a387c3d3872b0611024e049839f00fe385c71083cb1b4e10fc02988ab02e255ac3d387ad0f1a0e9c1d48347092e126c70c8e1f1c06038c22281110ded024e03f8e171c4209fc70780cb0796369c21f8627115600442de90a30126026470a83db1c3a55ac3d3878d074e0ea41a384970bb2386204cc07f1c2e189c2de80931c4222ac008827f1c1e032c85183cb1b4e05c470380df0ea21e3470f87a7088a0c22049ce2104fe568a03fc62700fe05c422495130abd01fe71088ab005e359403f80931c1e07e40fd8e0b1c12384401f81af005a0d4c1aa82a104ba19cc0f786990589024e03f88ab0022032c85195871c1501fe455801100fe382c9108e0f0196428a03fc07f1c3e081c2208e21115605c470380110a1a383c13195a080ff22ac08881711c0e024c04c816102ba384c03f8e0481273884455811102e2381c0498e0f0c06043440b8e130e4a085a086c051115600bc3a7874d20ae40840f091711c32068c7048351007e00b2049c8ab0222004406590ad2b4238341318e13021a0ac40498e02821b40dc39387970196043481b8727208a06a4183820d0c5616dc812410d805e00443878e051faa13d42898e190876473c407409782e2381c01788171c263fe4708400d849a10c41e585a12b2e1e9c3c690571b65002e00581711c0e057c12680511c42180c45583d31e76387c1689247001a10d42178e231c3237040c88e1329761eaa006c24d00a237c2005c1711c0e057c12680510c0638840348097001a38641a88443001638741e981272b2e1e9ca079057092a35a40f0400b80d238640328e0500ce383404b81711c0e057c126860307b2211c20f84950b36002c8c38e13055e40a2072c4470bb5038e703816302ba387c8cb8e0481bf10c41e38d5e818310c484f95968137385c705824d1b4e10b43ca8e23089a387c84f87f10f224c9204ac56f0b2d024e01780112b06)))) (q (q (ReplayFast.packedGroup 6 0x1540518fdd013e1b1c83094911c360aec15188d70e2e03a49e58e1da6e61924361855e91af19b446b4e1ba9220a5ca48803f00aa028c7ee869705ae00fca584e198d8e191a70bc6251e85385612c86469c270f9c400479195522ad455591f90f21384601890e69c1f11342a94e0d81ae1ddc08d4e0b85865242704c56302ee156a703cd750ac50596703815d02ca39d2703ce851ce5381630c857d042217f2701c8b51fea0b526aec6751ab937fe223948a81d311cc0744dfd9e9a4e820bdc17b1f0537e67898f1b249937ce6f98a450b8a29026f9c5c90ba62b6a6f8c03d29d937be020839c9bdb11ac25f4c1b9582149455a49bb983637b44e184cb137537b626684d91859306e4dc8c1b09a630926f3ce630015379621b90af2925377e2998649084e031c21041d38c46074c0e588829bab14941b4927f04c1144628891e32aba12326e5c17d088a3f5c01490a49b6f199433785ba8843109c8e684209b6736cc68c861117b936ce307860d177936c69a58bdd0c1635626d7c60f0c1a0aca6d3c44722d53686a73866d21ad12ce259832885f3080c17c4d83860a379c7bc4d7d8cee4cca458c305116135b64ba860d12f935a65ff860d17ed359e00c94ca8cfb19f42e686a09acb0c1c5764d639546173451a4217888e085a6afc30505263c4c91b9127104a048c0b1940d0efa1c0c193871d017a063269ac44707f533862a69572847f01ac11f4c278636098c9334aed86522bb46b041d383a6164259cc11501d1281659c8a049767080c9c74b398ba6175c64b4a05a5be2c820e9d09903a616624f6c30b1f6505060a0895f860e0c3453048ed88c623f2474c185200d236e182883a91af03a48f0400d8cde003220dc46b0835230e4f8860713e91cfe6598629196918ee31d90aa8837106c28a44bd8a8e4aaa20dc46b097a2242209c3070dc1103620684130836395a382d4c105ea1cfc38290368243038409048bd8cde19943358671037a512a1d3c3a70a35219e1868fae8d6b183435a45db8d06176a42bc0bf2ad520d63059436905f148ca6e482b8a52230a40fc435201d1dce0138772902f1884854480f89d64e6221bc437232506e621881b8901318947cf42238d2a088a403c0cb2549201629b935c8feb18746fc47f385123f823f8c695295d1f6630f940a8faf14ac84947c18d5e546a3ddc61329a91eae23194e282f305e47f842658d5e1ac422690951eda001413288ab030656823cacde50d6200143578f6c8f27181c9d647918cf237523c7c6791dbd1e1e30f943e8eeb1834945477380364eda3b1c6851f0d1d5630693268ea714949a7475185fa50b23a7c52d27e516ce358914a899316cc264474d853a4b8a3a0c5d124c91cfe0b294c88e63198c901472f8c3618dc1d992928e5703e407991e08e4f1eec2c644e3969a174c69a42bd89c60af447647258c3e37fa391c3050df51c5634594868e1f0a3487c47098a72484a37fc53105791bee1498f9c8deb19e485846f18d0a0c1c6c587c10d9d1b663f085650b091b5e29a8f8e8da71a541da924e8d6b149495b46898a4a44fa327c3b50d2a118c25d463f8cea48ba084c5352a15041608481052025169e2b385a68c772bb49fc462f8a66157a2d2c5670b8e1692301c4d5293d17e63588465259e35fa2fac3950736011c7a745f3906a04622f4c6070c1e2e822edc56b10cd15462a893ec8bb319dc33c8ce28b9f07449e345b78706463a2d9c5b3099e28122d9c5b309a6136467045b393d6132c4f64595aa0a192228ec06720b5143623284df0a8e4afc7aa834b097b3f2c25e450b8982035c6f5426d8a6a158a006c2d705b209b4006450585c237d2280c2e5054a199435444b98ace09821a7c4e30ee10af623190dd0916012c1cc8029069e0d2c1a484bb098206047fc8119057a00148a644b39f4e0ad204ac61501291286149880c86df00d41b7878700ed112e2b286531d4617f2221c0e50cda3d0219ec285067909c61388183063e14d40aa815901b2419c036851108961a5c2218497852e19ca229c5252099112e226954927fd110e01e91e0887f0a8c16c443b82be063221cc883231d10b62b386890cb9107e23283f5201a12421f8c60727450fa61c194da87cf0f9c52582fd14910f9e18082ff14e50f2e2228216874f04f40a1817d0a290d8e1d3836316790f0e6fe83ba877f007401380fe8757028c6e5436396720e9c1b18b30875303dc07891e0874f47b459c438f885614b4201842281df11f407743598872438a1aac1550086054a1a9c049008a055a1a2d4870a0a169a198c5e9226a0bd218ac297061f41049b043098c3e4642178d09929690bbe06c813e85d3010c04642d18c2218345e842cf8c2e4662166c02b0426086413591d8859700d405b90d302690ae630f91208563009c00d81d680b700fc02d42818c3a3c9213fc607226109f692a8d4c84f7184ca6a938f1e7245da137c61f20b109a631a8db684cf4f64155426186d2471212fc38f23850976318953884b74ca4a4a4257839e093607b82aa8493174c0e2860f04ee161c3f487390401088e2bb83b70b71087e1da917c842f0d2c201421585fa29f203fc07f1c9238d410f8e44841b02b40f6420785120ce20fbc253204907ce23194e683cb0a6c07890f083c70e04a6941e18cda463a0efc6230b2d06ae37d80ec834f) (ReplayFast.packedGroup 6 0x335c7b187d28c5b27c40c88fab19d113fe856866b271912f614986811e2625546fc863b224e109440d844102c6048c0c881030eca2c4c3e9875085e71d5c869816b100e2494179442585263c4c4aa8df90c76449c40d882508821d943be94df0ea2362c125842485e714d414986812a920bcc4ec8c91193613640c886071e26255478e9127020e38bc40d8441020614843b287d329810bce14982f3123e247467289eb0c0e15a425e84c709fe1b6c09389ec89ff064414986810cea14f42ae92ab030a33549bc8fa9116220ec2918441104e434225ec19105261a0433a8f1312aa37e431d810710361104316818909fe4cfa179c2930cea0bcc26384d9274e13243c988c30b8a27cc87e85210a4a27bc25e89e885e70bcc4aa49258a6a1a0433a90e305fa3ecc30f84892a921ac464d8c950ad2117c250928e900f338c8208c97124e249429a954919ea27c434084d9032225546fc863b1abe058c220862d03122c4c99f4757862e434c0b58c590a6a1a04aa48c5d0c0e1d5c3d0cb81256a2c1a3abcc5d0c3e1b1432f86670d6200141ef8f6d1ff6316c2df875701ce201c1204413811214ec0aa416b981a434c5f2816b0a722fd45f28fa708260bce8d9863a82d7301c5fa82fd0cea14d4aa48c0f0c0e0bcc35891d305022dc460287a10a4a0f7c7aa816a85e7181c60382fd0cf619d460590e705e641347178c050a7a435288ec10b05260c3488e8f9ca1bb0c3478c904f21ba3eba88ec7590db61d9486ec53d21ba530288bc10b0a7e1b6a86ec12f23c91f1e07d846529ae1f1ca52475f98be33c407d8539182227dc81a848d098e1d7c7d58cee8ebf0c343b1875f0df5109605e84249f4f03ec29c8fa713694096a5994289f4f131c86e90248bb30c34149868719ee339c2ec845f0a424ae47988801102a3e9c2b4883d209e33eca6f86170406112a0fbc30d052619ec6fc8f1324ba206c40c882512aa058c3b28fa50efa1104a6f82b51b1602f40fb5115953613648fb51138d5e3c9a885cc0709b226d27aec4c71eba469a7f0cfe1153543f63438801209a1d6441e853d056a0adc36681d90202189c6fe5053a1c643f426c9052a1fb276487ac2fd138d439e60385211815438e62982fd1921434e9e98bf527a60c3461f5027a04e1c4285ec677226542de0e2907aa163013478850af8a3e5522856cfb30e4a3bd2679c5cd19e542a61029334a13f174c51a50259822134c6044efb88c64d9277bc52315313b7e2488edf08d2119c0e781c900593bd6aa99025187d393e05280af0341392e7278ef50812101c7254ef59dea10547264e4f9c9e3bec2078ef69f0b3e140ab509583923c42849c53901f605bc70f91f5009a451a834ccf713e2134c674505b89a6335a82cd2630ecd414e62f82fd1939410662c82fd192d40ee1028ea89f673ecc61f8301170140d607d90348f8f1f1c3a18feea06b19c49a1502d877e0aaa710c19f0ac51ce60e2920b04ee1fa439c8e20a053553c5434cd98a42149466c5027908e170a812c2fd150d408e3079550a04318343038cdca027149454c416b902220543d9904f2026323c64e816b1925404e80982051e1e3044602816b1811404e66e8cfb02d633b2807c1c12349403693984c4a00f552462e4fff8c3a3e7a7fcc5d3160d3fd614b83c29fe31ad49154e7b89b239ea7f5c08b003e3d5a7f1c57528d13f862908a9e9f97189404482449f931a046ae4f2185fe508a405c5d30b8a2cca3e8c56907c21f4440587fd0f9a40cc1768f2085e715a41f0845f06d2149417e908726664be4914869d05e539ee35a8e7a9f670bfc17e8b929f4f339c9b78cf681d303a4a4e802c9f1f1e643394f8786d232427c2d44902b13e0e30e8f429eff0dec3b04e1b81ee4f6a1f6c0891d460a0c145853b129a055c70d80c107de0fb43c3802728913dee0f3938a9ee3035c08d4f67a7c6046a37ac45d0de93d960e886231d613d8e30694729ebb14f40844f5988ba128276fcedf05553d3e07d907f0ce2535a0b7c0fb20fe19c42464107820e05bc8934f259e4a0aaa7a6c4f11f713d2e0a787be8f1f11743c746ad85ca1ab279dc5c90b813c9633891f49e4714ac87a4f1b9efe13b433191f49dd703547754f0989ea0fea775c4f5026931de3078c769dbf19c42484ed38a7a46fa755c0fb1c3d3a96338907e9d47022431282469d3f18342b38f5c9d0b03ec73894d69ceb14c42ad4e738c0e4cea49dc5311275398e17f8a5c9caf19bc332866b0ce216fc8b4952e9c9301347a54e4585fe293271ac5fb0c0209aca634e2398a217446324e218b923c2270fc53909253876330866309de3dea6fdd1371bf64d8a70dc06d24651d2e0e2874b1069037e20a8035078e0d0c06f950906e1143e287844528090bbe0368f23027e0bba70ccad10a7e2b2270ac69909824684334867111ad35de33b86791a6d01e6217840908a235dc03c4e0d8c3e1922705c4eb0a62124a46bd32128c10aee2308cae827f1ac433980e988e611c401640e781ce52441648e0b007e01540518fdd013e1b1c0d782a701ae383401690612699039e862803f00aa1b1ca48809f01463f7470d82bb01d206bc83082a301421c5c70a80e7005a11c47f7813e86af0d5c82040e9a922386c15d803f00aa028c7ee809f0d8e1c5c0d78e1920c20964074802d269a11c470e40e9807e)) (q (ReplayFast.packedGroup 6 0xa2c25d44e3851e1b140e7851f055603ac17492b30d361ec43fc84811ed6138c2f593351a55130e302861f0b5d12f614b82c322920a9a03ec297095a065434b807d100e0b7203ec131095a18c431c8637032a22ac08a8117095e02cca2286670af247848ab828122b23d5410d807d0977345c2d7407d8c3e01f40e78244826312b43138195052e3b4c3988131058616d426141318c6e18e4313869711561b24059811702620b72256c1951156088c25d95392a2612b42a5854d0a8e12a42ab92750b7a190432385790c0a187c85180c70b5e386c0ac44ad852e12ec34b869b181607a425684bd05ae0a9c3bb831a897b544c1118117095e49d4333848924821e7c32395710abd12b6111869705860afc25e85b9095a0ee4a034c0b8976544c14b86970b7a4e84257866705ba12243238df70abd16be855869b0cea206c5aa85af1ed630168ff8aa1a8e62ae22d7d1f91c2512f633685af098912ee0ca95150a9a301434b829703d22a842de426388c61a5c25d9573076e3cbc0598d89280d0656263869702d6098c31b8639032a118c4768baf19c215dc3f883b72a460c6c16494e525a5065660882630c6218e431b8627098e05ac502867511564e9c60581950a7a15342a3919b016620f478c84bd0d86147c29a864910024244aa744bd82d622ac2b1819b221241842ca84892052316a0cac4c702d6098c3188c11274e302c14b86390c6e189c34e8a050d2e19d445586c90166045c67084bd098619a42da819505ba147c29a83031dea4122605d0210c12336a131c4c7193a153413181e9180b190432386bf0d8647542b14263898e05ac1118baf052e32742a3854d0a7a304450286970b7a302c9d084b50aca199c16e83031f8220f413186410c8e1b0c900856284c71a6c33a82630f42190c82984890c0a4ea46028800975f1eac5d74c9d898e54520cac4c70cea15742448185032a4ea468b90291fc220043e38779060e0cb45834c05980a2cac1248ce298bf53842464c5b8c0a1b0c40a856303361762194c329064e06141398f968e6318e431b88ab0d9202cc08b8ce1098616d439846c9a3e61b242ad4c118bae174426a8b4882d722ac0b54c0b898e36dc2de91ef2a2905ae30e816b2555301e29189f8980b135466c479f8f3e19025d7c39911d92a8629e84b529112a7e31c80b2876718dc1d985bc900f189c098429d804e0a7416a880705b12a6e71080b2953303640a149ef8a7e46524f5c2df2959249e29c867127ae0e2484d49258a8e4a7248fc0f50059247613b8d8a91d314a42b148c389a6132c50448b18cda16ea41fc5211595209ea0f82dc900f0c4c08d480381ae0b623e8d24d258a4d023afc46d26c9176677b8a9e895b13cc256927482a7040c55385d90206317c67b862d1822054c67380fb0e86514a0a9c5352a9233ec2b489f7166e06741498677061a1a1c3af81530ece1d6c40182b70df6521c22d845f020233bc67c8cf11eaa151c34a862f2019054eaa48cfb20ea537c0978203040a054c5d782a30fe51d7e29a954919f6067433b82ff175e0a248e990730d62406c678808908be1f4466f45d9820633dc3af86770bb2131c5538c5f193a0bf4608830d0d0e14d43e38807020e339a403c5250a42337c7ff8cf08f8f20ec474904c8bb3040c2ec8aa68ebf1834303860f19be33ec8898bae8bb3040c64e8c5f182214d4aa48cfb0bb21f1c3af45d999ee181c17e82930cee0c3467385d919e21ac48e98281175e337c29291188eaf49ec83a46cf8c3a4a3a0b5c5950c75040e0b5875702062a8453a830d0d9e14f484f91a6888714c4221471d86ba1b6e26f88ec8d9f14c44b98191153a110e26f855a820705ac88a8757020605ac855881b154229d41868f1d0c4e48c454d87651c8a293483a94df040a4b0c0978203154a3f842219012897b151c6f644b38d5e1222081c16b097a298c77a90d3020629d4543853115420a4c2638681096606142ae853d234e1b3c8c186db0b8a174c41e883f017a209c09387650eb60634a6f82b5100e1c72259c293098e1a0457689ed26f23ea425985c50a7a189c080849903b22a8c6fe8a9c8fa71194a6141039dea29d45508a870a62040a25ec16b097a1d5c77a90d30fa629d2403d057206d1f4e2638a9b15422a1c26c84cb100e061431d8a99202618343e9480785261a041948aed1f5212cc3bc85c50ba61d9438247d38cea200479b904b107a09cc29e924d0aba189c3d0c6c30c851d5e0b58a62897b05ac25e8a628c7714cc2b144bd9dea434c53a8a87097a2a6a316d043218625140c1921489ff14ecaa442f38c0e51fa0b5c16b0a6a0674aa482f309fe1d4431644ff8d020674181830d20e631643d08c5c85e705ac29a82f32a923034607867b09fe0c0c7d3862c89ff06748398b71256a2bd2179c16b05e61a0431d819d0a6a13fc3a8c4c70ac513fe27f89548c77067429a8c590c760c0c8398b81160e4ad4803463b8c5a3fe47ae462d8dc213fe29e921485e705ac0ce8535181a19ec179830320e62dc457a92b52a92303a179c67b180e067457a85d3234e3d7429e8ff10c5e30120b5c16b0eae434c17984ff0c5a27640c88fab192518b629c862d02061096263810781f640d48fa4103852619d478989551bf218ec212912710362d5429e8107088206140c881030eca1574317875109be) (q (ReplayFast.packedGroup 6 0x4430d86491b7a316c147c0cb051d316e62d80109107186c324801b0d8e220a66bc531015e11340d0855e9447186ca9c91bd0a66288c66b84472a9240c266bc2891fa20a02511d1bd051254e48d6930b0c6e0df41408a23280d3356a0c903096c3004430d8b60993b1abc1404c5b84b61c3e38780548edf1dbc9cd44878f6220042438d028edf1dbc32048838c36166645585992886220a0f4c6970c7207a42dd4c0b87ae039c8be408b81160c949fd4b9f94b218445584b9d8d32118c1e44b6781ae0aaa5b0c05b2842166258ed3d12236190a1c7c38f255a108a575c57309c52a7e41c90f89447186c36090a5184e43e421382372011282e49d86490c8e0eaca9848c39186540c691491f8602295a476c8ed1a4a134c50548ed89b2132c50a48ad8a4a2ac2413d5390c3a4abc6ef480b973a0bfc6244807973e0bfc62547419f124f2a20bc0eb1159009e1bb93c88023004401384170c4e09b614e867b100e1d042e68cc9190a0c1c9bc8f1d030a2b4c263826c8e8319ec5878b21060e0bf43668f1d108a131c3a048078cf617142e98b1113262c8c1838f1d26f213640c2893b16951d063be8328882f004401395390c82191c30286130c3e08b6a1382730cea42e420b8741100e17346648c851aaa08b45ec4807961e2c845b08b6315d20c1c77144178cea17142e98b3f16222c8c5b38aeb045b0c1c6c582fd1e6e08143bc8ee10e8e105c11645f59992173459045b58056007c0eb40278bea004414e826f004e0b7ca4a94970b6a1b1c82147f18036023a3e9c4d91a6617345a447ab9322173451145f585be081c2fa479fa3ca11142d947419a2a173459e45f585be5254a4b85f506764e0434c819390620b4a09cc1930a5e04e488f455188d61542398c19306750a763a0880b0e8233cc598422384462c1a008c01104de0a72013c8ab1276009c171429da92a0a7402d46a3915654e48de8637050917d614b82df292a4e0416a45b5877e525412d81d68b67119429585af874e036428d43b98c6e0ee42dc4557851a192214ec69711560b7ca4a825b05624e040eb91e1261a0a72288c61d1fd6377a261c8ab0ac2545436481970c6e2a7a25dc5210a4a2cea1eec52315710c6e31b85b88263184c3188640804f067c1998dc10c8d004601380110636130c14b88ab01fa03d48f0869704c612ec09883b509c24b4ca2f94e507b9130e18d8297004e004434b84c304c604c423184e1079104c649d871b016218dc09844c3804e00443368936897703f46c480548957038c84a43c98ce61b04246431b804e0b8c00842638d62119433942599e224f020cac389007a124a0c0c01d039e0aac03ec0430f0d009e008807d032a096401386370c7255bc18d84c70a7a5212013c259052e065431c8637002201f434b944d05ba06042a9811b0d6214a4013801b01ae12248374259852e065431c86370c4e004403e88ab22ae098c26384ab002201f40ca829704c60f2426386370c7218c42ac8d7108e612247c8825888e71ac400290c528f1096645586370c72455c3188e0d237a418412c84bb08e211cc1fe90970a310f26008807d032a0a5c13184c7115618dc31c91570c4e1a5c1e484ab8abe14a478e91bf09560b2429f8a8e89570c1c25643c9852e22ac6b882dd079220c47c08e0d20e1098e31c863711561b242b082630d460264ab794fe863701f4455816b07ba49c46f786ef069601541a680a126e614a418d42638d924e6a0cac8ab0c8e190430f9009283206540f495a0832b004432086c311561a5c03e95390c8e187c8049419032a157c30982970b7a16ec939866d04c50b2658e85d31975098e2a98da5104e146a0cac297221a033485181a105ba507c086811a80fb22ac1da84e507ba49c40b58def0dde015401587f108da032c70a906105924d92008c07d0956098c008853d0c4e18dc29891bf098e05ac84985110fa638242a9401184c614c414b807d0d2e1a6c4559539032a07a40f381310c821afc0084263895614f403e8263290a01f434b819503d2544c34d84f302623cfc45580b3213a191a255c5570c7218dc31384c300fa28144558e75098e3c748df8307095646f431791571f22202425644ab940a01f426185570c6e18c473a84c72156206c3f086271e3a0c1c1818b550a620a5c255941f29fe16bc35894468b5f14c412c846908ca51242af44ab940a19d48f283ff1c46001424484ab060242b42eb8ae08b5b134c26d8c548aaf0c6434b807d032a07a409881e72a72130c29882970d3622ac008cff50b7219b42bb84e309224f1ca5c801089c703f448f44c380fa1a6c27986c900b912f629c866d0e561232256ca7b0a7e29f2255cd1728e62e245868c5726da31fa252ca310ba629fa18dc5530166158c0cd83a684c7304413185d319d2132c6714263965a132c59541958b7a36dc2dd8667078602c4098c0a5258d01f609886390c6e189c14b807d032a22ac8df853d09be098a111c5d1161d04c603e82230f56137c4769539073101f625686370c7204c414b807d0a9a12ac25284bd04b2418418d90a1000912f631c82970d2e467a03ec297095a18c434b807d0b6a16b42d984bd098a19a42369161098618742fa87f4898722ac14b807d03ce12b42d686970b6a12f4262866911ae116c2d986310c7218dc313819522ae130c32490d909c6) (ReplayFast.packedGroup 6 0xeac58785c516210eae2e985cd19090c6e30e91bd1e6640c432080af088e25140024195820605f40ca861b0c82220c8b68054832b040c0be8195063624ec72783ab1f22282a0cac103063614c4275893b032a067c02a431b82fa209c18d86a30fa61eaa351c5c50ba62d2c26c899286370c6c47486a2863720742e685c50635207652085d315a51e5648f8a908beb17d42e285d316451cbe52c82ff15011b2652c830115251a8e89f8b9f0b9a28dc3048a4281170114045431b8d9e2c3a0bec103063605f234ec0fb1d0a11ce153831d87120ddc9ec42658d2a0ed427084630a164d6a0bec6c904ca147c35d831d020605f4263855b0ac61b5c29e81850336131c008869b27360ed44dd89ed13bd0b266d289b285731494652417d82060c7415c817d17de0b2215cc47305710b2685588250efa206478c867b04ca147c35d831d11561b3437086270a7a191c8978273283240240cd832721460b2494445158aa211ac9d992ea859316f4939851484cb0c7429a8103002222ac164861b0e5e4c2c87c86411b7a455c40e82650d890b2618e85350592131c0b585630dae345c0cd869d098e040c008869b0cea4e6c1da89bb134a277c180879489870bfc4ce42c982060c740be82b91a2e004434d82e7062e2fbc77884e50cf638bc261870f160a0b2417f819113390ae6455861d2a7205ac8de8f331b7a18dc27290090d62154c8ab417d863a040c90a853d033a0044455831f237e1b8431383030c82191c15c817d067a0ecc2a492531ae511ce90a861d2a723ccc3518637030611ca236c46d1bd52bc633893b495d70a9415680f727b12b8670d82aa9163386c9ec82a68a2b145433188b08b97172c17f8af0863f028c05080a503320c7c19e470f8e1e0c0417e8b6c8e1f2f8c17f8b6e89870c0417e8ae087732a2c2928a88863b040c18d84c30772147c08180110e1e186c39791ad0c9236f4804831d29ca43ba387c3b90e1e23a651185d30a211c3e261816b098e54e43138bef1e39130e081831b0772130c51185d30a221b2630d8639a6564c2a288cabb0a4a2aba261c8ab0c3a14421dcc70f07ce130c3878ddf002222ac1dc867b235a0d74081872f248a38ac30d8ded0c4e18e40598649019a2bac26386c911d2154a575c0110cea3e8489f8f1d10362bac6e390769bdb4b242614ddf8c3640243244dc78f6220048c48d028e1f130c08191ad07161c3a6b1cd63172d36964f2899d02e627126c4cd8916f2181c5bd4d898c16183c61b4d63988605cc65a4a3b988205cc65444c38986004434d82e71475357e2f492b119953556024802c947734942618d551abe1a04008867507ce050425283171c5e20047748293098e1d6441e82b521fa06940fc8a3a9aab00442618d2504e60f9c0a084a5284e0c5caa38ed5152a0814525431b89d624ec6ba831a97df00445f784fc960b2c142e98c4899f30a946aa82a697df174cabb44c39abe34945f78d630d0219d44008e2f107a131c67c84c29a4b4b449734bef9ac6040c6af8d2517dd358e25286cf05fe174c52b4d5f802228bc2e98a6c9aab0ac4abd4ae195c2174c5c545119f3e46f4a9c8dbd051a18dc2884d33853240b2692cd172a7218dc8de828d0c0a3e7c6de88ab0a2314440594bef8cea200440d8681002222ac6928bef103a0ecc14281970676060c9b384c29a4b19d4400883d066a38bc26384c30ac614f48ce951297df004445582a5055a19ac332866f0532395c1d78df08a2318746ef819728f214443174af180222bc42e98bee9a47004496c8c148637257449d82e30a62382449b88e30e363f4c331866d063533e6984864699eb299c2928a649447288c51c421f8d2a087a2e5c01116f2174c56f429d80224d1c60f410382060a742e581031ac5172e081829d0b9530367b28a2d84de0b9a456c8ad1579172e2e585d702062902221c54708850a7682e829c83ef14e407d943502de12342348f348207040c51681f696a716cc4ae4a05940a2e943048bac940b182c3088cdc8f2b0c2c3e341f783ee33d21e6c6251b8d088e1bf829909c507de5a991a302062d4c2cd826f0ba20044abb83170c3e175c6068223140a0bf40fb83cd0f2a24a25a9c10316a628b600885310c36516498591ad115607343628a2d09c6197c4718c5a975f238c5d783b70a1533c65658523155d2d4e0818cf10bae17447d58b53099e17442eb8c0d1e263e4c6914cf18ba2175c51f4af584ee4d021dcd30b039a46b402688ab0ada1a5467883b9062e5394339846f20a12a7e27e86cc874f14a41d3410382062a7c9854a2d903a54040f546cf85fe28b2081c10304de166c57a410380221a6c367810296930bf41808b8a8d9f175c67c8c0d1692088c1498b6315d219d4691830d0eca446436785251679348e5748b6302e6088a67dc2052a852bd657a8a0499f3004434d85d1020533d60088cf38d36040a606c01115fa175c6064a0989b613545044c118a4230ba57ac0110d36040c2eb8c1104462bd417e81f695eb004457a85d115f933c64558e57076e4f62673c0d72551338e727856099bf0df4a8f4cd9808a01240ac4c5b8ada45f41a492f096c3118c2b693f695d73a741598609174124967aa92731249288e2928a36811b15c45754011802222ac30d8b610c92316c0e981cb0516288c00d81e503a20234902878698b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ca23cc61f06b61a0434d82e7001e1a7c40d87e1234a07049e382a50cd60a643c38043125236fa1adc6070d021a6c173800f06b63c4c96d934510320d740e08e8526fa19c433582910cca19bc14d8ee1050211e428a925b1476003c34092db06ba3a149a281c10c0e2fac48f8fc9125a3e8c57544799e2620647d2881b0eca1a049a2860716fe3f2423c8723235607145854a3b9fe211e47398fc886b71a0434d82e7001e1a7c770881b0fc21d943d887f9234a070465f93c701d60d6c76981c5172e3fc45ca435b801e46940e08cbf226e0d7434d84050a761874a338d6315d645040d68153265a0d6c51d4ee1801e1a6c340861f0d3e206c3f091a503824df476ac66b273d3b4e58d8ff1163120264948669092238c48a444fb99ea202427d4e9d840a18a499a4e758c3a1f425f7cbef15a9333e64f83e1195d2bc63328af0947728ec30e8e6d07be4d8c8198629199d39ce17e8301170531c65ca82ff1881247e789881b0eca247c5e191ab18e139167e488e919e138ae3328af1075a4f625d7c9a9235627422c9c69508c6137c5d7412d9ca2188c2c9866f1c350416082812c9c472de435a8b729c4307041ae8dce976f0c04528411f823e3dcc5db947a9c374c6c9ee4e1583ca074a709c2fd14bd31e65e591ab18f1384686b9541011a46d2178c89505e2077c33780e284bf19c412f4df9817638426f8c0bf1be137b605f8dec8d3b389434e41f79c4a07da6fbc5791ef505be29c816e8ee700a43b94d778d82504a66fc57119bd1a2e33a8d7682430b1c0904105809e04120d2c68503490d163458344857b1a4415e40ef852e55f201bc03701dd10b633b842c883f14b420f4a29817a567a017c163005d140e291850291db23b45144df18862432a6f6c163031d1dd6292877485e339441784ddfa8762baa6e7cfcb27263ec26e3c04b1b7d369653c82ff14a1363e52d82ff150534ae8fe8a7a99230c0417e899a988b311426c84d513b131164ee84db19212fae5f58b9705fe310a5f5c30105fa2e125ccc97105fa25ba5c3cd2b151a134c4b84b7f97d61a7c40c8fa510361c3c1f386bb0cea4b6c9a2856906ba07047a78b8716fe0bfc6218d8f18892dfe33a872317323d645bf4b8787ce2fac96d835d268a07047a785690d3e20647d2881b0e1e1aec33a830105fa1c8c5c38d8f88ba520c7394ba19ae62e8417f8c4c9ae70c0417e8b8e9a570c044b584d314a5348e5448301149d33ee54a830114b531ae63584cb09b22732635c9cb09a631aa671c2fd12de134c53d4beb8cfe1a0497e82fd17d530366068a8899af2a54642c2fd1505304626d84cf142d303617e8a7697df003c5598ff1157d2e7e30f89288a2b3d5493985148f3f16cc1fe80af0ffe1e7a496c51f28ca24b25c6c695076a118c2708dea969355dc307942e964728b47184b1182820c9a51dca3b1729056e0ad8e8488f319d42b4910308f21b52582ce251e9e0c7483f480583820a8c96e858c89f7299c2908a6a88db19c4402825e85eb19d434f881b0eca203417b82f509f608145bb43b780520edc236425f8532138c12f93d88e472e5c5c28bbf0e46268a37dc30d0df50aee15d8cac94b32b3c2918ab2945b0e241bb84e31e2224da505c00f0c7d27e667d830514a61bec4b546cf8d9e28c24f6c19d0a6a514c06c8154934b29fc17f8a568aef29fc17e8a9088e314c4132429d8a720a721d7c1470ac10d6e2bb83af06ea11c41ad481d89ca207209cc0a1027125564fc84d319f9251629e9296923f18a46fc45158a8e1452474c5471eaa338c1fe488389d620ae90788cf10562d4c1bb83fc8c9f1384327481d88d6151c94b47d3946e148c51e4791957e149455943dd8d7647e41ee879082fb2aecaa28ac4820719fc3408c28801f040c008869b115605f400787d3145a1a723e9c7d3001e05f430f826f1c1a1904818828b19ad202e27090ce900f0e1c98347d3820605f4007826f0fa61b1c706817c8fa7004434d88ab26fa0a6472b83af09c64f1a3d5c3890092124a007c00f02fa187c3d5826f1c1a474c320828324de3f423d5c17d2346003c008869b04de0c5c5f784a5a3a607ae1738ddc801f003c0be828b1c19003e0be800f094a07ac1d9c4c702d507ae13783b303d51296252800f1b1e0a02007c17d04de003c1d9c0110d361b82007c01102fa187c08184a5001e19ec057826f115617d41d984c70c823d4c3138561030a4de41d543b382fa040c2528011001e09bc0f5c5f50cf63e84412877d1c1a09cc6c583aa801f02c430f86370766191c0f59567001d12960be80110d36303425246e185ce3d92252c6e102fa1eac33d861f17de383432082730c4e1a6c78e86cd13be21143be84a48f5709bc0be44a59b161292370c17d0c3e1b848d190308dc305f430f903102fa040c008869b0d2a0ed472b826f05ce0a9c15283bf039e3c5407f850b01ae131c262853d17de1b8225fc80706020bf45c643d5897e0f5426246a3a58233fc2918d2a8d13304460f422d98de149463241959692202a0bec22d032a186c0be86410c9240c422692151b9d172e3378299053610e2116c195045a040c008869b063713ac36b8106853b03ec9ad426d88be44f2116c29d02fa09b431386412a72191c302822c853b00440ca92150a7a1b5c263817d07560c6c68b8955053a172c3448d228757) (ReplayFast.packedGroup 6 0xa3c350881b0fc21d942a784630b5a11dc3b0835d0e4744dc5d744778bb21a040078d1708ed1766180896a8b5b131c7d6454f844605141788689028a01f411182f1170e003c34084c712d6182c23b8fcd0cd20a0223bc6a116aa19d44be910306ba483c17ac97b28e625d2178c145098e041e34d8106851f088c03e899d13c64d7c4c4422380fa1a040a284c7001e1a6c26d82230a620a3c36d81f32a7e281408390290a1a17646ae428f828a0a3c00783050b5a051411184c703c10a3e111814509b6134c03e8681098e003c298828f2a7e2e4c350881b0eca05cc61f428f992607861c381e111f9088e0a284db00fa1a04263800f0d3619d4350881b0fc2041c11186db06ba44dc67987950db636ec1bb8d1711d233c44004223828a1a0400782230d42206c18284d300fa0bc414785ac85e31d9463c4223828a134c34084c7001e1a6c08382f480fb1a6c2a7822305ce01f2111c22305e2153c0a2800f0d021a8440d867512fa25dc2b4910308ee12844b74223828a131c34d822305e2153c340800f0d42206c3f087230db60d7489b897c8e470bc42a781450d120bc42a78681001e1a6c3a7897c851f15a43038681001e1a6c14742f185e2051426c854f001e2a2c1828a7885e30514263869b0e46088e0e88e511e4a0bc4111937c8e47051426d872319e51d3e3038569051f0a3c796829127111c8e340800f0e461a8440d87e1028a0c14269854f098e1d3c53d86db1b760d741bb9281226e39123a7c681001e1c8c350881b0fc20514182854f0e9e1b6c1ae913714fd1d3e39181450a9e338a391c14509b6153c3a78723150d1d3e00786810a9e051426982f5951a0bd4548472383a20e1c17846d193f6133c4f4468992f2133c4b945cf8c0e18244ff41eba3a6024c18b81ea8aa339440e893c70b9e4df22a7c6810a9e003c35088191e324934313831923a5153e0a2800f0a9e15422e7c0f71c55154634d84c7020e311442989dd0d02358440d87f90aa238544f145518c0e15a48818f2d06d20d740e08dcf13b5153e34d8145098e041c4ef8c4509b2242c2a78e151961153e340800f0d42206c33a856918864f0c2508957234e116c4a2873e860b1a0435088191f4a0bf41498305056e049c84742f58e3a440a147c6a1103619d42b49103101a0d746f14145801e0a3c0a28b0118021a94412877d05ea2dec36892fe85eb0a3c0a282f514dd11e635885290911051600786810d3e20943be828f028a153c67d84790aa20c145414551864e290c13b8a5a8a9f051400786810d3e20943be88191e320a3c34d82e708f2321403e88091cea2fba23cc145051e2a520a2c69b05ce05140078478828b003c34d82e7051e1a0434f881b104a1df40a282f50a9e35cc40c8f191ce9153e27d85510a9e2d8c5ed92ff060a321a2a7c54f0d6a2eec633830525fd15465a68bc525fe0c1463942f5851e1a6c17382f48a9f2d3435a8b4085eb474c47b83171bb90516340828f0d360b9c0a28ba109f632d40078479001e1a7c40d8ccb1abe0bd435a861d195113ee7428722828b0a3c34d81450dc2332a0a2c28f0d360b9c0a2861f051e245400786810d3e206c3d887650d360b9c17a86b70c1a32a404484fb196a153c23f835d1f05153e48a845d08be32f466285510a9e424462688870406537a27dc0fb08da4e3217ac00f0d3e206c3f0815b196a18fc290917f1989051600786810d3e206c3f086b90d76056c65a86b521da0514654415b82b632fa147c00f0b9e1a94412877d051e0bd451784fb02824bfa27dc28f09f60bd452345cf851e298417ac4fb051e1a6c173800f11b2227417a860b1b1218245b98de120b90bd600782f508f3186c23c42f5801e1c8c17a83010b9e3a3c3448c1f0d6214941408c1485eb003c352881b0fc222ec5bc8b750ad24a0c89b8e2303821c3c5b6835d0c3a0a945758e8f285e0a4433d874f05e9227644e8adf0602182c7478af31bbe417401580290ae210e2579cadf0c162274352881b0fc21c8c57e8af90ad24a0c89b86b50a4207041ae8af715f62bac30e874e91b313ec147869b05ce2bcc5b788d9001e173c5ff8ddf005608645f182051db9173e305914489f71a6c1738ee109f607442e790f71ca236fa27dc00f051e3b847748e13101213ec747860714d9202630f869b05ce2022774c28f1dc22982771d25120b93b86007869b14770b9c51d4dbf854a012c9ec837f1b7d3b4e02d9149278d3a167428e2506fe377a6f1c45b1c61176e02e874322924cba1adc1dd0bb50a3e34d82e706b6378c03e861b0c9236f4147407d9ca207442e790f7054a088c03e4e4986fe4f626f1c35b0c361a6c173800f08f1378666f953b1bbd2dfe30d869b05ce3ac2588c0f901e6426203ed3c71a6601f46df48098a6224a44048ff31bc128ee6f191d293f3429ca0880c08e4732fc07d8e491d0911e66f1939e86b70d6c34d82e7001e0c5cabb8ef286b71a04007860706b611e43918f1325b64d1440d882506ba1fe43be83e71f9227e451d861d0fea0f7c9b186270c8a09cc5884a3b944607148f449f9801e1a6c173868125b60d7451d891f13f128ee2758efc93f30d6c23c800f0d021c8c78988191f4a206c96d835d0db627e43f08cf3225a29da496c1c517051c8e23c835b0d02003c34f881b0fc21c8c8d2491fa18a3e0a391ca4b038a)) (q (ReplayFast.packedGroup 6 0x3e1404780a11fa9299e17f8301189d298e4f382fd13ad296e5c882fd1745227669d889d18e90b362bd82cd137d294e7398c709487159c2c447a1a0924134313853d0f42157215dc2bb0602297251dd02319b618445d54241aa2e090243cc879158128e61338a8a8837151c20d4a17a7860c1c1858be8942754b44694a0d976e2a2a502c301152d27fe7888b228bff184c2ff49e589923bc24edc6af17e116ce33b926887f30fe42d949c189b225524bbc9770a4225ea0c9c193066d235e6d188d6937f0fcc6f449b98cd6016c8a482aa91632bac0e481cf116126de17f8d8727e9245636086b10d7e1abc00294e5122926d67318a848bc73c0c2f18ee6936743c40e8866f29d1152e2a6854b050926b65578ab3149e2ad49af8a648ebf1abc2ba8e3f0ebe00b2480c9011cd639a24d5c6af0aea4b4a4d4c61b0b2d12364d483951ace360407d816f216212324d4c5390a760e524d1c6310f7640949c7499d865e00124ccc6311fc522ee4cb88bb160525e6309892892e33f7c88d83388b430c9483c459d8b3a167c2d08ef88b3b3aec2ce8ec692db016c02e94950146028414680c9228525ae19a8648928b184c32045ff8bfa17fc03887988737186c758404b80960e6a05bc0b71fd1249650b853f143d1d565068a25143e1d54500491588560ffa2f1c5e31e0d242e014801f01fd23de11992fa91d3351429f8d4e91b3452402d82ac9177042c5ab489d840a2f1a43cc52115a10fc633b83f0854f0a9415380491e89217e87b81d11b8e0ab22c2c67910261f941b385850cb2421a42ec5631c12422a201c4031eae393c31743dd8d760f7455448538a664aac3fa8e09207120fe299863b0e1238246c6480d901a32c2249c5311c0e124a1d7c925119e0eba286c4db099e284a1d7c8e30db64afc2a383af0a19205e68384d313fd20362658cba9013293c2918a548f2b29dc2918a7c85930b245444793971214845c24761947a148451c474f8fc21fe489b931f26c51c8e41f8aba8e130fac95545d988ca041c1a5851a8b5b3a8c44390a7018206c4a3e93b324b11546532852314d5153e7098a608a2b1f843d885850cb2121227bc4cb1fe10916037806b048911c66dd850d0db510962b491031c4246921eec60915410bd63048ca485e30d947c342c98a462a3a15dc301176e132c529428f8d6e0f72133c521151d07ce9c382ba83d7072413341e18ad2161497a86d4828b382c51681c91e49041e23293ef23c903761ae8f4e80fb051403e80dd1382134c26d84d91856303c6118dbb0a621b6c2388c172a7e0d7461d9277186d037603e80dd12fe01f406e8681001e279435088250efa206478c885d10be0c2c9268d9f0882041c9a0908f017a09440b19004820f037403e89e50d360c040f589ac81bb01f40a284d9020e2afc08380dd028a136c03e8aa50db60d742988dbb08e254fc5598ad924ee2b52083c14509b201f4263800f05e232d429a830b020e423c0c28562820f01f4007814509b20bc465a869b060228ec5e240dd828a1364269807d0d36349c2128ac680fb0514007807d01ba041c0f089bf12da26e426a89b50d3626ec26381f3051e18fc305860913323b8c4db428f8a4214944de89b7257e151c40b81490ac107ce4d983010aa226620f0c0dd00fa25b406e807d028a041c4dc89b3001e19ec2b4860722061a843c98f2d06ba0da440d8301038226dc3fc8dcf1331041e03e80dd028a131c083896c81bb01f40a284d901ba299c06e814509b601f40f981e10a6254fc53141e189b6134c26381e1181107ce06e814500fa003c0f986db06ba19ec8818a6c83e7134c53440dd828a136426d84d300fa131c007869b01ba0bc44dd910b03e60a3c164860b0c122dd47718c128593003c6b08b550cea18fc1648c210d2a491428a8c1328e63072164cd6110323c6440d87f90c524a4495d90b307be13dc7aa926c851f0c042a88b7483e7003c03e869b0cf6307c51d8b75256a2be206ecbfb17ea2fe4384867b06ba0e1c8818bfe80fb07cc06e807d0d020514007828f0d42206c40c88250eca3c643be82c905ea153c8d5809325fe261a2a7d3a9249a189c314931313550bd60a2807d03e60a3c340800f0d42206c3b287e105ea153c180860b1f9211ec391454f801e26a4648879285eb01f406e81f3051e1a0400786a110361d944d191ab13950b261478681001e1a8440d876501ba01f40a2869b273a46ac635428f83e601f40078d6110361d9416441f381ba01f43408145001e136c26c82f503e60c1435088191e321764147854f0c16314c0078bb70d02357428f8681001e1a84412877d0b59176626c84d3156d0bd6147905d001e07cc0a2807d01ba136434086a110323c6414782f50a9e20943be85350b5b21e40c293828a9f4ea492686290c4e4c4c5e142f581ba051400781f3060a31aa147c1450d0201f406e84d903e6003c1828b8518de4ad45854223a56a2d120f9c14509b2037403e8681001e1a8440d87651ac5037603e8681028a131c007867504460a3c2a785ad0bb21a845aa80dd08c607cc3a78fc90a3e0bd4a9f850d09151d3e3058609134103763448681001e1a845aa85d9098e19d41c3920f12d6182c7e4851f091643ac06e846705ea550479a8da08b5b153c11189708a9f0a3c0a28477898e07da147c22300fa1a040a284c7001e) (ReplayFast.packedGroup 6 0x80c18294df145d0c165858b07161a13548e04209aa321aac03e411d823a145c10442658c1a183c5b942098412099418285d30b9a003c4b68b6d15a50c16104867b04ca25b46b088191f4a076c1828a5f087222ec186895705261a541da91a718560ad4313853d02020764262866d0b8510e66b0881b0fc210e46d2846b17061ad426c899a88d73a341b48a7688731ae46b0881b0fc225b42318b510e5e3cec1d5c35d1c610c160ed8d6110361d943f0867b056e357418283ab0aa2110c67a43ab8cf6357428f8d6110361d943f0830d20ea537c89291a7025e13e4101853d112247e440492b51d1a0d7490988ad271e34ba182c795149211ac2a384e50886482c94b88ac856f345c306860f17062dcca6f912504064e3c5dc41db9ac2206433d89a5060a357468b859303b62de43088c1483b70c340ed426592da1b3c13288ed001e10e451f85c509fa0eac15b8b6d15fd0ade33a86bd0eda1b7c89f867b061a412c15b90488757003c5b683aa89fb25b45a88a40856f14f415b426592da1adc28f8a23147e484c1ae8b5122a22902104c4fd0412147c2cf85d70ba61734679851104ca2b4a2cfc4fd0412147c1f38d610282206c40c8825234e1d943be853d060a167c67a83b925fe20243ab8a488b3f05046b08819062e0f9c1738ea7038a202452490dd148d0c166788a7f0a2243745364209841219ec03e83e70cea18fc40a85d70ba63c6467995770d9a189c4d087a10be9082603e82090bae174c4964209969219ec1f383051ac220943be807d0b26167c0edcd6110323e9440d87652166469c220867b0bba449414994df056a080c0ed938f0e0a0822496c5cd19e62db45ec87058c2234522cfcd6925fe2de22c9cc650c222e2a27ec4fd0d6e147c5118a3f0db60d748a88a4104ca164a27ec4fd0cf60f9c33a88ed087241243138944856f131c313849505260ad415b81d90b3e04043828dfd09b22d2a21ccdaf087123b633d8d611aba206c21c92c30c1a2b9228bc51716fd22ee52f91250e5d145e4b685cb260e0aac1c58d8689e7481400742998c26266208ec3a709e604745348a850ce226d43458db318361af43b6937b1ace29c41869075209a04bc29e85290a2d047653482990ce20474591896c823b13cc1d38a690536300c18b8db3136a04741738e7d1d4e22ec56b8a85038a359c5be8b63135d13ce1d388ed14d2362418b82e71806172c27948ed94d219bc1c989a88f4319d489f883b2a8e131c0c282730f4110e6574861116790e9e5348d8d12f210e4476829b0cf619c45e5892d1ae6395c93983a7273a4ad49d243a78ba626b41d38be6935b174c6d28ff1135924b64768a230d9e35746b9800e91db35cc68b44398cde10e45e588ed115a288c67a907b224a071452448ed8cf623b46d2892d14bd23b67178d5d0b8a23b25e5c9a50a22230c89f44399a2e18148669425182617f431384390c1a36bc3078b7312ae2e0a21cc8c3168246fc29f8439179525e6534897912da19c414c8b2292f329a414d897919f64f1a4bcc07d14d219ac4bc4d8d94d22dfc6c4c5cb12d929a6534801b0556361c9be45af8a3e16ba6c3c7771e9240bc6ed80a3228524b6367872f22a241ec8928369125935ce2ba938f284a304a6b3cad715a229c45648ab50cee0c3490d4d638c624e3c3dd94b31e7216f2680c6af1f1d29a61558a6919f700f407f4a69a6fa25b4155853109d6381a062c2771da101160628f85008a29a241bc83706a506ee0dd9099015207b2671c06b0f0d336e14b914d0afa138a65fcd751276452265ec6190f3201bc1204c85a18a1b1c1214c7b8aea409a63ccd191a9e0f846ac4229860208a49a892fe86a73d6c70040c586a60312638c52f027604320f5c1eb00590bb67e187f910020bb498145eb863625b2176c2ed0bd5313640087591ef130de94291dc98571a04149912a94bf297c17f8a4683eb07d415a4c1d95a2148c55a4c13842644146994c0f838a16ca42fc2e710bd07be0f7920729d530061b48e9e8873183c3088d06839b073421c4bfb9d9a3ab40fa8ddb1dd910e684c843897df340c308860b23823442023cf85008e4c625a8c895171929ee5f78a96885b1b7c21647ff8c4219bc9ec83910b2d16be2d783fd262a02bc3ff8516891f19dc5a8447389c2118c239848e892329ec6ac43998cda15ec1cc84908b17162c6d585671ab52fc6108824097df0bf45424be78cea31ec34f83dd8f2247e45aa83dc97c709541298ec88c2b379c730434d8ade1854a8c8ddf054a0d2c1a686651c692f6e13485fc978b0c1c1644bc38306309a5ddc60f149d283634d850d20d10fe61fc84e285771a6c50682bb09962a325dbcd010a4214946874baf8ca616ca023c04714d125164a2807c970f29442908a5496c744745e743058d6e0c145b14b7b8c1a1af25b7cd6929be31243068c4096db18c44d0c575261d0c16306860f1b5e2c044d08b83060a2dca5b1cfa1103638bc961860d149d2d1696b8b5296830b446864b018c1a183c5ca4a05940a297257cc61d0702528a57bc2fd10021af43bc876d29ed2bce1ae8f7c94cf02241ba8e16883714a420d4a5b94ce296a575c611155d27fe07e89fe93cb1484561439387263922279c4f313c92b7e86e8818954343746204a8b95160c341858c4095172f9c1838bf694f732241028bdc94d3))) (q (q (ReplayFast.packedGroup 6 0x335c33d81db2205010e021943e889b0a5c15580fd112a1abc8a68cbd07cd0dae1b58101020a1ae400882b707ba1b6c1ae837722a211349d78cd6889b0a5c4d5891104f10f76082810100220adc5cc8e7b23fd0dae08086991bea01fc1b584df0dfd0dae08081050d761ae400882b705e2311493e91fe859314fc28141c38cfe13da0ddc3690909041616481c3037604040828011056e18fc6b088250efa206478c867b08ea2a2443e8ab310f629dc4ba9103060e35946c5835d2166061c0c482510db618ac7e28aab13de149a1afc67b156628dc95a8a4e859355640dd42798d5e336c47141c38c0e041455981bb0a62181487241bb820a070c0808ab3146e19ec95a81ba8387070c082810100222aa431f953523f1070e08281010c1e06ee14b8aa9149e11e41558aad082e25d2082c10107ba0adc36c8603052e00446b088250efa04143ca82c90376362c91090b2820b00446b088250efa208c385881b0ff21f84306844d08ca153c1d784c709d6076c1ae836b06ca0d7c2058aa5150e2a7451a887712e6362c7919363234a070c128827901d618ac08243dd8db2040415b860d00221b4433d83dc8db3040400890af0e091b4600886030a4a0ee45118a791ac220943be891d08f21b42301c60d0aa3004431f454fa2a200449d7801115b2358434b881b0db2098a28ac5752781076e1ae83651c6229d2080c2b703b630340ed82b702020bf403e86af07ce186428a892923fd145603e86b906d245440988a8082030adc0ed807d0a9e28cc08091ff0b3e0f9a080c5d30d021a8440d86bb0d7201f41b4860309ee3fc48a885151dea34ac26380eb055619c42a8895f18562a4c080809c8aa304c462541db8e5e174c2a887f103b6209c53241db8fe2154439785d30c7e29942e98d61104a1df440d87650c0a01fc0ed94f714ed1fc62a8872f0ba60adc5fb8d610fe220641dc8aa105911fc615b855117ee1cbc2e9807d00fe358431f881b16021d946208b6f12ae4494101862729fa329a2a8c7ff0fe21cbc2e98551104f1a0435088250efa147c15b807d0d5e0c2c97f90e90d3621ac08e45518d361544437847902391fc639785d3056e1fc434087ff07720b24350881921ba29ca3ffc72f0c1a174c31f47f1856e29823d0c2031e191e1e0988b3e8e5f28dc39785c5056e1e0e03e875782622902397c7051446148c5178a3d0d0228c456f86a08e0b183431f46ed95d6295a368ca510a4a293a367c0eb0a29169e2e485a6875f137c1d745d98a561762083c52b020d1ad614b8af0825b074409646898af626fa32ac4671efd188670e8fc68beb015401f866b0dd90bbe33882ee8baf1abc71a45cba0fa531a2e1c0bf0f0513f60fb909281d313f407442cb82ba0b2a11dc6c3047605540ac80d92829140e230850285e748c431382f28b5f187c321459f8d5e164e30c8928856f09bc15b4573975e35722b8c52506d219547f842b7a92a0ada28cc575271e184c6b19425232245fc609451786d2163227cd08507490ade27c869b001e184c35786ab056d13e627c8535033a157c29e91a706064204146803b205e514a27cc6ab09f10ade9cf811c83b71ae415b81da89fb01b40388518821f043c32344f98d360472279c5292a1d13562928b2a898b148c67e4079817601e204ac6272919010e021809487bb19d435083dd1ab9121e0588fce88d719b458894d6801b19b4333800c889b2d4c4ae920f06961e7a21cc539003603e47c243798fe20de21d8c19d0a6a447a1c9d3bb25520b4a1bcc19d0a6a27b4a18434d8d12136c2698a9c860b1b4426d905a859b25544e084cb13f508660658246841311342ad407f80fe3944048814083bf1a6433984c1058200120a0c69b02820a5c03f8e510cde077c1c985cb12da217a0a0c2ab02820fa48a4414180fe0aac31192050302072c3c3809584820ba4051821a81230244a0d407f80fe4c1a048c66f0ae215cc570407f80fe024414b931b055603c4a0d953d2131024603f8209012225b41c5837927b20aac07890992835024603f869b26fa01f4173866b069901fe9859307060a0254a4a81410d3613cc1c58383012210e426392050c36506ca21821900fe0b3407f9463076240c203fd39d19aa01fa21cc30509e60254a4a814107064814a0d866d06f20d741f386750cf60b34075869f10361ec421c85af090d0c169838095292a48140a088270d360c1221ccbe717de340c8e08bb50c122f52182cf75278d05069858095052e0c1415580fd01ea52544d486db02810c161c39420859b525434d93c683772f143ca4141852e198484c81bb014e54ac8aa409584121a6c08e809507d225b204ac69b0412047403e809507060d742b783e71c2213cc6b0881b103220943b287b11e321df418282cd0872050426a8bf517ca24745b841419ac220943be843910361ec403e856f238205048598627059e2ff45bb891d17d910e65fc8b75123a2fa2166c69b0412047470883e700fa15bc04a835d070613cc6b0881b0eca1ec440c8f19060a0b343ff8621087211ac26a90d32166189c83682cf0406537c9218c5688d70f9c03e856f08723584412877d10361ec43b291c1028242cc313906d059e080ca6f8b8925fe311a21ccd61104a1df440d876500fa285c859862720da080ca6f8c4315ea2e12182c67b00fa2a7c313906d059e) (ReplayFast.packedGroup 6 0x3b7a256d149218a017425682ab0142032429793b88a3b431410c805c895b4314235d32f00b910f675d843d1d850fbe00890b2818b50ac03788b91232241446983ef060e03121f7ca1312cd0b5602a80e71fb60b52056c2970d26046c7de80f5015a37d2006c6610019094e0d482530a390efe1c3846b0b210d7e2778fb8853f14cc27582e306be38241f7855284770a7c11d4391870e38c21bec61b26560fa219fcf8d03590cee2b782ce86230df41c893d685b30d7424741178d320a5ca4a896d12e2139408b82d905aa1b5c15383110a62457454d41af835e2c7206bc69701ad0c4e137938085af0a345ed42a985a620c419d4269895a24ea106c697271e22d4a50411b852e046c7de820d039237d208dc29701ee09a415482b1015b500c7ef8fdd05ae02b408d40f7852e37d47de80f701e2082ca014269877e083610694011006500a106c2d705aa08347b841998016379c1128e668167145419f833903320c4405941178626045c16941bf93160da44c640b38c2602cc1349279037d03e607c838929ad0fbe30b80a507de108228ac3130e61140e87081ba89ef19dc2928c00895b165417141bd837a0902242c96d292e1b5c2728484887319dc49840818c3a02041f540d7a53e035ca0142998f76211c14c42118d5e1452074c21101d108ee2378b388473020c21c42378a6a410c861819d047208ec362823720ce0552249c6af0c320d5c3884485852e14d4078890f2805113635783570f7510a607889f8882f502491382d487f30d746fd43dd815a02bc31e437b8a6e1a241bd83f3046a10a211fc06f047d009e013945a875f023c03e8617070b1abc9cf8094810b14ec0428384811f0254047800f074f14d4aa4408f92da1a6c04a8535033a3acc2f593852a9219ec90a87510d3e206c40c862d063e1f843d88f8b047a0adc0e08cd905464694a29808f08f20e9a11ec61d1ffe43141f54239833a14d435890cd047a08e4a669172874f16043aa83a70ae2305c68487631a210e9e6118d270ec634ba074c52f276603a21bcc0890c4a3c9c0ce8d771e850dae1d883791fa9097e3078c0e823b097c4d54105a20e4df204ac105012a327403e4105823a04140074279870209e21afc53307020b8c2758e311c16158c9048fe708450ca6313874e85e7189414482f284f33ca4718411d84de04720edcb87033f0e04080411d8cf604140cf80950c3a14cc0be811c833f2a0c52492b5146105f63139538823b358440d809512ae1d3c5374105993a0252081c6312461025604a8103001e17142e987868207040c01c810500fa1abc04a84890a3e0474606863e823b1ae403e86190382358440c88251e321df454590b30c4e047409887d10c8a329c58c82732449047635c8fbf17ed040e082809500fa040c69190af0c7d04161378039020a02540e0907b06be04c4558410584de040e3078a4f012b025408185c50ba61e0a081c09500fa1abc3098103091224a428f860d007207042b9867b0d42206c3f0858d06d247fa081c09500fa184c3578929012a01f43068039038241ec09888ad0d921c1204ac0950b8a174c3ab800e820313ac2494095812a1a044b6860d007207048b786a10ad2206c3f0858d06ba0da408081030ae609bc6c741038f22484452c4101a0f61abc309813112522af204cce2d2462081c3df8633033e026204ac039012a04c40e0867b22de15a45374095838219ec04a860d22de41ec2b48c3a812b19ec35786131252183483d86a11842206c1b49470807301fc04a8aaf00720adc03f80950aed00e603f80950202040c007803919e23584412877d08f228fc52b891d14fd040e03f8095007255642884039823a1a6c01c809500fe040c678888f08f20e9a081c07f012a00e40828ac5020638bc269897c823b004431f8105820a182401c82970022025403f82ab01d62b5404a8d6110361ec435b860500fe1abc494817c820b00e408282b7012a01f4357807f2aee040c30281db1f4209e426386050d72047213ccc29099624a460f41db8c0a1ae440c88251e321df436692c5064d047632083290c4e2ec2082c2b700fa1abc3028929056e01fc04a80390c0a2034abb92951e3900e601c811d03b601fc04a82b700fa04141d78cf083b7025403f8511023a0adc01c8105801e041208ec039012a01fc3048ad48073040404a807f03b600e408e86af052e45342bd888f04f1047604a807f0a2200e400882b7020900e635780390b260adc34d831700fe0254abb811d119a50ac719403980fe1a6c04a851106d60adc03f80950aee55dcaa382731fda00e21b5c8ab0239076e357860512521a6c04a82b700fe2aec3768d6d08f24f1c20b8aca820b15dc31f4101856e01fc5488095856e0414606810502020a5c15583dd01fa0dac0ed82b707ce2e646958f17103620647e187f91e32025466b861f0086090401582030f3e40cc1f08214812b0bf443982b71a560f9c07e88950d76186465e824104220fe410a84ad25e60254785436b820a040414b82ab07ba03f40ed86b900220adc1f38b991a5651bc40d87f906d63bd42268cd70ad2187c02182410056080c3cf85ed07c22a3a226c2b707ce03f430c824100de08444ff436b820a0adc0ed8d2b020200445cc946f10361f841f383dd225a167c66b41db820a040400882b706d60f74226846305fa)) (q (ReplayFast.packedGroup 6 0x5b60618e36809f0f4475f80b508ad002675f8ec308660f4405a80a500c6002473b804f02da1f7437b87a30fb61144202841508123ae475e8f3909ea151424a849907a73ff47604009801201e60648e988013018c75f8ec308660f44051818507a612542de877f005e000400480cb1d6a129c75e840900f20f9410e82250442177474d90551d5d129e25388468b7b0f4475f80b50f46114420a84091d723af41eb884687a73b0c0b180631d7e10cc1e880b507a61f7499f87a309ea114420284090bf10f4e0c283d107a6129e1ec856087a72484257856087a33afc1e88ec107a63b121e8c3c51d7e029404f8dc50b7a3b141e88eb90196030c064804106923ff490c8eb51c6e3a641de8495095e129c76181631cee013c30a82511d8e16ac9e085e08c2b3afc2198063016a1cec99f8405081213d42fccf391d7917861278fe51d6d16f61e28ebf1d760f1ca108eb88b773dc473b4413a1fe39921fad2bd24150ce680c833885f30fd406042479ac23594183881b104a06143b2877d08260c9c139812f05f2221a074c011234d020e30c82471a7e020c07445b98cd6197c17082d50a09050679a81408b2f4f5c2f044858cce1212229d2571fad045e29c80fb1dbd0246645896116d2045c0e08adb08a62f7c0e280911aad045e56d845316d2045c6688bdf123a09dc3bc8747106a0e9c6ad44fd8c264e7a242c1d12835114e56d9533022e14d430f91d32a924abc7e843bf877e417208bc26f15b62f7c08b82ff1915045e0ce85350ac6114c0758bdf09fa347408b85eb1a721494308896d098e139437a8d4688a713f401d9452882f0a4c0b9830d0ece1d6c7ce411795b6322c4b084171a7219e4a4b82df292a045c11b90c312e24e545ef8303090a13f417f92150c0a347429e8452882f27ac56d4193a44e0a5ca4b82df292a06c447b841728121a640c94527860e08a227ecc9d047a48521afc635271d046e170869312da462c745835f023512f62cb86bf0ce50ab62b087170ac2156c7238d750d860ab415586650d4e25ac9e344ad8a2652a20ccc1990c29125e6d6827089273704035827087ef18d4a0d43f3801e42ca1c0c4ed09f90b3e34382b5277e3eba14cc1d100fd098e1c08ceb12da0b3c1f9831707ee189c14c862904c633b214cc38112da0fcc18b82cf053202b21fbcb2d070233ac4b683f306060c5c1678ce90b920a6485980ad19dd0fce62a8b2d070233ac1678ce90b920a644b68c93060e3bca14cc299059f417454e429987024c5c4b68c93021e0b8467780110d42206478c8ceb05320b3c8874299870233ac98b810f05c233bc00886a110361f845968ce924162ea43138629053233b21f6c30d0e290cc6186833087030fdc1f98ce90702189c3188ced089a33bc33d800f07da42cc35081c110361fe499a82030fe60b3c64943f797520fcc6748b2d038a0fdc677844da672043a1fbc3f319d20e0431883ec87e70fcc34b896d165a324c8d18ba904ee4ce4677801100fe07046c981d918b646b21f9d1a318120e04343863119da189c5d48c5502e60c3491143ed99da15a430383a9801e48b21c0c10f07024ce4677826300220fb2024c2e10aea1abc34b8fbd1c0a124c282804929d90e0667682970d2e25b46498b2d267233bc0078d610cf6206c41287e10efa0fb467492b5234a2ea40e0861f05560ea41c043ed8d2e25b46498b2d0ada468c03f85bb175207040ec92e48753315491392871b150e0649185bb07522a72131cb2d19de33a42e98d6110361f84410873704c60a645d442cf860e315214cd23119263584412877d18aa09ee6c582730d11098e2e994f3038a482c6768ceb0c2625b434b8c7b192607649f342598c3619042239159231e43348b542398c3643320f3c96d05cd06de59383071629041602d84ac81f31e249ea40f386024b2a022c5810d360114455800f002217442ba938f0f7618c408294a10b7206dc1a880f3075e09ea079c15308ca03e401680f3126d041607d8581008a003c33180110ba2535c0828cf30702358a082c6632646535c34a86310f764e3c1fb8ffd296616f2022c105041a1a5c02240478a7225749918e1f08d2011a022c0fb03ce041410685390b021a6ca4b93c704720ac42fc804484731a6c07d8105041a525c9e382971c4a072429380e31e223fcc991420d811e01f20f3c61d2322079c33685650cce19bc92f8e25097a1cac26391c306ba08341f681c11e561a92106c5811afe41fa0f3c1e724be18747b7864883cf187408285390cd219c4231846725c2448c1d78f1103ce08348d792f0841b458485f4105820a113410686970aea368c11c892704c61a7a11cc2390aea1a5c357849684731a5c2ba8da30c62119423182990aea1abc7028238841b1eec1f985750c620b3c6d186af041a37dc11cc23904b10416047938f0c621a6ca598db7020a191a2b9c0110ae51a7e13d86971ac518d60d88213220e505c31a86898c26190a330c205106a436c99a444b8cb61e84225410989ca0422319c80103f63642301c679254517b61c39088846319dc30887e10e8e200474684190461164e17e88128ae30714581454f862e00120f1c4eb03c514de4d7820513ad142e1da86950a15043e02d810e8a5f452478d410fa292043c8e48e57055508a613b82288a3b187c28e410faa96043c02e45278a72) (q (ReplayFast.packedGroup 6 0x3ae41e7847d1b3a013c37380130355000675f80031cca00c4004803300023aea019c0bb00063994018800707b212a42578ec31cee00cc06887010dca1be46ce807701da3ae4202847500823612004cebf0176000c732803100123aec1ec88471d7a1024217845500ed002675f80031cca00c4000c43100023ae420a83c70011000600083db00bd00ce0018e65000e125425787ef1ced006e87c88392835001e75f90c5000d00560008096800f000400380971d71002605d8008800f00048948e37082a00d40298019003600fc01e8e9b1cca3b142c1800700663ad475080b9038e1b9c00a948e8067105401a80331d32015c02e80751d761e141ec837308fa3b0203ac4150176472a02ec415006a00cc74c83a10686037c1b8859d0f0251ac80a8ec30372127c24a8f811ced015e21a84331d8e51ac7614033800200cc73b8123205e3992029c00100a9013e20a836e806700040018e6502523b046ec8ff31d72400c00383c507b23afc21e80bf00a600be8628e36800f000402e4003a05e00060b680071d86032474c8ebf08660f4405a8063000611443d287a30f521b9438f8ded00ee0004019802f1d361b1c75a827500f5000e75f841500063ae2004d34900ed000e0018ebf014a1014204916b1d79000e27a8079018638dc75f80071d8610cc00183d1016a02840b1804f1d6e002473b80531d72015c2a287d50fb61c0c390940d031a399409380cf1d81015e0038ec3014a125424f849907a63aea029c41526923672027c0071d863afc0278ded0646104a027c0071d863afc1e88db90e4100260709110800f002475c8ebf018638dc0278003000e032474c80d51b3a1b8c02b8053024205ec9b98e771dd63a42029cebf018638dc0048eb91b3a1ba438f80cb1d6a013c001800701923a6406a866f0cca02d40508dc51d6e0cdc1918a8d03163d9c1c98e7702162982027c0091d72000c00380c91d3203541e88ebf016a032c0618eb51c6e10546ce86e90dd61c7c3d6881f1d8e125c75b8323031d0026001800701923a6406a83d11d7e02d406580c31d6a38dc031804f1d8248641ed8ebb00a610c405b80cf1cca0544018800900ea1b8c09b87dd1d6e09441388ec6819f0f6c8a440b7809e3b041ed9219000619bc33283d11d8a16fc551859d2a9a45b2027c0b7018638dc001800701923a6406a8ebf23721c843d6804f019e0d241a58ebb1d7a10246f8404f816e032474c8003000e03540618e3701963ad40278dc881ab05840af8eb7024239da067c0c31c6e000c3328671013e371401980311d36399406d8fb6816f032474c8007000619bc33280a11b8a049c7b38e76809f000c051821d044a088474d8eaf0366084a004c0030cca19c4051821d044202da003c0cf00123ae405a80c30192013c71b8e991d7612d473b80070dd21c7c21d40cf81923a640278ebb095212d476081271ced013e0048eb9018638dc01a8ebf082a12540dc878b0dca0592004cebf001210c475d84b5009e0b4c75b83d1019603241eb833721a502de2e58eae809f3afc00484311d76486405b4009809e002426380b780061994338809f008202dc260834927ae3f9205bc0030cca19c416380e1096a37aa004c0791d6e06140658041066e0024027cff31d8100260658eb50646093c0b080c31c6e018c24a800307a23afc050809f001204a40938e651cee12d48008ebb27ae014c1a084f88013018c42880b6800f367475f4003818638dc75f80031d7210541e880b51b3a1bac3d684588007000c75d80cb001202946e2834907ae4ff41dd84b11e5e191a001c0c31c6e032474c80031d82002475f809f009e3ae40208007080a102475e834b0a1e418ca6284ad09ea3a440ae8179026a033c06a8d011cee12dc95441798e321eb442b40079d7e10c40648e99018638dc0018ec107a202846f887a70f4a1e3437290ff1cca059400383a5092a126c2dd4165818605e471b404f81923a640618e371d7e02d420a80351be21e943728076800700240278ebb018638dc7f98eb90196191c75f8431082a0f4405a800326e612542288f3d0371000e75f8415068610c402983d109ea059474885131d7a379424a800282cb00d475f841501923a640658eb507a202d441482cb06de093c06780d308ea3adc732849719f5000e0648e991d7e10c41e880b526e613d422887a5203a1e5c3728179086e43fc0018ebd1cca144c6738e9102ca04d20bcc0b500ed04de181832314520cdc483404f882600246e280a5095209cc1ec83c1078616c432340099d86002475d80c31c6e01e403180531d7e0f442e183511d7e10cc1e880cb1d6a092c757804f0f4e1e943c687970dca04dc75e83470812524c1ac83e3093e3a4427a81791ced04de75f83e501723a6c0d8813687cb101420a8dff06963ae21a8cec706a2104a1dec4f522d50d4603180531d7e0f4412885c300f100260b68ec31d7e10cc00486eb0f5a013a004cec300120ef475e8351013e032c0648eb51d3209441258ec71d5e37fc2fb84051eda02e487f852d1d363994a6c81b11aa90ef675f843307ca1e9437283bd0827032c75a43bd9d7e3714128824b1d8e3abc0618e37081202e474d81b11b3a3ae402680c9077a104c74c43bd814a027c1a483d7005a0ef47b485ab27790f961e88ebf016a11442048e37018e565c75a40098012) (ReplayFast.packedGroup 6 0x273423c89cf0a7e4bcc41786272a7227220e1c1310c261abc4e8821302ba206c3f089d3044a266c06e89cd13ae1b1479385311392070c4e54225a41606ca110c20d074e0252109c9d7001e00644e885c50262274a0aecd6113ad037606e815b8032274206ec9d701ba25bc1098d6110361fe43f0867b02b6266c0ae80df13a905764b784ff01b9056e4eb80dd12de14ec0d982131ac2206c3f094f313b6275206ec96f0366275c1098d6110361f844e480dd02b6266c9b68e8d00920da414e89ca81bb275c6b0881b0fc219ec4ea91a52a22440c0e080dd1395056e4e4860d12de275c1098d6110323c6440d87e1109e18640ae89b1011e27141738093062e4934458815b0c4e15ec4e585fb06d20d2c777415d8d5e272414b821f139603ec29c80e3053a05748a6421f8c1a1f8429283690d9e1c9a109c00f0b8a17444e98b6d0091078600886a0838f0bf462640e787ea4bfa05ac45f0871012607381c703c227d442a821313ee087c05a89f300ee18c402440b5a1ea06cc2e4856703c227d4357821f0912147c05a85b30c1a3c9c4f4421f836602d40f089f5133e04c4180860f13e6159c2e490af0b6502d62c080b48427160410f8213016b06cc06780b4843f174c0d942139ac2206478c881b0eca19ec0f089f50c261abc4e38307089645bc14089e883c30784313953303c2189c10992c901a9084e4b6899f036607144ec89c703df182c03c41e1819e25b40d98019016a267c06a89d904ee19844e341c792da27620dfc4ed0a6206ec3e98e0710b506ee07d8f1a836706cc0e381bb0d5e06fa0e3c1c70366265c00c8991075e036c412877d039a26244c381d5a37a09cc6c541cd852e0b7c12d82d52929071e32f8281037f06cc4b484fd037700644c8898b0c1a265c33d8969132a003c2b483a9220607041ae8f4f037d06ce4b48019132214d40dd868f0d22243c4c9898f0366261a0ddc6a702421aa20dcc0ed1d1505a6582869d1d5603ec15081688367187c4c18613132a16042cd8495015a004c4c240ad85c202b20a2c4eb028906c6291826c83571ac4229418f8a4a06ea0c6c62506f5062e4f585ea82f71484a2841798d6242eca24416d8c0e07820b2c6af11ad058633b8c0082bf187441f415d8ade0e620a8c2971c5504de0ea81cc826b18743844129813e0c7a093c4f112d9004e17f801281db0b849bb80ec824723d4087408381a2020a090c2e101db43cc0874083946a020c59a8b37001e25b403e80ed0382036c40d87e1234a417406a40ed81c2020c59a8b37001e01fc06a867b22060d747a7836281072cdc07681c100fe054c4b68b1701062b8c18080ed01c22cdc0e0807f01aa19ec594860d0072004414b8d5d20fe1352041c0e116522cdc07681c100fe0354306803912da2c5c33a812101b620644128b551e321df458382fd232a362ca39853d04e6020c5974121966e03b40e0807f02a503b607681530242186407680d5166e19ec4b68b1701c22ca400880db22de206c40c87651e322c1c183844a82432cdc4b68b1701da03540708b290c1a41ec59985750d5e2b8c1808153052e15cc34b85250a4619cc5958465165d03b682e8a3481cf006406a40e18a66187405540df8c0e109206dc0111ac1035662c896d1662325c18380d119ee054c33d80110d42008441286270efa362c97f82730b5e2eaa068d0f30899033e02d851c819b166c0ee94f91d95031e3048e888187172490587eb06b502fe30d83be8177358440d8fc305d618fa05cc4651e4639fc20f814b1e8102ce309949505be3ef412d86350a2a02cc078879905ad013e6dd804e816f4bfc180920d0ef102d64f881c5133d02ae3a19421085500ce0f7803280f73e943ef40778c2618c4aaf87330c85014e0298b7c80bf03d407e81cd100d015e2b4848e804b169c3f585c08033186c8668018803718a41ad88412499006600c90f9055a1b1c7f9930680334b2400c805f0c36383c31c83dc803300642a6861b1ea6032c32440199ca2017c02b807721e6000c4b6905d0c3650ac00c80750c8500660128019235a006c44d839716c201f203bc0ab014e154a02bc05706fa417202bc0770c5e14cc02f861b00f64c2c86686c5121e19a4333866b090a12f41e5805680f701dc317805f0c3643341f583250c9101e6102852680ef186c03d85591b7a01dc05a86c51ae201e205ac0770c3601ec324855906661b1403cc259000901de30d807b0c8236f4324855900ee02d47c8819d0d8a0c9403c9352816b12148c6407b8c360ab42aa85950c92190403894571e8d01e68088005088e539203bc0770c36239487984f1089901de87c839b066a033430d93c7287a068494d817700ee1214394407780be186c9559443008501d605480ab0c79017e64e90f91b5215bc30d85910c8208e46d3405d97220c1c5d140578c3a109c21080c72881014e2b88c38809f13ac467829e808339c449b4035801e440a019c1dd0001006e8d6930b0ada197c605801a80632b241d18aa6805f07bc0004021860e0fba00ac2df292e1efc0a68338802715ac3148006801314cc29a8038800f182c10282930661000e001930728360f5c1c583db0cde46840038b672131001e001861b00421662001c0030b1e4caa001c0e7043e00fc02a86c71ba24fea000c02f1d7e02ec0018e650062001c0008ec1002a))))) (q (q (q (ReplayFast.packedGroup 6 0x274046c2c105a9016600e80a7052e023402586db0d32118c7ad84e1106e027408a9051013e20ca025c05b003b016414e805902b652542708dbb052e029c231801d0916317c1bb8df502da45340b3804b0af2338a0b6c6990d7e1ac4021824125da083c002944d05820f520b3c0a71b76023414b869908c6453430f8166803b01640ad8dbb014e1a6423186c30d8200720adc4e11b76023414b80a70d32118c9ad815b10162e7499186c30d820e2400182451df6059a02cc61f052e038c02c404b88c6012c187401d803a010a046c29721e20a5c242914d0c460744122808c82cf15fc1a9801d803a06f20aec5fd1a6a180202cc743043201620adc3771015029e47186af08c64fdc2bd857d052e26ac071861901ea138c7b0809f014e02a41228e2d2a56454c15185f321bd000e272804b11c60454237809d009608ec90f80030e8240f4377404b8096045434c815b07ae52620adc4e5009700a400c80f5009505062b385c904bd04ce34a83b6822f07c405882c48203098432c818e81f3028c052828d01f1036618683448177006408080bb0266045c00780d90c7e14340b6819f0281036605d850d02da04cc26380d90aee203c07d804702de01c471281c91459036605d850d02da04cc06c815b032e06744d282e31c1e48c20adc50d127605b20a0c5cf0c12134c68341018266131c608816d017605741c388fd08d2119c03f814109a604020a0c8611e6904064a38f34817704cc08b800f020230440b680bb0282134c31f860d033e34220a0c00f0c7e18340cf8a0081770404608816d01b2056c0998117001e1ae40a084d308c224948d380bb13a9050635c84c7001e358440d87e102d22b1a080c13301b2070c263835d0202214c0b68365060904ce08b800f274a006446186070c7e4e9400c88c30ad2181c106869b07520704a4a89df05fa31aa06cc0d9028204cc16686090a521ac408b84c7001e358431f881b0fc200642b188c30ab63824a8891a50a7a070491a80390c4e06743238beb0506475206cc1410266131c743895d241e0d742ec80d902ce05b433d80350a1a01fc1bf8f3482cf131c0d3882a8283131c9d28c11028205b20aecd4309a628920a0d4a5105504ce2638133001e0504296869b099205741be88c282bb057433d8117098e003c04a86070ad235845058f2d104207040b391bd05e621720b3d4950575057633d869b022e131c00786d71ac2277c40d87e10ff200644618607084a04449ce41178766045a0a0c4c708ca483c46794e706ba05b49d7850c82674e9460888cf02d9045e08b82cd026600644614133801e358440d87f90cf64e9401a840b083210449b186270c8e179472d41178266131ca528116826706a40b381410a4604cc263811702ba134c6848eab06ba070e33d803482bb003c50089fb0cfe057488141a98266131c08b815d022e04cc0b3880f02da136c26786b722a2011450a416d8092134c13141678266131c08b8167101e07dc50641678266131c08b81f70282148c40b415d86ba3aaa0a0c141098e045c007867b0d42206c3f088190266147c33a815b02da4694148908282b735042698a1e828304cc08b84771a7a134c50d41339422148c16681330d36230c1be84c882674e94007813308f64eba099c13302821314690414189a6301c5084133822e131c0998089026904ce0998bbf0cf6088a099c4c70cfe00d41ae8852822f131c08b81330282056c265867f157e00d41ae869b10a60a3a0a0c133022e131c007814109a619fc350881b0fc225fc01a91a506ba070442980388283045c56185231556067c1a64133822e131c0a0815b15862b1429181331555056e4f28ab68283045c26384d312f625dc291897512fa04ce32a954129ce11a40a04117869a131c09984d30cfe045c907835d070e25fc01a897c822f045c1d980190a21045e1d981168267131c4158019158a05ac08bc6b700721e440e085690751038629888e312760b8c49b84eb0412119438d40d3a18a032404b8f42806f11f401b84dd0f861bf2066c2fd11b501d629d84b280e3389408b406d838a17543bd8735040101ae77e8495055e01b403780711d2e3b9c0668e8305860b047668f01279e06a40b3806b1cde034c16d81330bba178c389905700ea166c8af406b9dfa12540668e8300de3b9c16182c117c601b49e7806b1cba0abc1518ecd1d5a2fec39e8d9a819b01ac72e806f1dce01b474b8efd055e45943809045019a39bc07082bf1e024f3c12a8d9b05463ab2070c06d1d2e4594383872d00de3b9c766891b05462fea066c2af00da3a5c8b287010dca01c4781806b1cba37e47824077a67201da049c15b01ba024c06689c51732324429a84b3036627540708fbb1362006c0ae40e1819a024c06e8b990a6a13c42ed40cd81ba049c35680dc8127037407080931e9a26c49bb89d30366077400c89d104de07fc4cd409381ba03849bb89d309e2056c4e28fbb036626c404983170036275430980cc81c301240ad80dd0032274407089c906ca070c30989d51afa14944e5838112dd070e4e4836503864e7c4b741c382b61abc35889d5139e148c6be402789d6009a0aec89f13a5056e0ad81b301ba17542e4804926ee274a06ec01913a2084c0ae881b0fc2070c4ea80dd13360896a7981b281bb275c109815d1036206478c8fc301ba) (ReplayFast.packedGroup 6 0x136032804c827f00b40328067027d0456005802d0cea04540ac852502da052c03f88cb0602556a0a5c0650e8e07040a5804d8eca00b4033804c82db01943b2802d0016019c14c813e82b31d1c005893900fe07040a582991189052e016806300ce0c04aaa41158f3a04543b28149805a019403387c911dd02661ae8070806f00dc005802d064201f40a4806500ce00b40058321013201f201bc00b005a0c8403e803700ca019c04cc0db10361d940ac4037801600b4190807d006e1fec5aa80da806f002c016832100fa02641cf806500ce00dc0b680db0296206a0b6c00b005a0c8403e856d261607a4005800f00d2019c80b82591dc900de005802d064201f401b86530cb6078440d8765003200b40338f0d11f100de005802d064201f404c839f00d2019c2f78627006e054440d80da82a300b4032806702971d9409fc7c911f100de30e800b005a0c8403e869700c215b498591ad1fb237dc8f88311027e00dc47b8646813301a4033923e806f002c007806900ce3db4772402d801600b400c8037001e02640a5921d11c100de0a8802d001600dc00c816d005a002c0a58183073e19f4454418384ba358a0b6c02d02a2002c4b680991ffe05b406d800b02a200b46b0867d001e0e7c081851882db002c03088a9053201fc09b8c7110c9052e01680db001502660168151001600de06d808e805b054440d87e10f621fe400c80991ffe00dc82395350016023ca4b80eb292a070412d80110d6224cc3068101005a24f449f81d7073e11943a640378eca002c03388f9006e238400882df2a6a064c76e411580d2018c30690c68133206c3b2800b013252540a540998016026408a814b811e238401b88f8822b0194031806705be525c0c98e3d1d26052c54c40998016552408a88f90132023a08ac00b022a023c01b88e0822b552404cc25b05be525c03280670a6a2a6404c91e71d2500de032806705f500b601b800b00220184032806900c6096c16f8297292a525c0e481c1127a161c1cf85650d2e19cc0168e951c9a052c17740378d5e00dc08a402d8d2e4ef41ab802c82a3006448688750a6a002caa4807d1226052606d903f208d02e603f800a809b1f2445f400b8172002c43a804d10d2018c033886504ee0524436830b02a21adc05b4149a67205220a8c00b017221d4026886902a2220433c886504ee0c04031806702e24b343bc860b0c1e1d1c449888d044e070490241518172002c43a8865009a21a413b814900ce13b47dd886d1d5221c2026c151029211e40058889022a0194034902b0a1222044428531009905463e7876d02a1056e33b8b7a82b31f2447f4151801602e4032806710e21f2443a41499132002e005806900ca05243a287c502a225440ac800b02a225440a487450f8a01a4032902b1f5625020a8c00b02921d143fb801912b2411ca9a89648293002c0a488d10172245c031801912b221fc45b41498016240c0a487690ed61ff43e6815b12a2054449a812d12b2411c17c896482a302e400589170292413c17e816d129201644a086790a4a2054306815082db02e4005891702921dac3e6815b12a21d9c3d9904f05fa018403280670d0a35ec29e93b302da250433c85251eee2054495860d03a625620b6c00b02921dac3e6815b061225420adc00b01720194034902b128201640acc5091291052605c8917024b019403387c8812f1f24479403b8f9223aa005c53500164ec4244803780d2018c03386b11b2a00dc6b5815b1add00de6ca86f30d62022480f80372812086c00280b107fd00de6ca806900ce374c85a8dcb1bad002e034806300ce002c6ca907d1ad6374c80f8dcb225d002e9cf800b0c3a00ec0b6853508d5002e0b6853509e23e6c0059319006e05242b140378a6a05640cd809680174ddc7cd81bb073e13c41e2816d263a4e7c29a806300ce00ec0ab800b1b2e00dc0928e430be2239cac892731c76397c2d18e54824b181403180670306390471385f111ce049471c884b03ba21320c1c0b900c6019c23e88c51212228c46e8277061602da01bc06900c6394c72c8e29024a00da0b6c5350bb613c429a8e0682cf13c42b18595055902e605c8127824e1ab20add2590355045690f8d94817322640ad80b90a6a0674034806303160de42598941126a259408a85250c121e6c20e8369225e25640c1918d03ca3f5c6ca415b874e259446888b70316250408a87df033a00644ac912f038a47ec11e8934822b019403487c50fee40ac82389510472256205cc535210209cc05c88d1022a55244b24115916e04540a8c01912b10456305806300ce071482390db045502e60ce907281530b9c27d40a786ba02e204fc60f0c7d027630e864480b3006436d84df1f5614c40468471255655241e58058811b238c02586db25aa016600e854f173d01361e6804b231a0af2025c6db071254f4025801d03921b6c1bb84e308e609bc02682e680971b6c1c48377003a01649e6801d00b20a7436d838906ee36ec271804b0c322fc202cc09f015208fc122884923ad012e14e8dbb003a008c025805905d243ec00e8b5122da48c202cc0230096007427087710fb20b9a026c6911f8d012e27080fd02a20a9200ec4630d32029c14b801d009636ec27086db06ee016433386b107921004002809d0d323f7c21f804d0d32023204ec04d0d32)) (q (ReplayFast.packedGroup 6 0xb443078bb4820b0abc04a810518920abc03e8b21224a33242ba8153024232ea0a9c19113c504865b689a2820b0414157807d055e02540988ad2820b0c2c157807d024209cc309810525d242ca090c2af0616025434081050d4220943be8577064d041615780950b9a28fa06ac05f00b5030660183170949022604486250a6a299c45880c107d63fdc05880af22b616b4900803b8d621abc01d40cf85fa24ba031c0cf02a63a2c08280631545033e0908152810719dc30780f280c7033c00c8083031e03540d3806300b62dc42e4801b175a19dc0bc8a3b038e2e020bcc6af02f23ccc52641a792da006406a8b93031e020c7d98140831f147c0bc89b90d8906362b3830d05261a0c0ee85c907da0b3c3ac875d09421fb424e85a882f305e435f86c3091105e6041818d01aa25b47d986c30d7e054c7cc8613031e2e4c6478c9b187e4ce40e28179040a2fd46d58f1f29bd063e30986c30d7e3e64041818d01aa25b47d98605034e2e945d68b81060e06a45d385250c060da43ba818f0fca07ec89b41a982a64ce40918a4c834f184c36186bf02a63e640418277034e317466e9339060e063c5528525024633920d3c083031a03540e286c30d7e054c7cc896d1f664ce40d08c510eea29d40918c52834307140f7418f831a035433b896d1f66181479b86bd1726326c3a58c3e831b1b0c35f90ee82f3184c4b68c9b0ad210142c086c302a60d7417882bd09da098c44f920f19320b2464a416d92da016c03e415380b600640a9409d8c4e02720acc2f51995055e004852117350546004826703e611fa0a5c5332245025e04b8cf0815b061428f9064806b13c43564009803232c401a8cb3015a32dc2e2814b0c3e05445fc80db10361fe40ab81c1001211e42598cb50e7e181c948874f199d055e0568cb702a22fe406d881b0fc200646588035196617140a585670b0e46943068cb52226327a0a8c0ad196e052c30f801919620abc1c2820c815b277400c8cb1006a32cc58d85c90296187c8798cad08f202b46578bf929f214fc0ee810b1d9e52f473c414b80322e5c658803519662c6c90587df1f4a052c02d8bf907da310a0a5c019029632dc5cb8cb1006a32cc9bf933117f1052e6588b970c1e00d465990b7163500d600c8cb1037232dc58d867b006a2e5c95a8131196900d60dc8cb7003232c401a814980b6088201ac479195e187c0dc8cb7003232c458d85d31ac2206478c867b0262190465a8627006a4bcc1ae93551959002e0059004827f002c99f40178016005a092cd1f177a081463440e58ec22e1c97f8a3880b7039402d8df4822b4d6415540e585c2038e4b68ed2804b181c314802481a746946a88bd524162d7205cc0a3014a423204bc3cd0e45024e0718f10811b0b94a9b802e80d309340d04067803230da02fc5ed1136017c1c38e0a80cb042c61e40498c26183c9058091271e18c410193570c8900ee30f90a70182085c320402d809200b44f3803b130101260248019144d01260248a0f00ca00b44f381b3012626bc48e8779060e04440e2860f01ce14840f782290122288451582030aea0392032c02d13ce06cc04989af123a1df45318a030c2201340248a0e809b19e46da402d805a0064513826f009a2602016c96d012618747ff8a2106fa289c33b8981005a14ec01b8a0f2a92243c4d7845f1456073417f85690a6e270c343923929bd018e180814080c3172427b4049805a260201dc321025a289c0168a0f006e280c1b485250c1a19e40d985352a9228ac0498a631afa1dd41838632806f187c04490a70502034c6bb402d8a7203ec01b802d011225340ab8179050100b607d803703c625b44f38863017e289c0d980490baa11b483f89af005a1fa4112920b14560d7c048403790c602fc51380fb0366280c306803b009225b41b285d5278e07040308f5f272e11e4a9a803680c300ec4b68a628077218c05f8539160a13ac01387ab0c6a529401d82b10b6a1e64309815c804f2c1434e82a1004d01364b681b3135e280c2c081c5074e28ac01d8535033a283c8fd87e70f6e4e1450c8751022500ee5138981006f26bc51581b3038a062c4f381ef0125009e071907f0392009a016c77d123a024a005c00b0076206c06d804d00ca019c016800b0cf64f14313803b0ef209ec01b404d806e184c01d883d005a235492686271036002c6b0806300c2013447c4061806e15bc864905f1fb2492c924806080c7002c04a801911f1018601d881b00163c4c263869b00c24f2447784d901b901362e988a0807700ec3b2800b00c2013414c813f012e22842e980b90392073c788806303821d9409f87e1006e002c0308069031a0ebc8e1821106ba290c1cf40698eca04fc7e187e1005a0c84032806911d6023430688f10b1a14241ae8f2311e502e6016832100161a6c9e3806381f621c2026c04d0e8e00b4005806300ce01fc0e08097117e4fa445040978eca025a01dc7650076052204bc125005900ee08a80b900ca1d940168067007601a40328fc320561d940168067012e14b4259803681733f0c01b806500d201342b780b903820544815814b1182232419d80e504d644120a5c1c10eca1d1c016806300ce0c041138277029505463a3802d00c6019c4628301044e09dc451404d82a21d943a3802d00c6013443f814b805a019403387c91141) (q (ReplayFast.packedGroup 6 0x1df403cd2a11b15009e0138079000e023c2cd80db10361f840088581009e52540e0907b0166034c27f812081670b7ca4b804f002a3d2caa4407984de001c013808f0b02013c4b6825b292a075c0da80b300f22d6a059c69704b60b7ca4a820b260a03da03cc007004e023c008867b009e2f4c95a85351aa2276c50e818b1a1e39ec6964027803231fc5ac8007009e009c1448a1b010a3534357954902063e6c6a582b7224a30bca4b814f2999009e4a58b59000e013c50d80851a9a1abc0598f9b185e358c8928d4a800f001c027802700f24dc407d8fab008e13ac0364079804e2f5c64182ff0032353c5af81c5000e344c3068677102605043f2874901221a7c6a98205245236ac207822e80db016c08740278032001c0278027023601b46988071160a360403c406d800e344c292861f023630d4013806d0122320c02780071a2600646a7860d0cee1a7c0ad88bd0fe62bdc663415b8c3e095c9be828700a9046e0138c83009e001c68980191a9e183433b8297292a41fc663937105fa0c1c79b82731c19009e0368091000e009c34f8d52804f001c01393711a6207046418d130032353c306867723f61f942c9811a804f07240278071004e01e64a98a2d0201009e0278953004e016a036cc8316be001c68980191a9e18344a985c900da07040e4893d0fbe3e941f68c35052e016c03c8093164501e60278b5f1906001c68980191a9e18342e4806d038224f43ef8fa507da30d43f2867726e2164c66382df046e525a036cb5f000e344c00c8d4f0c1a19dc027806d0fbe1f947d283ed186a0a5ca4a907f198e4dc42c9406d8032353c5af85c90ace001c689804f29a212e40318b051a61001e00380191a9d001e027806d000e01e40608bd680f3320c0038cc700da30d403c81731e1e354c101938f01221ce45af40798eca1de40b88b5e800f320c0368c35009e14ecaa48d530ad20de45eb82ff02fa001a036c04f00da01e41bc8bd680f3013c29d806d2a92354c30e86c5190608140c982df1b9901b6663806d17ae183c641804f0a7655245af8d53038a01e2036c037009f0064036804f02b6058417286ad09de33e4332918482c3013c5478161267229aa0b0ca3d02b6295400c8acb009e01b439c93771599056e0ad804f00da13a430f84f11c1a0a2c3b7801f1edd056e027937700d9046e1378cc6809f013c568406d80b601b4080c1e711b102360e2941c811719dc306815b1e6e42f47af86df0cb607d2036c019159614bc51e808b12da016c031808d00da25dc4f08a07137a0c2c1f88083143e269c3578f2713fa058403b8a1c80db25b4547805b14d614bc51e808b12da018c1858ab909ae040428f91f900da1894055406d970e039413b806c820302342c283f10c1a2b3c64e8aac8117018c00c85d5159501fe30d83e90b6e49141c18cdf0ade022c1c7404f83061874027932b00fd013e0b680db104a1df440d805b0306046c046818f034a2954961804f02021d820d2cb5918fe2f4448e8cc0831f05b414b805b0306046c16f9497292a168457c8cf882db060c04a818f003231fc0be816c831f025400c8b588203060c08d867b012a016c08092b5031d060e0c180390382046c33d81a510121f4c00c8cf120f64ad452c869f159906960c1808d0aa2282c31f8d63147a02542e680191a95060e08d80190241046e0c1811b0c1a2ab408d81830c0e063e2999549159d046e08d808d0aa2147c0c180db10361f84008861f2a9212240c78acf06520c620c7c039201e29620c1c2991595046e14c808d012a30bc63f8b59020a44944b68d4b02da189c0c194df0406046ca7e8a0b19e209e43914183861a0a4c3b3876d16aa1d6c42290ab10ce131c0d2853d0da634f20b6cc2f224a352c186818307e5046e10186050c4e177ca7d8d4c8203076c404408d820208540b686bb0d72222c51e8a8f15960234568867b012a174c06d8297292e525412d881b01d607040e487e11e5a41ec8d28565159a2b3c3af86970d5e2b0c33986dd01262ae2046ca3d02da046c046953714d60774566416d842a040414c81d1151e1404568410194aa0bfc53e4085810a037c2ee800f0cf61a84412877d02da3434304810117a2063c617801519824fe417e81850c7e24ec351418f801e19ec35088191f4a0644149830d12ae34f415a862704fa076499e40158512187c00a41019a1a18245ac85dd001e19ec35088250efa206c3b2891d05fe05cc660863f185e27ac351408581be1774007867b0d4220943be881b0eca05b430e81010a7602145928b59031e24740b98cc1185e0a5ca4a82df121e0b520c7c1a717a20bf40c741a797a2091c0c7c3791981040606f80191595037e2ee800f0cf61a84412877d10361f8410691a502020704a4a818f01be2a3c6c58021013b09cc04e40df8bba0834007867b0d42206c3f091a503825254412877d0ff2037c0ea932c831f1774106800f0cf61a8440d87e1234a0704a4a8101220620943be816d00722c140d38369031e328a0d3c5dd001e19ec35088250efa00240c7cd8b24420082080c5dd041a19ec00786a110361f848d281c1052e1ec40b6818f00722c1415580eb18c60404636418f8bba083433d800f0d42206c3f091a5038252542b487f914fa037c5c4932d04922c320bcc2df040e0c0ca4d83ee82a72eec55741219682) (ReplayFast.packedGroup 6 0x163406b8a37018e0c1c53b408d949628cc5808a8901ae3a32010c09501b6206c3f08011004202345258a33013e53cc74683b915e62a52046c095052e036c40c8f1910360044055808d149229446b29195043e061429e862f149d023604a80db10421cdc008808d0c1e025451880ad80220c1c056409f802202ac04f4021812a036c412877d103602ac06f80e50aa24b0c302802114910396a8e830701c9037e51c92c31495008601092c51b1503760cf801a81af0d741b2947300c6484400340cb8a421542055c0ab01b6206c14b801101961aec35c869b07ce2fac33d821f14a6037426c80d721da12fc1ae907b03820aac30e80eb1cda2c4c1ef8007229e3df45d040d781962fac34d80dd09b20f9c05580db10360a5c008821f14a614ec33d87b10fc21aec06b82ab049a03ac0788b130902001c22d86b128ca0c5206ec0dd1922130a06bc1c1234a0d7c5d040ab81561c3a065c67b003614c427580cb01a7552400740cb80361ae4350881b0fc205a41f340c78156294c2e980c7015a181413280db07de2094313877d1f7d02b6576863f015a469a063c5d316022e5433d863f256a147caa48ca8816f183428b40ab855e0882051c5352a920832023c4eb008d02165e080092af2440202cc28920c100f68629453007a3dbc02a92152102410c05182df28ed005656b8059199a25b49c28059010a30e400a8ad6810b3224149830d010a35140039117005902160428ad68153525416f9497052e0c4c06b4033855e00cc048405995ae0c8402c40a58eda3c82042c08500b3016464440858f961ac40424015999a00546668535014a4e7c48786af09220b7c33586af1c063732052c6bf199a021629a95490502021464440158f9600544b6853d021223a200acc8903160de49d88d37000e356468c81b10f9a210c43380151871016691e8058810b02146ac8bdd040a0bfc68c8db3014204e41d8800718f204bc0544085833a256c04280a502520b7c9b44085833a256c1b592150a920a1419e84930c8d011e07d8eab02de4c8c023848d063a12aa02ccccd16ca14d417e95491ab2016400386b10f960a045ee8db11a3209dc97f81ef20761df40e08c39009a0a5c83f8d3680b314d4aa48ccd010a04bc05580371a32019c02c877927f20614862815480b3148c6ac8ccd05fa1fe4400864b0c9a016406340ab9ab22d945ee84911b6209dc97f81ef207602dc3bc81c1187201cc3b2829702aa3c8483f81850ca234dc290832a810b14d4aa48d59199a2d940428bdd28723ed497f408589ea14d4aa48d59199a0bf4042803700b234640338c790153148c28340858a6a0bf432b86870d0a0bdc61c8d450eca1de49fc8083830a4e0c02d405989ea124404184f50922080c666861f00b2351447480a90de10166248861f219a001c02c8d370a421a2c1018d59199a0c1c17e805b18720214054c2730e86090a042d1810bbe4b32041c0830d0a49ac6a283b509ca3834065939a8107187c0038ccd0106351447492a10de1020e6ac8ccd060e0bf402c84e51a6e1a2c290808300ce1f1c29a8ad681070c1c17e85330c761f1c0c285df26f101de0e48d3280eb30f41868c8c8037016c00d404f958a29fc0c88a6c805f29c43468ac8804f1a6c8178833056e4f1a00dc019001705244b6807d00164ec400d400b92da002c00dc10514d9002e4b6869b015225b40318a09215620943be807d0d5e002c5ff8afd00362de48e98a6c803755dc97f400b92da01f41d38104800f00640038027001633040418bfd0036018c4f0807500120d9c26b804f072a311c18b830d1dfe139c017404f8036013c30e853b015501d6041801b000e048c027402f80361134003402792da006e00384e90032001c9bb800b09e21ab46618cb9009e14d400d8fbb163e2ff42e481dd005e278408f810b09e24ddc29a93750d4e066c32f8e79022e4e6a00dc00b000e00d4660400b80360064003804f004e002c6a58b59010630bc1908bd1251a09dc6c18c7e801701d4005808317d901d60039339001601d4003830715f62ddc0e280e703de30c403b8c3281074ce40034075800e009c027400b800e013c00580278c3e14d448786a70bb5006e0dc80068017001c005851f004e55245738bd5003606e45e9401b8b92006a013c00b00ea1ce428f80070372253c0138007009e06ec5db40758016147c00388a7004e12ec0df8b46804f18747cc81671371002e18586770016009c4d380f30365002e003830b0d0e19dc027800b0602183c0418075209a4b344089049114a06140c481870a7a09443d984410a6a18bc9ba855d027e2cec03184ed1eee2d1a005c04f000e0abc57385352a922f54879800b023e02142ea85c900c64ddc5e9408595ce001c00d8e8101da2f4a03ac67718ed009e027860f0c0e18344d38a1f00ea27f2005cb77134e042c5e44007800e009c005807d0c261abc9cf804e8017034c00580df000d002e00c800b043a001c07b80da8017002c06980070532037c003804f18fe021450d400b9712009c5cd82fd000e00446b280db104a1df46c580bd118e206478c919502c6008412880d30c56013c00580190109034e02783a701a6001c06d88250efa009c6628c8117aa24745ae40f7904a1df401381a481a7013c06987c123a5034e027802701a64ec466240d38c3e001c059c0db104a)))) (q (q (ReplayFast.packedGroup 6 0x206c3d882990d5e2e7c23c80070006025c2bb8551118632143098039000608cc11a86450c4e17dc01091c1081a2aba010c0032af242ca006c02308f2001c010803b0072003c30981af0d5e2e7c0e4800b052e007c14c80db10361ec40018fbd001a03ac0b2890b054e230c1ce815d05a606b411a848719fe0fec7254045805204dc2da4023801e00ec00580030032552428f89a50aa22bac011400d813600340bf8c26807732740074027a92a525c9c082a8801700640058027000629b48928a7e804f00840018ad28047000c52b40218262003a00fc257039e00e2007c0190036008c0108027003e067c01c85b5001e00ec083400f8006003c0cf8d1719e218fa01dc0270042067c00f8039056252fc013801f0042067c01c82b100761f5c0a1403b804e007c010819f007216d415883fd015e04f2011c027003e000c4d24021804e007c00189a5003e00ec010800f000618fc01187228077009c00f8d24804713cc00d4021804e007c001803b134a0114010802300ed011605d800f1d1e000c02287228077007c01d40459ffe144201dc003009e25f2013c02704de01f2013c26f0c3e007c0018a7f000602cc548401f8006011402c8007003e23ec01e803b23a6009c335818100a900ee06d8b55000619d40ca802128e6032c63280dd18dd007e01e8059008a01bc8e98003000e036c40d86750076031c351801f10020bf40048ccb194a35e4176401f8006007c0ac406f8006001c0ca806f00e201de00f8d5e80e3006c0cf80cb015a0022037c0db16aa000c33a8d17018e51cc0658cfe80b31ac414080c7219a1814358828123a6011406d88250efa206c001800f0cea01640c2819d032a02144008525045a359465240598d620a043b990cd0c0a474c02280db103614d4001800f0cea01640ca88010abe14f4001822d234e007c15c957880b31ac414091d31d6604e400d82df014615249b44045807a01f2010cc870c162e2a005c00b0032000c5908a3f0a6a552403e8b0f003f0bf405986050159002e0018019007a28fa001c0210006007c005866d0ce2119c232806f0072011430c81c900b20572022c0e70442004406d881b0fc2000c0378039038246945aa801f0016119400380450cea335c7b1406f80e207040374071808a088406d801f0042206c3f080110c1a02642c6406f80163a9400f400b803e160434d806f00160c6c04a406f803e0114306801101b6206c3f0801b00de000c01c81c107561632037c539160a2014a56405980de024a022c071003e000c01080871f56187c022805900ee32846538d6110323c6449486af0d6232a4003853f2955016602c8724810f025400880030072070406d881b0fc2469400f802100e209bc30f9557195101c603886af003e2e7c0104071864201f4001802100e2319c30f80b280e301dc6b0881b0fc2007c0018021226e46941ae81c100e200e203bc01f0b020084455800f00221864134800a803f008400f820d2762025200fc02101ce01dc00f80870c1a036c5aa867508f23012043c0e7003e0024010861f000602cc630401f8006039c00f801101b6206c3f081c100ee02dc544801101b6206c3f081c1016e008430f8003016629da03bc01101b6206c3f0801f038201dc05b8021234a039c30f8003010e32a40598c66810f4ec4010407781ce002400880db10361f8400f81c1234a008430f93b1016631ca00fc02100060a5c15580391b8611e400f4027814202e200fc0270eee02e2001c3af0042189400d8c9d00060dd400f80d71909007e00f802b033e0a5c15584291215000e1d780210022036c40d87e1000646940e087f90c0e15a489b835d1b9e327431294950fea43342014003804211e400d8021033e0ebc64e80df011201dc043808f000e006c06d88191e32206c3d8802106ba000c07280bb292a47040a88d2713de31ca03bcc9d0042006c0cf83af01be022403b8625287e03947a140e784de0082072c021039e070400d80db10361ec43f0801106ba000c2c4858d0176196435b847f157d022623c808881bf0084312814a81af189447b823526a6108c360864524f20d5c46f4003800603fc0f5408fa18a385a010c021011e1604011c01b292a525c12d82df270216d415881d70146008c29e80e90606165c15440d38c263274a9a815c81570704a4a40a385be485417180ee811b479400340218042039406f83a701ae02ac33a80d30c3a02342f48801219a055a046c0d30c3a039406f80a301ae02ac33a808d219a2004056879281a7028c14b80e501be0e9c00880d70156160468b80d3015a2e0c10f8b8481cb037c1d380a301b620943be88210e6e004406b87470fc202ac307853500360a5c07280d30222039ca7981c525fe482c196827710fe07f41818185046201cc0ec855f2706346c7f78ce729fd039e0568b0881cb183c008861d219a001c07291371d1a032c5a640e586ba247a06fc0dd0b02031a06bc81b01b6028a069c5810a6a006caa480d300fa036c14b881b0fc2027c004821f16322e54a798ca8818f006c04fce25008d02362c0808d0c0a4eac68b408d8c0e183c0558581075e036c40c8f190022181429a917f2a92001c6af8b8f003635944f7818527062f32010c01b0042067c2c0808d0c1a054a046c6750156025400880db16aa206c3f080210036067c04680390382) (ReplayFast.packedGroup 6 0x23c029871d002a14c4aa4800d004a013c009806e811f0d3c2708fad006200540488567033e012c08782d90db50236270801d08c6142a00ec01d011a188402d408d81aa007634c801d08c60a5c04680fd014202cca4a8015003a016c14e84630d32023407e80a10252118c00e8699052e023402d80fd01ea02cc27080a1033e043c047800d013202dc18a83b50c9e478405380db03be37d2047c05b053a118c00e8699011a03f4050803101ea0a5c357808f27ed02de0488677053a00c440a87f710221f8c030921306ba3cec0278e9d00dd0266a9580c4811f26ac3cc80910132050404740b39afe0a8c01f40a18b7235fc282408d8d320074231829700b64d6c40586c10229018629a80910cee147c361813901421834046806102921a0c94a9048814314cc063408d8a62006a003c00b011a001c47e80b725ed00d622380bc80231aac4b68035002a0ed40488567075a02cc22480230a9643141eb8f830f12191c7cb8f090c4e237c6ba87170142240400840b5aa92003201ec0a70501008e01e80d912da00d400d826f12da00d4011803d01d6525c065802101761a1c038829300320a0400a810f018e07141b4802f001a04c4aa480911be602d4056402fa0b205ca011c03d01b203ac4b68035292e366438b86af001a006400a8569005a1a2c05386c1270601c40108107005e008c3a884a10f7a1d8a06dc44501790366075804192da24ec0708041066a191a066cfab00d902fe1e2844e817b13d41ff40b989ea1002003c51b000d02de2a480068167151c00340af8a56001a056c529000d029e3588006807f197c01f40a3814625b204fc05f013d00962e4802480bf188402f403f807e0b52031c5250a0500c606580a7027a1ac40568b9f0176006400a80c700621aec03880af00c64db43ef90dd00b60082057c1311105029e05380ad033e01b2053c0ad014e11c426f8031015e02cc0af80ad014e067c4b640b38d2a118c30b85750b3e175a057c0ad014e11c408184df0caa00c434a8463023a4c02053c0a7006202b426f813d103a2d12053c0ad0db6118c26f838d07220dfc20d813c806302b4018813d0886006400a8023006201c4056813d01221acc065818d0042016caac8882806302b401884df02d500c605680910a3e1adc3418019002a00c430e8091015e14f494a819f00c6171c365883d0fc21d3c05385c0815f11940cf80630b8e157c3eb91e521820f7c7a8800d115e18a41fc40318c3a02b40cf80630122006400a8683029600c494a85a510821b2a056c1111ffe0482053c0a7001902860cc89010565024e9058090811318dc320408382ea09bc30f8c268023039403580d9010d003e09d8006801b02e40068083001e02b407d814500b60302006c0b90126020c05680bf002a047c33b80af000e0224006852301b6067c01680b3016e137c050853f08c2016c00840b78e8604d2059c083033e018c01684c709a204d431d80a1029a238a057c0930112053c0568083017e003c05b8301005a110c050911d015e011c02d40838106033405e40838172033404980b30cf2020c044800d801e02dc18088010ef2247400640838106001c059852501b6053e3588f9a819b020c054c479000d020e04180a9017b006408f40a9801e02dc0418093060202cc290867910021de4006891d0111020e04480b30a4219e400780b705fa0c1c05c8535015202bc05e9261019e020c05040a9843a003c05b80a9006602f601b806680670a4c343830705fa200440a904d29ea03343ac904f0a86150405e82b504a63c3a001c003006500560018014805f000c01740d580060352060c0030181019e0018066824b000c092405f8006017a024c003009100b6001802c80a7000c029405d80060172018c0030061052e0018e188123000c0484149800606da0a1c0030ae1031600180c4827f000c61b413d8006307209cc00314f504a60018a048247000c44e4121800621e208fc0031b61046e0018a5a822f000c4da41118006306a087c0031b6504260018c02820f000c9b541058006225a081c003113503fe001894281ef000c48c40f1800634a2077c003185903b60018c7c81d3000c62740e780063412072c0031831037e0018bbc81bb000c68540db8006347a06bc0031955032e0018a44818f000c55a40bb8006297205cc00315b902de0018cd28167000c69d40af800630f2056c00312cd02a600189628143000c6a4409b8006309204cc0031171025e0018bc6812b000c5d1409380062f82047c00311a502260018c8c810f000c634408580062e42040c00317e501f60018c7480ef000c5be407580062a5a038c003150901be0018b1480d7000c5a1406580062f3a02cc00316ad013e0018aee8077000c593403980062c0a011c003159100860018a70803f000c5a7401b80062b02007c26f00062b7400c800e8023000c61e8075021622ca007c0030dae131c90a853d12da4e145b58be1002a07146d8802d031634ec0078d1f1f363ffc04085f4801f000c6a4845d0d0a00541b481130f6a1ebc3f28f8b0b16128c0548064801b000c5b5400b88ca001a001c00f074e002c0118179001e1abc0118b9f08f2006c01d80390392002c14b801f05320044001800d0546008427281650cda15ec670900b047607ac42c806a8043003c309800b004600ec01c801101b6)) (q (ReplayFast.packedGroup 6 0x407180050012002c05784eb126e24ec1d38147000d00460078005060e021a007c00f0006001407b8001008e0332007c00300e900360008013060e03b2004c0090006014c03a4009800a02ec0018075021e00c400a867700990016000819f002601b2001c001197e0102000c00f000a09bc000896d09ca4e1400c8cf905360a5c35a80110ac2529c0cb81188003003c00c8015000a008c137801b00020abc316802d006233e43358291050200241b48017001a018409880030042016200bc2af26f615a401784cd0f1d002606e806b01be00740434001801e006c00c8015000a008c137800100ee00e40778143010218b417f802d006233e489c82910f6a1ebc3f28749004a0022000c00f000a525414b8001007e0a02000c00504de0064a4a85b504b6479ca4b8f95036a034c006800f2702000402881a30562028c01383030156006c00a839d002e019407680dd040a0da476b4017801a006400a800500461174031845d0032005400685690d1600144b6800f04de0e7498a80df024a021c76b8ed90d0a3b6c1b68361085e02fc3d38017052a029432e401b800a25b400c826f01fe03c400d809b292a525c12d804523ce0ac47ca80a3036a034c0918edb1b9a0a04073839d262a3b5c2038ed88037007c002826f012e000c098800d00fa105c016400f800a25b413782df005a003c04b801f0136006c078807d003b006400a84170df600343ac81310fc2024a00dc019002a026c002826f012e006c03e8091241601ec1f6400f803a0014016826f0046003c098800d005200ac01980350d8600dc06e80df082e021a01bc019002a14941b4802f0216133489c84830f7214f4386812b0abd00be02c806501da0714017403580320054002802300ae1b1432080ad0c4e00dc1b48034806f00542b4817b0f6a1ff42f383e1006b008406e403382621afc05383190c9200d44ce402b800a187414091bd01120cbc8628914805300140078131001a006400a802305be09bc03b814313761d4c072861d0502155c2fa400f803200540028023005a0b7c13780910ace003c03b803901de26ec2e4920b1baa1f9c07287b7007a44e2007c26f0122006400a8023001e0164032920b01861f9c00687b700c232740bd836901b9003e00c8015004600b416f826f08ba0084030800d001e0a4c21686fa8043133419f8762803b0014137896d05be006c272801901f20ab4008939a8037139400c935502d604cc6f7400f81020214061806e801319e422e86850da9001600280710012187c8e980a9006e4ec476a8181004244bc0cd8054800b002430f801d0036016c14b800f0a6a474c01b93b1121e0084897855b0106139400280bd017202c4044802b005207b47c082dc8043036c5e18004801f0024007868b0c3e015c018813910021de403c807480370024007801d007604e43458057002a087400d845f004200c4149868700ea04147988569006500ee0608008803b02a4004400f8dc204b4007804b00b5003e0e892050c3e010a004c03b00321a2c00a800f0a66002408d861d00ae013caa4939f014e0074290807f003d00760068019002a14cc30e92c3102a204c3bc87f70e9200740378d8b013a42a200ec1c510fe4a6400e404f809e014e1838070809f00c4026c0f3019500ee007800902360174026805b00ee00ec029404d810a025c00c868b0a66187402b80bb273e00f405380cf24c206149c180648077006400a8569010a025c34580570d0e0a4c05d861d273e00f483580a68013013c04a800f023603a402f800d040a0024018817d04fd0026007811b00be00340268073012a03a4102803b038a002430e80570a76019c01ec5210079019e0069229003a0f7c99b405f801e1874357939f00e9013604a803b038a003c02b80e9040a08bc3a287f702fa42a2007c00f00ea0064345800f025200c4026805710021de405d891d00e1003e00c8535009a005403f868b002a015c00782af02121a1c08d804d00ce200435e87590ef21db402f92ff1e6e037c0428369290207e4045405f855e042408d80e9012a1c540b994df01222ecc006400f80be013433c868b01fe025c03e80090136186c14b800f1c3600340e081ee80bf14d408d804d0032005403f806700bd01fe04b807d001207140f780b480cf14d402685250032552406f80d7010e00540d0800c80bf015c29a804d100220b43bc87b700be021c04280e901020cb402d818500324e0c00a8751022603b202fc057105a1edc40087790a6a017c06f8077012a016c067818500324e0c00a87510226019202fc0570a6a013448e80d7009e07141b495490039013e00c8014809b015c01d801f009e01ac33c8301009a14943b6882d0f6e032c29a806f019e061402f803900b600649c180150ea2044c02c405f8602200441e924d136e46aca6f8627025e0034101810d06aa17fa02bc05700be0064087400f8ade4174a0d8067026e14d400740678ade0fdca0d93df231e417c22383bc801f003c086404383960744096804313650186056954880bf09bc02b801900ce0054259813100c1015e00c80150c0e014e64e800c80970e0c9f8807e80931b1c1554025809215a4006401d80ae0032009c013069e0074080401380be004c0468013003a0ed472b804b05560ac45c64013869e012c2708fad022e0d3c048804b003a) (q (ReplayFast.packedGroup 2 0x4dd40004007a4760002002c0051e92032438b8068800b049c000400381a2000600c8009001e038c00a86770006000400280310272001c41d81851275001e00280150cee003c0018139001200c440a87c5000e000400680110a7e20bc29880b4800b038c002809f000100260028001027e167c08740078152) (ReplayFast.packedGroup 1 0x18005000219243328ddb009100163618007001200040bb86650009000635380008013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33667 : (runProg 6 (evenMask 217) (s33667,get4 s33667 0) p33667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h63 h64 h68 h76 h84 h90 h93 h94 h104 h112 h116 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33667 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3818,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z996 u4 4) u28 28),(R Z4855 u76 76),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1922,Z5439,Z1922,Z1922⟩,⟨Z2770,Z6692,Z2770,Z2770⟩⟩,⟨⟨Z288,(R Z4083 u14 14),Z288,Z288⟩,⟨(R Z1207 u56 56),(R (R Z4974 u14 14) u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2159,(R Z5562 u93 93),Z2159,Z2159⟩,⟨(R u57 Z3022 57),(R (R Z7255 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,(R Z4408 u93 93),Z493,Z493⟩,⟨(R u62 Z1515 62),(R Z5098 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2310,Z5712,Z2310,Z2310⟩,⟨Z3424,(R Z7792 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4749 u14 14) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1749,(R Z5223 u93 93),Z1749,Z1749⟩,⟨Z2560,Z6188,Z2560,Z2560⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R Z4881 u76 76),Z1079,Z1079⟩,⟨(R Z1971 u104 104),Z5468,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2815 126),(R Z6899 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4135 u84 84) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1316 90),(R Z4996 u14 14),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2209,Z5599,Z2209,Z2209⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7512 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z545 u67 67),Z4477,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1606,(R Z5121 u84 84),Z1606,Z1606⟩,⟨(R u62 Z2354 62),Z5753,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3475⟩,⟨⟨(R Z805 u76 76),(R Z4773 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1765,Z5243,Z1765,Z1765⟩,⟨Z2623,Z6272,Z2623,Z2623⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3884,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1124 u94 94),(R (R Z4916 u14 14) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1997 7),(R Z5510 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6974,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4211,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1373,(R Z5019 u14 14),Z1373,Z1373⟩,⟨Z2239,Z5626,Z2239,Z2239⟩,⟨(R u126 Z3198 126),(R Z7593 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z649 u93 93),Z4583,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1659,(R Z5144 u84 84),Z1659,Z1659⟩,⟨(R u63 Z2415 63),Z5792,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3524⟩,⟨⟨Z864,(R Z4809 u76 76),Z864,Z864⟩,⟨(R Z1816 u67 67),Z5271,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R Z2664 u116 116),(R Z6384 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3722⟩⟩,⟨⟨⟨Z194,(R Z4036 u76 76),Z194,Z194⟩,⟨(R u71 Z1161 71),(R Z4953 u14 14),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R Z5532 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),Z7083,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4347,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1424 90),(R (R Z5059 u84 84) u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2270,Z5663,Z2270,Z2270⟩,⟨Z3341,(R Z7655 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z713 7),Z4704,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1720,(R Z5178 u84 84),Z1720,Z1720⟩,⟨(R (R u112 (R Z2505 u104 104) 112) u128 128),Z5918,(R (R u112 (R Z2505 u104 104) 112) u128 128),(R (R u112 (R Z2505 u104 104) 112) u128 128)⟩,Z3579⟩,⟨⟨Z940,(R Z4830 u76 76),Z940,Z940⟩,⟨Z1879,Z5308,Z1879,Z1879⟩,⟨Z2729,(R Z6556 u28 28),Z2729,Z2729⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1046,(R Z4862 u76 76),Z1046,Z1046⟩,⟨Z1928,Z5445,Z1928,Z1928⟩,⟨(R u62 Z2780 62),Z6887,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z293,(R Z4091 u14 14),Z293,Z293⟩,⟨(R u120 Z1223 120),(R Z4980 u14 14),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2180,(R Z5575 u93 93),Z2180,Z2180⟩,⟨(R u57 Z3032 57),Z7308,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z500,Z4431,Z500,Z500⟩,⟨Z1558,(R (R Z5104 u84 84) u93 93),Z1558,Z1558⟩,⟨(R Z2321 u61 61),Z5721,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3430⟩,⟨⟨Z775,(R (R Z4755 u76 76) u84 84),Z775,Z775⟩,⟨Z1753,(R Z5227 u93 93),Z1753,Z1753⟩,⟨Z2584,Z6212,Z2584,Z2584⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1098,(R Z4896 u76 76),Z1098,Z1098⟩,⟨Z1975,Z5475,Z1975,Z1975⟩,⟨(R u63 Z2836 63),Z6911,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4167 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5002 u14 14),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2220,Z5604,Z2220,Z2220⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z7529 u28 28) u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z559,Z4495,Z559,Z559⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5127 u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z5759,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3501⟩,⟨⟨(R u1 Z823 1),(R Z4778 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,Z5249,Z1790,Z1790⟩,⟨Z2637,(R Z6288 u116 116),Z2637,Z2637⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3976 u14 14) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R (R Z4923 u14 14) u93 93),Z1129,Z1129⟩,⟨(R u71 Z2021 71),(R Z5515 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z6990 u116 116),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4223,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1381,(R Z5027 u14 14),Z1381,Z1381⟩,⟨Z2244,Z5638,Z2244,Z2244⟩,⟨(R u63 Z3231 63),Z7601,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z680,Z4615,Z680,Z680⟩,⟨(R u65 Z1689 65),(R Z5151 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2429 112),Z5812,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3531⟩,⟨⟨(R u90 Z895 90),(R (R Z4815 u76 76) u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1823,Z5277,Z1823,Z1823⟩,⟨Z2670,Z6428,Z2670,Z2670⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4055 u14 14),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R Z4957 u14 14),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R Z5540 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2959 121),Z7146,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z436,(R Z4372 u93 93),Z436,Z436⟩,⟨Z1449,(R Z5067 u84 84),Z1449,Z1449⟩,⟨Z2276,Z5674,Z2276,Z2276⟩,⟨Z3376,(R Z7688 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,(R Z5185 u84 84),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z6044,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3594⟩,⟨⟨Z961,(R Z4838 u76 76),Z961,Z961⟩,⟨Z1897,(R Z5421 u93 93),Z1897,Z1897⟩,⟨(R Z2741 u61 61),(R Z6584 u104 104),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3839,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1056,(R Z4868 u76 76),Z1056,Z1056⟩,⟨Z1935,Z5452,Z1935,Z1935⟩,⟨(R u62 Z2792 62),(R Z6891 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z298,(R Z4103 u14 14),Z298,Z298⟩,⟨Z1235,(R Z4985 u14 14),Z1235,Z1235⟩,⟨(R Z2187 u122 122),Z5588,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3047 121),(R Z7322 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z518,Z4452,Z518,Z518⟩,⟨Z1584,(R (R Z5110 u84 84) u93 93),Z1584,Z1584⟩,⟨Z2334,Z5728,Z2334,Z2334⟩,Z3443⟩,⟨⟨(R Z783 u48 48),(R (R Z4762 u76 76) u84 84),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1757,(R Z5233 u93 93),Z1757,Z1757⟩,⟨(R (R Z2607 u116 116) u122 122),Z6236,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1102,(R (R (R Z4907 u14 14) u84 84) u93 93),Z1102,Z1102⟩,⟨(R u7 Z1984 7),Z5483,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2852 120),Z6923,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4173 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R Z5007 u14 14),Z1358,Z1358⟩,⟨Z2226,Z5611,Z2226,Z2226⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7569,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z615,Z4535,Z615,Z615⟩,⟨Z1638,(R Z5132 u84 84),Z1638,Z1638⟩,⟨(R u126 (R u112 Z2386 112) 126),Z5766,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3508⟩,⟨⟨(R u65 Z843 65),(R (R Z4799 u76 76) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1796,Z5258,Z1796,Z1796⟩,⟨Z2656,Z6304,Z2656,Z2656⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3997 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R Z4927 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2052 u48 48),(R Z5521 u93 93),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2937 57),(R Z7007 u116 116),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4247,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,(R Z5034 u14 14),Z1387,Z1387⟩,⟨Z2251,Z5645,Z2251,Z2251⟩,⟨Z3318,Z7634,Z3318,Z3318⟩⟩,⟨⟨(R Z699 u94 94),Z4643,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1698 65),(R Z5157 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2440,Z5828,Z2440,Z2440⟩,Z3548⟩,⟨⟨(R u90 Z908 90),(R (R Z4820 u76 76) u93 93),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1830,Z5286,Z1830,Z1830⟩,⟨Z2680,Z6468,Z2680,Z2680⟩,Z3743⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4067 u14 14) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R Z4964 u14 14),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),(R Z5546 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2963 121),Z7174,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4387 u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1461,(R (R Z5088 u84 84) u93 93),Z1461,Z1461⟩,⟨(R u112 Z2285 112),Z5685,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3385,(R Z7737 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4738 u14 14) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1735,Z5210,Z1735,Z1735⟩,⟨(R u121 Z2541 121),(R Z6084 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3610⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z4843 u76 76),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1902,(R Z5427 u93 93),Z1902,Z1902⟩,⟨Z2755,Z6600,Z2755,Z2755⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1074 u93 93),(R Z4874 u76 76),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1942,Z5462,Z1942,Z1942⟩,⟨(R u126 Z2807 126),Z6895,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4115 u14 14),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4991 u14 14),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2196,Z5593,Z2196,Z2196⟩,⟨(R u121 Z3060 121),(R Z7413 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4464,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5116 u84 84),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2345,Z5741,Z2345,Z2345⟩,Z3449⟩,⟨⟨Z798,(R Z4769 u76 76),Z798,Z798⟩,⟨Z1761,Z5238,Z1761,Z1761⟩,⟨(R (R Z2612 u116 116) u122 122),Z6252,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1115,(R (R Z4911 u14 14) u84 84),Z1115,Z1115⟩,⟨(R u7 Z1992 7),Z5497,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2858 120),Z6963,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4184 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1366 u28 28),(R Z5013 u14 14),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2235,Z5617,Z2235,Z2235⟩,⟨(R u62 Z3192 62),(R Z7589 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z629,Z4567,Z629,Z629⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5138 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2393 126),Z5781,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3515⟩,⟨⟨(R u65 Z851 65),(R Z4803 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,Z5263,Z1808,Z1808⟩,⟨(R Z2660 u116 116),(R Z6332 u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3715⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z4028 u76 76),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u7 Z1146 7),(R Z4932 u14 14),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z5526 u93 93),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z2945 57),Z7023,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4320,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R Z5047 u14 14),Z1391,Z1391⟩,⟨Z2258,Z5655,Z2258,Z2258⟩,⟨Z3328,(R Z7646 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z704 u94 94),Z4687,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5166 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u112 Z2493 112),Z5858,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3574⟩,⟨⟨Z917,(R Z4826 u76 76),Z917,Z917⟩,⟨(R u68 Z1853 68),Z5298,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2687 u56 56),(R Z6488 u116 116),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3756⟩⟩,⟨⟨⟨Z270,(R Z4076 u14 14),Z270,Z270⟩,⟨Z1199,(R (R Z4969 u14 14) u93 93),Z1199,Z1199⟩,⟨Z2141,(R Z5553 u93 93),Z2141,Z2141⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7225 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z484,(R Z4399 u93 93),Z484,Z484⟩,⟨(R Z1471 u61 61),(R Z5092 u84 84),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2299,Z5700,Z2299,Z2299⟩,⟨Z3413,(R Z7753 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4742 u14 14) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1741,Z5216,Z1741,Z1741⟩,⟨(R u121 Z2548 121),(R Z6132 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3615⟩,⟨⟨Z977,(R Z4849 u76 76),Z977,Z977⟩,⟨Z1914,Z5433,Z1914,Z1914⟩,⟨Z2764,(R Z6656 u104 104),Z2764,Z2764⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R Z4857 u76 76),Z1023,Z1023⟩,⟨Z1923,Z5441,Z1923,Z1923⟩,⟨Z2771,Z6884,Z2771,Z2771⟩⟩,⟨⟨Z290,(R Z4084 u14 14),Z290,Z290⟩,⟨(R u120 Z1212 120),(R (R Z4975 u14 14) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2160,(R Z5564 u93 93),Z2160,Z2160⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7288 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z496,(R Z4415 u93 93),Z496,Z496⟩,⟨Z1553,(R Z5100 u84 84),Z1553,Z1553⟩,⟨(R Z2316 u61 61),Z5713,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3425,(R Z7838 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4751 u76 76) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1750,(R Z5224 u93 93),Z1750,Z1750⟩,⟨Z2576,(R Z6196 u28 28),Z2576,Z2576⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R Z4889 u76 76),Z1082,Z1082⟩,⟨(R Z1972 u104 104),Z5469,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z2816 126),Z6900,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4151 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 Z1328 90),(R Z4997 u14 14),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2212,Z5600,Z2212,Z2212⟩,⟨(R (R Z3094 u28 28) u64 64),Z7513,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z547,Z4480,Z547,Z547⟩,⟨Z1614,(R Z5122 u84 84),Z1614,Z1614⟩,⟨(R u62 Z2356 62),Z5755,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3491⟩,⟨⟨Z811,(R Z4774 u76 76),Z811,Z811⟩,⟨Z1773,Z5245,Z1773,Z1773⟩,⟨Z2632,(R Z6276 u104 104),Z2632,Z2632⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u94 94),(R (R Z4917 u14 14) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2016 71),(R Z5511 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6978,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4212,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1375,(R Z5021 u14 14),Z1375,Z1375⟩,⟨Z2240,Z5627,Z2240,Z2240⟩,⟨(R u126 Z3207 126),(R Z7594 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4584,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1663 1),(R Z5146 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2417 63),Z5803,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3525⟩,⟨⟨Z868,(R Z4811 u76 76),Z868,Z868⟩,⟨(R Z1817 u67 67),Z5272,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2665,Z6404,Z2665,Z2665⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4044 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R Z4954 u14 14),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),(R Z5534 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2956 121),Z7084,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4348,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1427,(R Z5061 u84 84),Z1427,Z1427⟩,⟨Z2271,Z5666,Z2271,Z2271⟩,⟨Z3372,Z7659,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),Z4713,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,(R Z5179 u84 84),Z1723,Z1723⟩,⟨(R (R u112 (R Z2506 u104 104) 112) u128 128),Z6029,(R (R u112 (R Z2506 u104 104) 112) u128 128),(R (R u112 (R Z2506 u104 104) 112) u128 128)⟩,Z3589⟩,⟨⟨Z942,(R Z4832 u76 76),Z942,Z942⟩,⟨Z1893,(R Z5418 u93 93),Z1893,Z1893⟩,⟨Z2735,(R (R Z6564 u28 28) u116 116),Z2735,Z2735⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1047,(R Z4863 u76 76),Z1047,Z1047⟩,⟨Z1929,Z5446,Z1929,Z1929⟩,⟨(R u62 Z2781 62),Z6888,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z294,(R Z4092 u14 14),Z294,Z294⟩,⟨(R u120 Z1224 120),(R Z4981 u14 14),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2183 u122 122),(R Z5579 u93 93),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3033 57),Z7309,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z503,Z4432,Z503,Z503⟩,⟨(R u63 Z1560 63),(R (R Z5105 u84 84) u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2323,Z5723,Z2323,Z2323⟩,Z3437⟩,⟨⟨(R Z779 u14 14),(R (R Z4757 u76 76) u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1754,(R Z5229 u93 93),Z1754,Z1754⟩,⟨Z2585,Z6220,Z2585,Z2585⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1099,(R Z4899 u76 76),Z1099,Z1099⟩,⟨(R Z1976 u104 104),Z5477,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2839 63),Z6918,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4168 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5003 u14 14),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2222,Z5606,Z2222,Z2222⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7537 u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R Z569 u28 28),Z4507,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1630 u64 64),(R Z5128 u84 84),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u126 Z2380 126),Z5762,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3503⟩,⟨⟨(R u1 Z825 1),(R Z4779 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1791,Z5252,Z1791,Z1791⟩,⟨Z2651,Z6292,Z2651,Z2651⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3979 u76 76) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R Z4924 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R Z5516 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2933 57),(R Z6993 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4231,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1384,(R Z5030 u14 14),Z1384,Z1384⟩,⟨Z2245,Z5639,Z2245,Z2245⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7603 u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z683,Z4628,Z683,Z683⟩,⟨(R u65 Z1692 65),(R Z5152 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2432 112),Z5823,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3534⟩,⟨⟨Z897,(R (R Z4816 u76 76) u93 93),Z897,Z897⟩,⟨Z1824,Z5279,Z1824,Z1824⟩,⟨Z2674,Z6440,Z2674,Z2674⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4056 u14 14),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R Z4958 u14 14),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2121 121),(R Z5542 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2960 121),(R Z7147 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z440,(R Z4379 u93 93),Z440,Z440⟩,⟨Z1450,(R Z5068 u84 84),Z1450,Z1450⟩,⟨(R u112 Z2279 112),Z5675,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3380,(R (R Z7695 u28 28) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4734 u14 14) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1731,(R Z5188 u84 84),Z1731,Z1731⟩,⟨(R u57 Z2518 57),Z6056,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3595⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z4839 u76 76),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1898,(R Z5422 u93 93),Z1898,Z1898⟩,⟨(R Z2743 u61 61),Z6588,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1070 u93 93),(R Z4870 u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1936,Z5454,Z1936,Z1936⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6892,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4107 u14 14),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1248 57),(R Z4986 u14 14),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2188 u122 122),Z5589,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z3048 121),(R Z7333 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z519,Z4455,Z519,Z519⟩,⟨Z1585,(R (R Z5111 u84 84) u93 93),Z1585,Z1585⟩,⟨Z2336,Z5730,Z2336,Z2336⟩,Z3445⟩,⟨⟨Z787,(R (R Z4763 u76 76) u84 84),Z787,Z787⟩,⟨Z1758,Z5235,Z1758,Z1758⟩,⟨(R (R Z2608 u116 116) u122 122),Z6240,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R (R Z4908 u14 14) u84 84),Z1103,Z1103⟩,⟨(R u7 Z1986 7),Z5484,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2854 120),Z6950,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4175 u84 84),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1362 u28 28),(R Z5008 u14 14),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2232,Z5612,Z2232,Z2232⟩,⟨(R u62 Z3189 62),Z7572,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R Z620 u14 14),Z4539,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1640,(R Z5133 u84 84),Z1640,Z1640⟩,⟨(R u126 (R u112 Z2388 112) 126),Z5774,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3509⟩,⟨⟨(R u65 Z845 65),(R Z4800 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,Z5259,Z1797,Z1797⟩,⟨Z2657,Z6316,Z2657,Z2657⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4000 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R Z4928 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2053 u56 56),(R Z5522 u93 93),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2939 57),Z7010,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4248,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,(R Z5042 u14 14),Z1388,Z1388⟩,⟨Z2252,Z5648,Z2252,Z2252⟩,⟨Z3319,(R Z7641 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z701 u94 94),Z4644,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1700 65),(R Z5159 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2453 u127 127),Z5833,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3550⟩,⟨⟨Z909,(R (R Z4821 u76 76) u93 93),Z909,Z909⟩,⟨Z1835,Z5287,Z1835,Z1835⟩,⟨Z2681,Z6472,Z2681,Z2681⟩,Z3752⟩⟩,⟨⟨⟨Z247,(R (R Z4068 u14 14) u93 93),Z247,Z247⟩,⟨Z1182,(R (R Z4966 u14 14) u93 93),Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R Z5547 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7175,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z473,(R Z4391 u93 93),Z473,Z473⟩,⟨Z1464,(R Z5089 u84 84),Z1464,Z1464⟩,⟨(R Z2292 u76 76),Z5693,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3386,(R (R Z7739 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4739 u14 14) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1738,Z5211,Z1738,Z1738⟩,⟨(R u121 Z2542 121),Z6104,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3611⟩,⟨⟨(R Z969 u67 67),(R Z4844 u76 76),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1903,(R Z5429 u93 93),Z1903,Z1903⟩,⟨Z2757,Z6632,Z2757,Z2757⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1075 u93 93),(R Z4877 u76 76),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1943,Z5464,Z1943,Z1943⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6896 u104 104),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4116 u14 14),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4992 u14 14),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2198,Z5594,Z2198,Z2198⟩,⟨Z3071,(R Z7491 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4472,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5117 u84 84),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2346,Z5743,Z2346,Z2346⟩,Z3469⟩,⟨⟨(R u112 Z799 112),(R (R Z4770 u76 76) u93 93),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1762,Z5239,Z1762,Z1762⟩,⟨Z2613,(R Z6256 u28 28),Z2613,Z2613⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3881,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1118,(R (R Z4912 u14 14) u84 84),Z1118,Z1118⟩,⟨(R u7 Z1993 7),Z5499,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2863,Z6967,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z338 7),Z4196,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1369,(R Z5015 u14 14),Z1369,Z1369⟩,⟨Z2236,Z5619,Z2236,Z2236⟩,⟨(R u62 Z3193 62),(R Z7590 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z632,Z4568,Z632,Z632⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5140 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2394 126),Z5784,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3519⟩,⟨⟨(R u65 Z853 65),(R Z4804 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1813 u67 67),Z5264,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R Z2661 u116 116),(R Z6344 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3716⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R Z4031 u76 76),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z4933 u14 14),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z5527 u93 93),Z2083,Z2083⟩,⟨(R u57 Z2946 57),(R (R Z7029 u104 104) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4328,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R Z5049 u14 14),Z1392,Z1392⟩,⟨Z2262,Z5657,Z2262,Z2262⟩,⟨Z3333,(R (R Z7647 u28 28) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z705,Z4688,Z705,Z705⟩,⟨Z1706,(R Z5167 u84 84),Z1706,Z1706⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),Z5864,(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,Z3575⟩,⟨⟨Z919,(R Z4827 u76 76),Z919,Z919⟩,⟨(R u68 Z1859 68),Z5299,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2689 u56 56),Z6500,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3757⟩⟩,⟨⟨⟨(R Z271 u14 14),(R Z4077 u14 14),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1203,(R (R Z4970 u14 14) u93 93),Z1203,Z1203⟩,⟨Z2147,(R Z5555 u93 93),Z2147,Z2147⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7232,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4400 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1473 u61 61),(R Z5094 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2302,Z5703,Z2302,Z2302⟩,⟨Z3415,(R (R Z7754 u28 28) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4743 u14 14) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1743,Z5218,Z1743,Z1743⟩,⟨(R u121 Z2550 121),Z6136,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3616⟩,⟨⟨Z983,(R Z4850 u76 76),Z983,Z983⟩,⟨Z1919,Z5434,Z1919,Z1919⟩,⟨Z2766,Z6660,Z2766,Z2766⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1032,(R Z4859 u76 76),Z1032,Z1032⟩,⟨Z1924,Z5443,Z1924,Z1924⟩,⟨Z2772,Z6885,Z2772,Z2772⟩⟩,⟨⟨Z291,(R Z4087 u14 14),Z291,Z291⟩,⟨(R u120 Z1217 120),(R (R Z4977 u14 14) u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2161,(R Z5572 u93 93),Z2161,Z2161⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7294,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z497,(R Z4416 u93 93),Z497,Z497⟩,⟨Z1554,(R (R Z5102 u84 84) u93 93),Z1554,Z1554⟩,⟨(R Z2318 u61 61),Z5715,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3427,(R (R Z7844 u104 104) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z758,(R (R Z4753 u76 76) u84 84),Z758,Z758⟩,⟨Z1751,(R Z5225 u93 93),Z1751,Z1751⟩,⟨Z2581,Z6200,Z2581,Z2581⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R Z4890 u76 76),Z1088,Z1088⟩,⟨(R Z1973 u104 104),Z5471,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2818 126),Z6901,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4157 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z4998 u14 14),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2216,Z5602,Z2216,Z2216⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7520 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z550,Z4489,Z550,Z550⟩,⟨Z1620,(R Z5123 u84 84),Z1620,Z1620⟩,⟨(R u62 Z2365 62),Z5756,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3498⟩,⟨⟨(R u1 Z814 1),(R Z4775 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,Z5247,Z1787,Z1787⟩,⟨Z2634,Z6280,Z2634,Z2634⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),(R (R Z4919 u14 14) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2018 71),(R Z5512 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6980 u116 116),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4215,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1376,(R Z5023 u14 14),Z1376,Z1376⟩,⟨Z2241,Z5628,Z2241,Z2241⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R Z7595 u28 28) u116 116),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨(R Z651 u93 93),Z4603,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1666 1),(R Z5148 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2423 u48 48),Z5805,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3527⟩,⟨⟨Z877,(R (R Z4813 u76 76) u93 93),Z877,Z877⟩,⟨Z1818,Z5273,Z1818,Z1818⟩,⟨Z2668,(R Z6412 u28 28),Z2668,Z2668⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4051 u14 14) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R Z4955 u14 14),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),(R Z5536 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2957 121),(R Z7097 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4351,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1433 90),(R Z5062 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u112 Z2273 112),Z5668,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3373,(R Z7676 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),Z4715,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1724,(R Z5181 u84 84),Z1724,Z1724⟩,⟨Z2507,Z6032,Z2507,Z2507⟩,Z3591⟩,⟨⟨Z943,(R Z4834 u76 76),Z943,Z943⟩,⟨Z1894,(R Z5419 u93 93),Z1894,Z1894⟩,⟨Z2738,Z6576,Z2738,Z2738⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1049,(R Z4864 u76 76),Z1049,Z1049⟩,⟨Z1930,Z5448,Z1930,Z1930⟩,⟨(R u62 Z2789 62),Z6889,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z295,(R Z4099 u14 14),Z295,Z295⟩,⟨(R u120 Z1228 120),(R Z4982 u14 14),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2185 u122 122),(R Z5582 u93 93),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3034 57),Z7311,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z514,Z4447,Z514,Z514⟩,⟨(R u63 Z1566 63),(R (R Z5107 u84 84) u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2325,Z5726,Z2325,Z2325⟩,Z3439⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z4758 u76 76) u84 84),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1755,(R Z5230 u93 93),Z1755,Z1755⟩,⟨Z2586,Z6224,Z2586,Z2586⟩,Z3645⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3874,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1100,(R (R Z4904 u14 14) u84 84),Z1100,Z1100⟩,⟨Z1977,Z5479,Z1977,Z1977⟩,⟨(R u63 Z2840 63),Z6919,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4171 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5004 u14 14),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2223,Z5608,Z2223,Z2223⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7562 u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z4516,(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5129 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2382 126),Z5763,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3505⟩,⟨⟨(R u1 Z827 1),(R Z4780 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1793,Z5254,Z1793,Z1793⟩,⟨Z2652,Z6296,Z2652,Z2652⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3991 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R Z4925 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R Z5517 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2935 57),(R Z6995 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4232,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1385,(R Z5031 u14 14),Z1385,Z1385⟩,⟨Z2246,Z5641,Z2246,Z2246⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7628 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z689,Z4631,Z689,Z689⟩,⟨(R u65 Z1694 65),(R Z5153 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2434 112),Z5824,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3545⟩,⟨⟨(R u90 Z899 90),(R (R Z4817 u76 76) u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1826,Z5281,Z1826,Z1826⟩,⟨Z2675,(R Z6456 u28 28),Z2675,Z2675⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4063 u14 14),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R Z4960 u14 14),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),(R Z5543 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),(R Z7158 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4380 u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1455,(R Z5069 u84 84),Z1455,Z1455⟩,⟨(R u112 Z2280 112),Z5676,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3382,(R Z7728 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4736 u14 14) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1732,(R Z5208 u93 93),Z1732,Z1732⟩,⟨(R u121 Z2535 121),Z6068,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3596⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z4840 u76 76),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1899,(R Z5423 u93 93),Z1899,Z1899⟩,⟨(R Z2744 u61 61),Z6592,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3841,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1072,(R Z4871 u76 76),Z1072,Z1072⟩,⟨Z1937,Z5458,Z1937,Z1937⟩,⟨(R u126 Z2803 126),Z6893,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4108 u14 14),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1254 57),(R Z4987 u14 14),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,Z5590,Z2189,Z2189⟩,⟨(R u121 Z3058 121),(R Z7356 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z535,Z4456,Z535,Z535⟩,⟨(R Z1600 u93 93),(R (R Z5113 u84 84) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2342,Z5738,Z2342,Z2342⟩,Z3446⟩,⟨⟨(R u112 Z788 112),(R (R Z4764 u76 76) u84 84),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1759,Z5236,Z1759,Z1759⟩,⟨(R (R Z2610 u116 116) u122 122),Z6244,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,(R (R Z4909 u14 14) u84 84),Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z5486,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2855 120),(R Z6957 u116 116),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z334,(R Z4176 u84 84),Z334,Z334⟩,⟨(R Z1363 u28 28),(R Z5010 u14 14),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2233,Z5613,Z2233,Z2233⟩,⟨(R u62 Z3190 62),(R Z7578 u28 28),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R Z621 u14 14),Z4547,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1649,(R Z5134 u84 84),Z1649,Z1649⟩,⟨(R u126 (R u112 Z2390 112) 126),Z5775,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3510⟩,⟨⟨(R u65 Z847 65),(R Z4801 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1799,Z5260,Z1799,Z1799⟩,⟨Z2658,Z6324,Z2658,Z2658⟩,Z3712⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R Z4004 u76 76),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z4929 u14 14),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z5523 u93 93),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z2940 57),Z7018,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4315 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R Z5043 u14 14),Z1389,Z1389⟩,⟨Z2256,Z5653,Z2256,Z2256⟩,⟨Z3321,(R Z7643 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z702 u94 94),Z4675,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1701 65),(R Z5161 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u112 Z2484 112),Z5853,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3551⟩,⟨⟨(R u90 Z910 90),(R (R Z4822 u76 76) u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1846,Z5288,Z1846,Z1846⟩,⟨Z2682,(R Z6476 u104 104),Z2682,Z2682⟩,Z3753⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4071 u14 14),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1184,(R (R Z4967 u14 14) u93 93),Z1184,Z1184⟩,⟨Z2136,(R Z5549 u93 93),Z2136,Z2136⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7189,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4392 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1469 u61 61),(R Z5090 u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2295,Z5694,Z2295,Z2295⟩,⟨Z3388,(R Z7742 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4740 u14 14) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1739,Z5212,Z1739,Z1739⟩,⟨(R u121 Z2544 121),Z6108,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3613⟩,⟨⟨Z971,(R Z4845 u76 76),Z971,Z971⟩,⟨Z1905,Z5431,Z1905,Z1905⟩,⟨Z2758,(R Z6636 u104 104),Z2758,Z2758⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R Z4878 u76 76),Z1076,Z1076⟩,⟨Z1949,Z5465,Z1949,Z1949⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6897,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4132 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R Z4993 u14 14),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2200,Z5596,Z2200,Z2200⟩,⟨Z3079,Z7503,Z3079,Z3079⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4473,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1604 u127 127),(R Z5118 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2347,Z5745,Z2347,Z2347⟩,Z3471⟩,⟨⟨(R u112 Z800 112),(R Z4771 u76 76),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1763,Z5241,Z1763,Z1763⟩,⟨Z2619,Z6260,Z2619,Z2619⟩,Z3672⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3882,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1121,(R (R Z4913 u14 14) u84 84),Z1121,Z1121⟩,⟨(R u7 Z1995 7),Z5504,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2877 u127 127),(R Z6972 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4197 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1370,(R Z5016 u14 14),Z1370,Z1370⟩,⟨Z2237,Z5621,Z2237,Z2237⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7591 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),Z4571,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5142 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2401,Z5790,Z2401,Z2401⟩,Z3521⟩,⟨⟨(R u65 Z854 65),(R Z4805 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1814 u67 67),Z5266,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2662 u116 116),Z6368,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3718⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R Z4033 u76 76),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z4935 u14 14),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R Z5528 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7032 u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4331,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R Z5052 u14 14),Z1393,Z1393⟩,⟨(R Z2268 u48 48),Z5659,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3337,(R (R Z7650 u28 28) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z707 7),Z4695,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z5168 u84 84),Z1712,Z1712⟩,⟨(R (R u112 Z2503 112) u128 128),Z5886,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,Z3577⟩,⟨⟨Z926,(R Z4828 u76 76),Z926,Z926⟩,⟨(R (R Z1865 u104 104) u116 116),Z5301,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2719,(R Z6536 u28 28),Z2719,Z2719⟩,Z3763⟩⟩,⟨⟨⟨Z285,(R Z4079 u14 14),Z285,Z285⟩,⟨(R Z1205 u56 56),(R (R Z4971 u14 14) u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2151,(R Z5557 u93 93),Z2151,Z2151⟩,⟨(R u57 Z3020 57),(R Z7248 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4403 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1504 62),(R Z5096 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2306,Z5708,Z2306,Z2306⟩,⟨Z3420,(R (R Z7764 u28 28) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4745 u14 14) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1744,Z5220,Z1744,Z1744⟩,⟨(R u121 Z2551 121),Z6156,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3619⟩,⟨⟨(R Z992 u28 28),(R Z4851 u76 76),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1920,Z5435,Z1920,Z1920⟩,⟨Z2767,Z6664,Z2767,Z2767⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1044,(R Z4860 u76 76),Z1044,Z1044⟩,⟨Z1925,Z5444,Z1925,Z1925⟩,⟨(R u62 Z2777 62),Z6886,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z292,(R Z4088 u14 14),Z292,Z292⟩,⟨Z1222,(R Z4979 u14 14),Z1222,Z1222⟩,⟨Z2162,(R Z5573 u93 93),Z2162,Z2162⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7307,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z499,Z4423,Z499,Z499⟩,⟨(R u63 Z1557 63),(R (R Z5103 u84 84) u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2320 u61 61),Z5719,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3428,(R Z7851 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z764,(R (R (R Z4754 u76 76) u84 84) u93 93),Z764,Z764⟩,⟨Z1752,(R Z5226 u93 93),Z1752,Z1752⟩,⟨Z2582,Z6208,Z2582,Z2582⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1097,(R Z4892 u76 76),Z1097,Z1097⟩,⟨(R Z1974 u104 104),Z5473,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2825,Z6909,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),(R Z4160 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5000 u14 14),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2217,Z5603,Z2217,Z2217⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7522 u28 28),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z553,Z4491,Z553,Z553⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5125 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2370 u14 14) u48 48),Z5757,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3500⟩,⟨⟨(R u1 Z817 1),(R Z4776 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z5248,Z1788,Z1788⟩,⟨Z2635,Z6284,Z2635,Z2635⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3918 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u94 94),(R Z4922 u14 14),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2019 71),(R Z5513 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z6983,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4221,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1379,(R Z5025 u14 14),Z1379,Z1379⟩,⟨Z2242,Z5630,Z2242,Z2242⟩,⟨(R u63 Z3230 63),(R Z7596 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z679,Z4608,Z679,Z679⟩,⟨(R u1 Z1672 1),(R Z5149 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u112 Z2428 112),Z5809,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3528⟩,⟨⟨Z887,(R (R Z4814 u76 76) u93 93),Z887,Z887⟩,⟨Z1819,Z5275,Z1819,Z1819⟩,⟨Z2669,Z6416,Z2669,Z2669⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4052 u14 14) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R Z4956 u14 14),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z5538 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2958 121),Z7107,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4356,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5065 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u112 Z2274 112),Z5670,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3375,(R Z7683 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),Z4716,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,(R Z5183 u84 84),Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6040,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3593⟩,⟨⟨Z958,(R Z4836 u76 76),Z958,Z958⟩,⟨Z1895,(R Z5420 u93 93),Z1895,Z1895⟩,⟨(R Z2740 u61 61),Z6580,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1050,(R Z4866 u76 76),Z1050,Z1050⟩,⟨Z1931,Z5450,Z1931,Z1931⟩,⟨(R u62 Z2790 62),Z6890,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z296,(R Z4100 u14 14),Z296,Z296⟩,⟨(R Z1229 u84 84),(R Z4983 u14 14),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2186 u122 122),Z5587,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3046 121),(R Z7318 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z515,Z4451,Z515,Z515⟩,⟨Z1574,(R (R Z5109 u84 84) u93 93),Z1574,Z1574⟩,⟨Z2332,Z5727,Z2332,Z2332⟩,Z3441⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z4759 u76 76) u84 84),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1756,(R Z5231 u93 93),Z1756,Z1756⟩,⟨Z2605,(R Z6228 u116 116),Z2605,Z2605⟩,Z3647⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨Z1101,(R (R Z4906 u14 14) u84 84),Z1101,Z1101⟩,⟨(R u7 Z1981 7),Z5482,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2848 u56 56),Z6921,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4172 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,(R Z5006 u14 14),Z1341,Z1341⟩,⟨Z2224,Z5609,Z2224,Z2224⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z599,Z4524,Z599,Z599⟩,⟨Z1637,(R Z5130 u84 84),Z1637,Z1637⟩,⟨(R u126 Z2384 126),Z5764,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3506⟩,⟨⟨(R u65 Z840 65),(R Z4782 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,Z5256,Z1794,Z1794⟩,⟨Z2655,Z6300,Z2655,Z2655⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3996 u76 76) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R Z4926 u14 14),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z5519 u93 93),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u57 Z2936 57),(R (R Z6996 u28 28) u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z387,Z4235,Z387,Z387⟩,⟨Z1386,(R Z5032 u14 14),Z1386,Z1386⟩,⟨Z2250,Z5643,Z2250,Z2250⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7630 u116 116),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z691,Z4632,Z691,Z691⟩,⟨(R u65 Z1695 65),(R Z5155 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2438,Z5826,Z2438,Z2438⟩,Z3547⟩,⟨⟨(R u90 Z907 90),(R (R Z4818 u76 76) u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1829,Z5283,Z1829,Z1829⟩,⟨Z2676,Z6460,Z2676,Z2676⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4064 u14 14),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R Z4962 u14 14),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),(R Z5545 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),(R Z7168 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R Z4383 u93 93),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨Z1458,(R Z5071 u84 84),Z1458,Z1458⟩,⟨Z2282,Z5678,Z2282,Z2282⟩,⟨Z3384,(R Z7733 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4737 u14 14) u76 76) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1734,Z5209,Z1734,Z1734⟩,⟨(R u121 Z2538 121),Z6080,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3609⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z4841 u76 76),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1900,(R Z5425 u93 93),Z1900,Z1900⟩,⟨(R Z2745 u61 61),(R Z6596 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1073 u93 93),(R Z4872 u76 76),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1939,Z5460,Z1939,Z1939⟩,⟨(R u126 Z2806 126),Z6894,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4113 u14 14),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4989 u14 14),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2194,Z5592,Z2194,Z2194⟩,⟨(R u121 Z3059 121),(R Z7393 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z538,Z4463,Z538,Z538⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5115 u84 84),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2344,Z5739,Z2344,Z2344⟩,Z3447⟩,⟨⟨(R u112 Z794 112),(R (R Z4766 u76 76) u84 84),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1760,Z5237,Z1760,Z1760⟩,⟨(R Z2611 u122 122),Z6248,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R (R Z4910 u14 14) u84 84),Z1114,Z1114⟩,⟨(R u7 Z1990 7),Z5495,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2857 120),(R Z6961 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4183 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),(R Z5012 u14 14),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2234,Z5615,Z2234,Z2234⟩,⟨(R u62 Z3191 62),(R Z7588 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z625,Z4560,Z625,Z625⟩,⟨(R Z1653 u94 94),(R Z5136 u84 84),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2391 126),Z5777,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3512⟩,⟨⟨(R u65 Z849 65),(R Z4802 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,Z5262,Z1805,Z1805⟩,⟨Z2659,Z6328,Z2659,Z2659⟩,Z3713⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R Z4027 u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u7 Z1145 7),(R Z4931 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5524 u93 93),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z2941 57),(R Z7022 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4316 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R Z5045 u14 14),Z1390,Z1390⟩,⟨Z2257,Z5654,Z2257,Z2257⟩,⟨Z3326,(R Z7644 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z703 u94 94),Z4676,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1703 65),(R Z5163 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 Z2487 112),Z5855,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3572⟩,⟨⟨(R Z913 u84 84),(R (R Z4824 u76 76) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u68 Z1848 68),Z5290,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2686,Z6484,Z2686,Z2686⟩,Z3754⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4075 u14 14),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1193,(R (R Z4968 u14 14) u93 93),Z1193,Z1193⟩,⟨Z2138,(R Z5551 u93 93),Z2138,Z2138⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4397 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1470 u61 61),(R Z5091 u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2297,Z5696,Z2297,Z2297⟩,⟨Z3390,(R (R Z7743 u28 28) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4741 u14 14) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1740,Z5214,Z1740,Z1740⟩,⟨(R u121 Z2547 121),Z6120,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3614⟩,⟨⟨Z974,(R Z4847 u76 76),Z974,Z974⟩,⟨Z1911,Z5432,Z1911,Z1911⟩,⟨Z2761,Z6644,Z2761,Z2761⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R Z4879 u76 76),Z1077,Z1077⟩,⟨Z1956,Z5467,Z1956,Z1956⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6898,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4133 u84 84) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R Z4994 u14 14),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,Z5598,Z2207,Z2207⟩,⟨(R Z3092 u64 64),(R Z7510 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4475,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5119 u84 84),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2348,Z5748,Z2348,Z2348⟩,Z3472⟩,⟨⟨(R u112 Z804 112),(R Z4772 u76 76),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1764,Z5242,Z1764,Z1764⟩,⟨Z2620,Z6268,Z2620,Z2620⟩,Z3674⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3883,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1123 u94 94),(R (R Z4915 u14 14) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1996 7),(R Z5509 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2908 120),Z6973,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4199 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1372,(R Z5017 u14 14),Z1372,Z1372⟩,⟨Z2238,Z5623,Z2238,Z2238⟩,⟨(R u126 Z3197 126),(R (R Z7592 u28 28) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z647,Z4575,Z647,Z647⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5143 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u63 Z2413 63),Z5791,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3522⟩,⟨⟨(R u65 Z856 65),(R Z4807 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1815 u67 67),Z5268,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R Z2663 u116 116),Z6376,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3719⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R Z4035 u76 76),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R u71 Z1158 71),(R (R Z4952 u14 14) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R Z5530 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2954 121),Z7033,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4340,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1421 90),(R Z5058 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u112 Z2269 112),Z5661,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3339,Z7654,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z710 7),Z4703,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1718,(R Z5170 u84 84),Z1718,Z1718⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),Z5890,(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,Z3578⟩,⟨⟨Z938,(R Z4829 u76 76),Z938,Z938⟩,⟨Z1871,Z5305,Z1871,Z1871⟩,⟨Z2723,(R Z6548 u28 28),Z2723,Z2723⟩,Z3775⟩⟩,⟨⟨⟨Z287,(R Z4080 u14 14),Z287,Z287⟩,⟨(R Z1206 u56 56),(R (R Z4973 u14 14) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2157,(R Z5560 u93 93),Z2157,Z2157⟩,⟨(R u57 Z3021 57),(R Z7249 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4407 u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1509 62),(R Z5097 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2308,Z5711,Z2308,Z2308⟩,⟨Z3422,Z7772,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4747 u14 14) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,(R Z5222 u93 93),Z1746,Z1746⟩,⟨Z2556,Z6172,Z2556,Z2556⟩,Z3620⟩,⟨⟨(R (R Z994 u4 4) u28 28),(R Z4853 u76 76),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1921,Z5437,Z1921,Z1921⟩,⟨Z2769,(R Z6668 u116 116),Z2769,Z2769⟩,Z3808⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33667 ok33667)
