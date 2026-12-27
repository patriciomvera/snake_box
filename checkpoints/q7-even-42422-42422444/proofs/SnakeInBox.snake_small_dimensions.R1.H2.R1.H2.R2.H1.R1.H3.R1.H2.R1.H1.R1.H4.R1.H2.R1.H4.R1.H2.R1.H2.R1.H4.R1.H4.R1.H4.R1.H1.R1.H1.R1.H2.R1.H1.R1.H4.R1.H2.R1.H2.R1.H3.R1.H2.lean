import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s16480 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080987063388209236) (lf 57349) (lf 57349)) (lf 12819243169) (lf 8781695141208057757862) (lf 123154362793995)) (node (node (lf 3288473609) (lf 1044943974328483848) (lf 3288473609) (lf 3288473609)) (lf 129207314768067) (lf 202317723467824) (lf 1035945571099918422)) (node (node (lf 1318945) (lf 118758396592166) (lf 1318945) (lf 1318945)) (lf 122609976533143) (lf 17248952545) (lf 128649974677532)) (node (lf 15906250925) (lf 8265145767599913156766) (lf 3342673) (lf 8855256905078282829868))) (node (node (node (lf 319495) (lf 9150593984532266614870) (lf 319495) (lf 319495)) (lf 15235326147) (lf 1630363545429098570) (lf 117656804573224)) (node (node (lf 1812127763) (lf 15570403340) (lf 1812127763) (lf 1812127763)) (lf 6376005711) (lf 974931) (lf 1117015860944044043)) (node (node (lf 1400995) (lf 7969885249331675054128) (lf 1400995) (lf 1400995)) (lf 16711885015) (lf 3244303) (lf 1080987063388209180)) (node (lf 11745452199) (lf 123710025113761) (lf 3490145) (lf 9150548925446248644652))) (node (node (node (lf 1155211) (lf 9150639022727563657306) (lf 1155211) (lf 1155211)) (lf 14430036163) (lf 15906726061) (lf 1008900880973791243)) (node (node (lf 118757994446984) (lf 8191246163922941165590) (lf 118757994446984) (lf 118757994446984)) (lf 8781650092566125297862) (lf 974951) (lf 1117021359509012586)) (node (node (lf 1035923583015338118) (lf 8781541999571487998020) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 122610245066907) (lf 3162407) (lf 1080958476085461032)) (node (lf 16174686383) (lf 15772475619) (lf 3506539) (lf 9150620983040286703660))) (node (node (node (lf 1433745) (lf 9150666050922397696102) (lf 1433745) (lf 1433745)) (lf 14027366537) (lf 132507192090799) (lf 123154362794068)) (node (node (lf 6375612447) (lf 7674593220167616217120) (lf 6375612447) (lf 6375612447)) (lf 14430134467) (lf 140754200477928) (lf 981879282806915100)) (node (lf 15771984035) (lf 761885) (lf 3277119) (lf 1117012562409111592)) (node (lf 1556650) (lf 13208400242012121219110) (lf 3506553) (lf 9150593966940080570422)))) (node (node (node (node (lf 155659) (lf 1080989262411497556) (lf 155659) (lf 155659)) (lf 12752126112) (lf 132506789404901) (lf 9328459804)) (node (node (lf 5436219409) (lf 7674539165976971395084) (lf 5436219409) (lf 5436219409)) (lf 8634058124478159274122) (lf 132507057856721) (lf 1008926172358901850)) (node (node (lf 10625756950164884652048) (lf 1071984265803972646) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 9076770979996205891734) (lf 3318163) (lf 1026938369496236060)) (node (lf 3288719403) (lf 1843297) (lf 3490133) (lf 1008900880974118956))) (node (node (node (lf 1368199) (lf 9150611998930776129622) (lf 1368199) (lf 1368199)) (lf 14161633475) (lf 131407546245291) (lf 125353654517800)) (node (node (lf 10256777044239291965446) (lf 8191291194421656813580) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 6375989319) (lf 2023651) (lf 1053967666459263076)) (node (node (lf 15235113123) (lf 122058944790596) (lf 15235113123) (lf 15235113123)) (lf 2040025) (lf 3162391) (lf 1080989262411497500)) (node (lf 16040452263) (lf 9445746397716005126304) (lf 3424613) (lf 9150566939844758159404))) (node (node (node (lf 3020136461) (lf 8855464099248444571744) (lf 3020136461) (lf 3020136461)) (lf 8486466157489704943750) (lf 1957999) (lf 1053936880133685292)) (node (node (lf 14698143899) (lf 7305676349792728727578) (lf 14698143899) (lf 14698143899)) (lf 15101206735) (lf 16712130791) (lf 1117024657037197323)) (node (node (lf 162730942472230) (lf 8781623064364780814404) (lf 162730942472230) (lf 162730942472230)) (lf 999920078253801626) (lf 3244331) (lf 117653516222504)) (node (lf 1080961229026328720) (lf 15772442787) (lf 3375473) (lf 1008906378532257846))) (node (node (node (lf 1302663) (lf 11141029926) (lf 1302663) (lf 1302663)) (lf 15638143185) (lf 131407411994799) (lf 126452897726548)) (node (node (lf 4228112407) (lf 7674728328156437577760) (lf 4228112407) (lf 4228112407)) (lf 12544308438262711230546) (lf 761917) (lf 100061195714588)) (node (lf 26941055131661) (lf 53332690034775) (lf 3162439) (lf 1035953265466703912)) (node (lf 4094009373) (lf 128108608643239) (lf 3391869) (lf 9150639002936354357302)))) (node (node (node (node (lf 1597575) (lf 1117019159478976596) (lf 1597575) (lf 1597575)) (lf 17181311136) (lf 16712016103) (lf 126450682527755)) (node (node (lf 14026940557) (lf 7674566187574735667212) (lf 14026940557) (lf 14026940557)) (lf 5436383245) (lf 9445818464107210014928) (lf 1026943867054456839)) (node (node (lf 15100813471) (lf 7969885246033140170794) (lf 15100813471) (lf 15100813471)) (lf 53332287348821) (lf 3178761) (lf 1026940568519524380)) (node (lf 4228243499) (lf 53332287299617) (lf 3473755) (lf 1080958476085788716))) (node (node (node (lf 1188959098322862084) (lf 9150639020528540401750) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 6778691653) (lf 129207851638955) (lf 136347495235591)) (node (node (lf 963870386419851398) (lf 91269531746326) (lf 963870386419851398) (lf 963870386419851398)) (lf 14966989007) (lf 991349) (lf 1117018059967332363)) (node (node (lf 1876141) (lf 15570878534) (lf 1876141) (lf 1876141)) (lf 12765570287955625000986) (lf 3162395) (lf 1117019159478976540)) (node (lf 62125695672361) (lf 6913040483) (lf 3359079) (lf 8855446056262632734764))) (node (node (node (lf 11543879818) (lf 9150639026026098540640) (lf 11543879818) (lf 11543879818)) (lf 13356277897) (lf 62129856897071) (lf 100064618512438)) (node (node (lf 33537319477261) (lf 7674638252865355120666) (lf 33537319477261) (lf 33537319477261)) (lf 16174948497) (lf 16577781943) (lf 119852807553052)) (node (node (lf 10994466657705893576714) (lf 1071984267951456326) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 6241869909) (lf 3457325) (lf 131948912214056)) (node (lf 135802505322663) (lf 195720855199812) (lf 3482023) (lf 8412679167994082541622))) (node (node (node (lf 1695919) (lf 1044917586049024008) (lf 1695919) (lf 1695919)) (lf 1044949476048404616) (lf 1080995317913600174) (lf 136348502523988)) (node (node (lf 12819112095) (lf 8781587015776552484896) (lf 12819112095) (lf 12819112095)) (lf 52232775721031) (lf 1941725) (lf 1035927976698888220)) (node (lf 1351106279510458380) (lf 6510338079) (lf 3342663) (lf 1080990361923141672)) (node (lf 1432179319744348190) (lf 135805324288199) (lf 3506557) (lf 1053959967663112276)))) (node (node (node (node (lf 4630585349) (lf 9150566962934502342742) (lf 4630585349) (lf 4630585349)) (lf 5033746499) (lf 16712081641) (lf 94560953106439)) (node (node (lf 11879587985) (lf 7305703363693911605260) (lf 11879587985) (lf 11879587985)) (lf 1495245658788495372) (lf 9445818464106941382832) (lf 1035951066443415563)) (node (node (lf 15100813457) (lf 118759067680816) (lf 15100813457) (lf 15100813457)) (lf 15101272279) (lf 3326217) (lf 1117012562409111580)) (node (lf 11879702699) (lf 123710025212113) (lf 3277151) (lf 8412679162496524402732))) (node (node (node (lf 106507) (lf 8634103167064992415834) (lf 106507) (lf 106507)) (lf 12027664488512300269574) (lf 1062978719843958954) (lf 94563637493771)) (node (node (lf 10805764233) (lf 111060741341206) (lf 10805764233) (lf 10805764233)) (lf 16040714443) (lf 991351) (lf 1117019160485757030)) (node (node (lf 88859811120685952352403462) (lf 122060286967896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 122610379350219) (lf 3522845) (lf 94563637493800)) (node (lf 91882494582086001678942224) (lf 15504023779) (lf 3359083) (lf 8855464070661142249516))) (node (node (node (lf 81605370723245044590002182) (lf 8855491123045232099428) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 15638143175) (lf 7449960527) (lf 1035927976698888203)) (node (node (lf 1302559) (lf 8781532969282489057306) (lf 1302559) (lf 1302559)) (lf 5839167571) (lf 206716307161204) (lf 128649974317084)) (node (lf 129204361732267) (lf 794717) (lf 3244337) (lf 1035945568885194792)) (node (lf 135252682399894) (lf 1062977070778040516) (lf 3408249) (lf 9150566945342316298294))) (node (node (node (lf 2214731789) (lf 114358336749576) (lf 2214731789) (lf 2214731789)) (lf 1663051) (lf 62129856716849) (lf 1008923973604081750)) (node (node (lf 14966579355) (lf 107763280150566) (lf 14966579355) (lf 14966579355)) (lf 122610110881943) (lf 210014640521278) (lf 119852807913500)) (node (lf 11879686315) (lf 123710025195735) (lf 3440973) (lf 819749695819005996)) (node (lf 12819292335) (lf 135805726941351) (lf 3408255) (lf 1117012562409111636))))) (node (node (node (node (node (lf 90117) (lf 1117015860944044116) (lf 90117) (lf 90117)) (lf 17248542897) (lf 9076843046387410583718) (lf 126452897726475)) (node (node (lf 5435957257) (lf 8191029985643268849676) (lf 5435957257) (lf 5435957257)) (lf 981897982089117834) (lf 132507192074449) (lf 1080981567373705302)) (node (node (lf 53328528793629) (lf 122056931524646) (lf 53328528793629) (lf 53328528793629)) (lf 135804653068439) (lf 2105585) (lf 131948912214044)) (node (lf 15906218125) (lf 1008928926708908190) (lf 3375445) (lf 9150404810258172526636))) (node (node (node (lf 581639) (lf 8486529212276024311894) (lf 581639) (lf 581639)) (lf 13624729795) (lf 1630363545429098538) (lf 123154362794024)) (node (node (lf 1237015) (lf 7674737324360576057356) (lf 1237015) (lf 1237015)) (lf 7449747535) (lf 811091) (lf 1117015862219309152)) (node (node (lf 1859747) (lf 1044943977012838448) (lf 1859747) (lf 1859747)) (lf 16711950553) (lf 3260687) (lf 1117015860944044060)) (node (lf 12819226795) (lf 9445746397716005191888) (lf 3514795) (lf 8412697176895033917484))) (node (node (node (lf 1269899) (lf 9150666044325327929434) (lf 1269899) (lf 1269899)) (lf 15503777987) (lf 16175177957) (lf 1026915279751708683)) (node (node (lf 1269787) (lf 8191264178321450680342) (lf 1269787) (lf 1269787)) (lf 1712209) (lf 974935) (lf 1117021358502264843)) (node (node (lf 1035927981061849222) (lf 7969903274725300846660) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 122610245001371) (lf 3457321) (lf 1116987273641295912)) (node (lf 11879686289) (lf 15504007363) (lf 3539307) (lf 8855491092258906521644))) (node (node (node (lf 1695889) (lf 9150666053121420951658) (lf 1695889) (lf 1695889)) (lf 15638143173) (lf 132507192058063) (lf 123154631229524)) (node (node (lf 2080595991) (lf 96767761055776) (lf 2080595991) (lf 2080595991)) (lf 14698569923) (lf 140754200477912) (lf 1008900880973791260)) (node (lf 8633859947400709554314) (lf 15101305051) (lf 3309887) (lf 1026943867054456872)) (node (lf 1556634) (lf 13208400242012120989734) (lf 3187075) (lf 8855464076158700388406)))) (node (node (node (node (lf 548875) (lf 1117018059967332436) (lf 548875) (lf 548875)) (lf 17181425840) (lf 136904835916005) (lf 9060384796)) (node (node (lf 9731940489) (lf 8781343810401557757964) (lf 9731940489) (lf 9731940489)) (lf 5436432453) (lf 141303419314385) (lf 1026940568519524363)) (node (node (lf 10625756950164884652048) (lf 15570649130) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 9076798002144061472918) (lf 3350935) (lf 1053959967663112220)) (node (lf 4228259887) (lf 53332690018385) (lf 3359067) (lf 1026915279752036396))) (node (node (node (lf 1630343) (lf 8634112172065223917654) (lf 1630343) (lf 1630343)) (lf 15235375299) (lf 130307900137643) (lf 126452897726504)) (node (node (lf 12282224791) (lf 8781587004781436207116) (lf 12282224791) (lf 12282224791)) (lf 7449731143) (lf 2023635) (lf 1080989262411497479)) (node (node (lf 1417379) (lf 15570862148) (lf 1417379) (lf 1417379)) (lf 1794139) (lf 3227927) (lf 1117018059967332380)) (node (lf 16040583343) (lf 9445746397715736690848) (lf 3457381) (lf 8412724198492798189612))) (node (node (node (lf 80999653353768227677749252) (lf 9150612004428334268512) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 14027382981) (lf 62129856929895) (lf 1080958476085461003)) (node (node (lf 119857371897994) (lf 7674611231267590848538) (lf 119857371897994) (lf 119857371897994)) (lf 16174948559) (lf 16712130775) (lf 1117024658312331376)) (node (node (lf 162730472685576) (lf 7674755370644922777670) (lf 162730472685576) (lf 162730472685576)) (lf 999919527894007962) (lf 3309867) (lf 123151745450024)) (node (lf 1499191) (lf 1876069) (lf 3408241) (lf 1035927976699134006))) (node (node (node (lf 1433735) (lf 127554489851942) (lf 1433735) (lf 1433735)) (lf 15638077577) (lf 1080995317913796814) (lf 126450682986507)) (node (node (lf 6375596055) (lf 8781532972581023940640) (lf 6375596055) (lf 6375596055)) (lf 12544308438262509879364) (lf 208914994659388) (lf 981884780365135900)) (node (lf 33538124898317) (lf 6510338139) (lf 3211591) (lf 1053967664244621352)) (node (lf 1564735) (lf 135805726957799) (lf 3416479) (lf 9150666024534118629430)))) (node (node (node (node (lf 1597603) (lf 1080992560946430036) (lf 1597603) (lf 1597603)) (lf 1597507) (lf 136905372803301) (lf 131948911755275)) (node (node (lf 10805715081) (lf 8781370831999322030092) (lf 10805715081) (lf 10805715081)) (lf 6241787917) (lf 9445818464107210014896) (lf 1026943869403299936)) (node (node (lf 1319057) (lf 7969930282029413957674) (lf 1319057) (lf 1319057)) (lf 66526426882133) (lf 3211529) (lf 1035947767908483100)) (node (lf 7449468971) (lf 12986944728738600517712) (lf 3490139) (lf 1116987273641623596))) (node (node (node (lf 1188972292932182022) (lf 9150666042126304673878) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 15369543875) (lf 1071986469458690250) (lf 136348502523944)) (node (node (lf 1319063) (lf 1044931880639922198) (lf 1319063) (lf 1319063)) (lf 16040730831) (lf 958565) (lf 1117018061242564708)) (node (node (lf 15302230178) (lf 122059347443786) (lf 15302230178) (lf 15302230178)) (lf 12765570287955624935450) (lf 3244315) (lf 1080992560946429980)) (node (lf 62125695672337) (lf 7181475939) (lf 3408231) (lf 9150593961442522431532))) (node (node (node (lf 385055) (lf 8634112179761805312100) (lf 385055) (lf 385055)) (lf 14564335815) (lf 7584211023) (lf 963870384875814966)) (node (node (lf 10478164982626875817996) (lf 7969786158045244817434) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 132506252353681) (lf 16577650871) (lf 123151745089564)) (node (node (lf 90068884478223274941366282) (lf 8781587038866296668234) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 761947) (lf 3506477) (lf 136347495596072)) (node (lf 135802505322647) (lf 15906709733) (lf 3506545) (lf 8855401025763917086774))) (node (node (node (lf 7600842271574581133446) (lf 87970057289736) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1044953874094915720) (lf 1080995317645164718) (lf 136347495596043)) (node (node (lf 14966595743) (lf 93469628776486) (lf 14966595743) (lf 14966595743)) (lf 48934106488855) (lf 17181802716) (lf 1080963973643681820)) (node (lf 11068316686594672508940) (lf 6376087639) (lf 3195211) (lf 1117019159478976552)) (node (lf 1564855) (lf 135805324288167) (lf 3539325) (lf 1117010363385823316)))) (node (node (node (node (lf 1105927) (lf 8412724221582542372950) (lf 1105927) (lf 1105927)) (lf 13356277955) (lf 1117024664621465828) (lf 94567328481320)) (node (node (lf 14027071633) (lf 107761535320076) (lf 14027071633) (lf 14027071633)) (lf 1695823) (lf 9445818463007429755056) (lf 1053965467167572064)) (node (node (lf 1335331) (lf 122057602613296) (lf 1335331) (lf 1335331)) (lf 15101272279) (lf 3195149) (lf 1026943867054456860)) (node (lf 11879702695) (lf 123710025212065) (lf 3318163) (lf 8486466138791496826924))) (node (node (node (lf 221195) (lf 8855464095949909688410) (lf 221195) (lf 221195)) (lf 12027736546106338197510) (lf 1071985919098699946) (lf 963864884028997643)) (node (node (lf 1319049) (lf 118757322850326) (lf 1319049) (lf 1319049)) (lf 14966972615) (lf 8121147495) (lf 1117019159478976523)) (node (node (lf 127005875298467) (lf 15571026008) (lf 127005875298467) (lf 127005875298467)) (lf 122610379350171) (lf 3178785) (lf 981879282806915112)) (node (lf 11216124826914795126800) (lf 15772459235) (lf 3391851) (lf 9150611975841031946284))) (node (node (node (lf 1187979) (lf 9150639028225121796196) (lf 1187979) (lf 1187979)) (lf 15637995657) (lf 110620845065368920025317422) (lf 1116992772206690358)) (node (node (lf 2214846491) (lf 7453376403172240179226) (lf 2214846491) (lf 2214846491)) (lf 6107603027) (lf 1693419988264583256) (lf 131948911853596)) (node (lf 11611234467) (lf 6510321693) (lf 3309873) (lf 1080981565829988392)) (node (lf 135252212498582) (lf 1892455) (lf 3424633) (lf 8412724203990356328502))) (node (node (node (lf 3288473613) (lf 118756383326216) (lf 3288473613) (lf 3288473613)) (lf 7181393995) (lf 202317723713616) (lf 1026938371845161046)) (node (node (lf 12819095703) (lf 108862791794726) (lf 12819095703) (lf 12819095703)) (lf 122609976631495) (lf 17249018097) (lf 123151745450012)) (node (lf 11611234445) (lf 123710025195679) (lf 3490125) (lf 8043600165833586163756)) (node (lf 12819292319) (lf 131407143297191) (lf 3441023) (lf 1026943867054456916))))) (node (node (node (node (node (lf 155653) (lf 1035953265466703956) (lf 155653) (lf 155653)) (lf 17248542881) (lf 9076870068535266164902) (lf 9060024348)) (node (node (lf 3288604689) (lf 7305604284502109274124) (lf 3288604689) (lf 3288604689)) (lf 1053955576127045770) (lf 141303419363537) (lf 1117010364392734806)) (node (node (lf 53328528777233) (lf 15570616358) (lf 53328528777233) (lf 53328528777233)) (lf 9076798002144061571270) (lf 2105569) (lf 136347495596060)) (node (lf 1062946280693907596) (lf 1008928926440472734) (lf 3391829) (lf 963864884029325356))) (node (node (node (lf 1122439) (lf 8634103164865969160278) (lf 1122439) (lf 1122439)) (lf 14161600707) (lf 1630363545428901930) (lf 125351036780551)) (node (node (lf 10256632915856606773254) (lf 8781541968785162420236) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 5302214727) (lf 811059) (lf 1035953265466703883)) (node (node (lf 11476983971) (lf 7969930285327948841008) (lf 11476983971) (lf 11476983971)) (lf 1843417) (lf 3293455) (lf 1035953265466703900)) (node (lf 16040452267) (lf 8302034753247350751392) (lf 3375461) (lf 8486484153190006341676))) (node (node (node (lf 1400971) (lf 8486529217773582450784) (lf 1400971) (lf 1400971)) (lf 15503843527) (lf 16175177901) (lf 1035922479140667403)) (node (node (lf 85232590831888008332066826) (lf 1071984264730230806) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 7584096337) (lf 974903) (lf 1117021359777448042)) (node (node (lf 1035927981531652230) (lf 7969930296323065118788) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 120410684874907) (lf 3522857) (lf 1026920777309929512)) (node (lf 16174686381) (lf 15504007331) (lf 3162479) (lf 9150638997438796218412))) (node (node (node (lf 1433739) (lf 9396199436) (lf 1433739) (lf 1433739)) (lf 14564237449) (lf 132507192058031) (lf 125353386082388)) (node (node (lf 4228112411) (lf 7305703374689027883040) (lf 4228112411) (lf 4228112411)) (lf 119861130453186) (lf 136905708339416) (lf 1026915279751708700)) (node (lf 1417261) (lf 15034196186) (lf 3350935) (lf 1080987063388209192)) (node (lf 12752076954) (lf 131407277777123) (lf 3219847) (lf 9150611981338590085174)))) (node (node (node (node (lf 548883) (lf 1053968763756265556) (lf 548883) (lf 548883)) (lf 17181425824) (lf 15638257893) (lf 125351036682251)) (node (node (lf 10805715085) (lf 7231844329804901122060) (lf 10805715085) (lf 10805715085)) (lf 5436432397) (lf 132506789224625) (lf 1035947767908483083)) (node (node (lf 1297089471455674384) (lf 7305793452179133595690) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 9076798001593970114710) (lf 3482023) (lf 1080981565829988380)) (node (lf 7449485359) (lf 53332690018337) (lf 3391835) (lf 1035922479140995116))) (node (node (node (lf 1122313) (lf 8855473100950141190230) (lf 1122313) (lf 1122313)) (lf 8338874188302428700867) (lf 131407411962059) (lf 131950455947304)) (node (node (lf 14429708439) (lf 8781623033578455236620) (lf 14429708439) (lf 14429708439)) (lf 7449862223) (lf 1859795) (lf 1080989262411497483)) (node (node (lf 15369347235) (lf 118760544075846) (lf 15369347235) (lf 15369347235)) (lf 52232909840411) (lf 3277079) (lf 1053968763756265500)) (node (lf 1450033) (lf 9445746396616225063072) (lf 3506533) (lf 8486511174787770613804))) (node (node (node (lf 94567664820362) (lf 9150621011627589025888) (lf 94567664820362) (lf 94567664820362)) (lf 14564253893) (lf 7584211051) (lf 1116987274648551468)) (node (node (lf 18143888236557) (lf 7969759136447480545306) (lf 18143888236557) (lf 18143888236557)) (lf 16175079633) (lf 16712130743) (lf 5637472284)) (node (node (lf 162730942472200) (lf 8191291226307494019142) (lf 162730942472200) (lf 162730942472200)) (lf 1810525) (lf 3375405) (lf 125351037141032)) (node (lf 34638307581975) (lf 1603345245797105732) (lf 3441009) (lf 1053942375477051446))) (node (node (node (lf 1695879) (lf 1071947978631921702) (lf 1695879) (lf 1695879)) (lf 1044953874766020804) (lf 1080995317913796782) (lf 128649974677515)) (node (node (lf 6375858207) (lf 7674755349754201849888) (lf 6375858207) (lf 6375858207)) (lf 12544308438262711230532) (lf 2105581) (lf 1008906378532012060)) (node (lf 33538393350157) (lf 6510338135) (lf 3227975) (lf 1080989262411497512)) (node (lf 4228309039) (lf 131407277777095) (lf 3441021) (lf 1026938369496236116)))) (node (node (node (node (lf 106663500660870) (lf 1117021358502264916) (lf 106663500660870) (lf 106663500660870)) (lf 4765294659) (lf 16175145189) (lf 136348502523932)) (node (node (lf 11879456905) (lf 91268860657676) (lf 11879456905) (lf 11879456905)) (lf 1495245659191197764) (lf 8892402629997261095088) (lf 1026943867054456843)) (node (node (lf 15100813457) (lf 108863462883376) (lf 15100813457) (lf 15100813457)) (lf 66526963769431) (lf 3227913) (lf 1053962166686400540)) (node (lf 4228243495) (lf 12986944728738600517664) (lf 3162463) (lf 8043744281021662281772))) (node (node (node (lf 1187977) (lf 9150593986731289870426) (lf 1187977) (lf 1187977)) (lf 15302435010) (lf 1071986469458690218) (lf 136347495235595)) (node (node (lf 1237129) (lf 107762206408726) (lf 1237129) (lf 1237129)) (lf 13893198023) (lf 958549) (lf 1053968763756265483)) (node (node (lf 1368103) (lf 15570911306) (lf 1368103) (lf 1368103)) (lf 12765561280206010400794) (lf 3391773) (lf 1117021358502264860)) (node (lf 62125695639569) (lf 7181492323) (lf 3424615) (lf 8486529189186280128556))) (node (node (node (lf 647199) (lf 8855473108646722584676) (lf 647199) (lf 647199)) (lf 15638077639) (lf 7584210991) (lf 1008906381149601846)) (node (node (lf 10478164998020038606860) (lf 111061009776666) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1080987069898670224) (lf 2039929) (lf 125351036780572)) (node (node (lf 10994736874783114616842) (lf 8781623070961850581072) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 6241869853) (lf 3522861) (lf 1008923970718318632)) (node (lf 104465886920854) (lf 15638241477) (lf 3252619) (lf 9150548930943806783542))) (node (node (node (lf 1187857) (lf 91268592222216) (lf 1187857) (lf 1187857)) (lf 1044953874766020744) (lf 1076488969238724782) (lf 136348770959444)) (node (node (lf 10671579287) (lf 96768163708966) (lf 10671579287) (lf 10671579287)) (lf 52232641372183) (lf 210014640652382) (lf 1116992771199516700)) (node (lf 1351112876580225036) (lf 6376054863) (lf 3375437) (lf 1117021358502264872)) (node (lf 1564847) (lf 131407143526599) (lf 3359103) (lf 1026940568519524436)))) (node (node (node (node (lf 73735) (lf 8486511197877514797142) (lf 73735) (lf 73735)) (lf 13624713411) (lf 1925227) (lf 100064618266664)) (node (node (lf 14027202705) (lf 108861046964236) (lf 14027202705) (lf 14027202705)) (lf 5436465227) (lf 958563) (lf 1080987064931844192)) (node (node (lf 2886000675) (lf 15570698288) (lf 2886000675) (lf 2886000675)) (lf 16711885015) (lf 3244301) (lf 1035951066443415580)) (node (lf 12819243183) (lf 123710025179345) (lf 3408225) (lf 8634040091381441675308))) (node (node (node (lf 352267) (lf 9150612001129799385178) (lf 352267) (lf 352267)) (lf 12027736550504854511622) (lf 16175177963) (lf 981879282806915083)) (node (node (lf 1777825) (lf 122055857782806) (lf 1777825) (lf 1777825)) (lf 16040714439) (lf 8121147479) (lf 1117019160754192486)) (node (node (lf 127005875364007) (lf 15973810286) (lf 127005875364007) (lf 127005875364007)) (lf 121510733373595) (lf 3244321) (lf 1008900880973791272)) (node (lf 11879702701) (lf 15369789635) (lf 3441003) (lf 8634112148975479734316))) (node (node (node (lf 1187975) (lf 9150666049822886068324) (lf 1187975) (lf 1187975)) (lf 14564335813) (lf 132507192090855) (lf 117656804573268)) (node (node (lf 2214846487) (lf 8781587012478017601562) (lf 2214846487) (lf 2214846487)) (lf 6107619411) (lf 206716307144792) (lf 136347495235612)) (node (lf 15772000427) (lf 761941) (lf 3359031) (lf 1117010363385823272)) (node (lf 1107989974220062870) (lf 61029808136231) (lf 3449251) (lf 8486511180285328752694))) (node (node (node (lf 5435957261) (lf 122054918258696) (lf 5435957261) (lf 5435957261)) (lf 99740291233317385788735498) (lf 202317723713584) (lf 1026938369496236043)) (node (node (lf 14966579351) (lf 111061815083046) (lf 14966579351) (lf 14966579351)) (lf 122609976631447) (lf 17249018081) (lf 125351037141020)) (node (lf 15906218155) (lf 123710025162959) (lf 3178833) (lf 8264961094718503436332)) (node (lf 12819292335) (lf 9076870068535266394310) (lf 3473791) (lf 1035951066443415636))))) (node (node (node (node (node (lf 548869) (lf 1053967664244621396) (lf 548869) (lf 548869)) (lf 17248428193) (lf 9076870067985174806694) (lf 2684583947)) (node (node (lf 5436088337) (lf 7453178237092054122508) (lf 5436088337) (lf 5436088337)) (lf 1053962173398212746) (lf 132507191877809) (lf 1117010364661170262)) (node (node (lf 1297054836638056464) (lf 130853024677926) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 8191327264458147414166) (lf 3285391) (lf 1008923970718318620)) (node (lf 1433647) (lf 1004422578034032798) (lf 3424597) (lf 981879282807242796))) (node (node (node (lf 1237127) (lf 8855464093750886432854) (lf 1237127) (lf 1237127)) (lf 15235342531) (lf 1630361895557480490) (lf 125351036780555)) (node (node (lf 10256777031044682629126) (lf 7969930265536739541004) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 6375989323) (lf 679987) (lf 1053967664244621323)) (node (node (lf 15235080355) (lf 118760007204926) (lf 15235080355) (lf 15235080355)) (lf 16711950553) (lf 3326223) (lf 1053967664244621340)) (node (lf 12819226791) (lf 9445746397716005191840) (lf 3391845) (lf 8634058105779951190060))) (node (node (node (lf 1663115) (lf 8634103170363527299168) (lf 1663115) (lf 1663115)) (lf 15503909063) (lf 15906676909) (lf 1053936877918584843)) (node (node (lf 10404368998033204142090) (lf 91269800181786) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 12396716473473078771728) (lf 7986798647) (lf 1117024658043895920)) (node (node (lf 26940786663433) (lf 8781587035567761784900) (lf 26940786663433) (lf 26940786663433)) (lf 999920078253867210) (lf 3162411) (lf 1116992771199516712)) (node (lf 16174686353) (lf 15772442819) (lf 3285391) (lf 9150666019036560490540))) (node (node (node (lf 1695883) (lf 792724801734443046) (lf 1695883) (lf 1695883)) (lf 15637979273) (lf 131407411994831) (lf 125351037141003)) (node (node (lf 6375596059) (lf 7453367399271520305184) (lf 6375596059) (lf 6375596059)) (lf 102762974726248130400632900) (lf 140754200363224) (lf 1035922479140667420)) (node (lf 33538393350187) (lf 1826911) (lf 3547567) (lf 1117015860944044072)) (node (lf 1392794) (lf 128108608643271) (lf 3375485) (lf 9150620988537844842550)))) (node (node (node (node (lf 1335431) (lf 1080990361923141716) (lf 1335431) (lf 1335431)) (lf 140750240481440) (lf 16175145191) (lf 125353654517788)) (node (node (lf 11879456909) (lf 7453205258689818394636) (lf 11879456909) (lf 11879456909)) (lf 5033730061) (lf 141303419117745) (lf 1117012562409111563)) (node (node (lf 1319071) (lf 7674737340853250474026) (lf 1319071) (lf 1319071)) (lf 1777753) (lf 3514795) (lf 1117010363385823260)) (node (lf 3154468903) (lf 53332689952801) (lf 3440987) (lf 1053936877918912556))) (node (node (node (lf 9740061023700435124228) (lf 9150621006130030886998) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1613893) (lf 131407411765419) (lf 131950724382760)) (node (node (lf 14429905047) (lf 84672461881366) (lf 14429905047) (lf 14429905047)) (lf 14027448523) (lf 16510632146) (lf 1080989264223535204)) (node (node (lf 1876131) (lf 122059079008326) (lf 1876131) (lf 1876131)) (lf 12765570287955625001034) (lf 3326231) (lf 1080990361923141660)) (node (lf 62125695688745) (lf 1859683) (lf 3539301) (lf 8634085127377715462188))) (node (node (node (lf 9664831626) (lf 8855491120846208843872) (lf 9664831626) (lf 9664831626)) (lf 15637995717) (lf 7584211047) (lf 1116987273641295883)) (node (node (lf 33537051025421) (lf 7305703371390492999706) (lf 33537051025421) (lf 33537051025421)) (lf 15101206673) (lf 16577781975) (lf 117653515862044)) (node (node (lf 1400875) (lf 8781587036667273412678) (lf 1400875) (lf 1400875)) (lf 6510321755) (lf 3391789) (lf 126450682986536)) (node (lf 11437512784544503578662) (lf 195720855199842) (lf 3457393) (lf 1116992771199762486))) (node (node (node (lf 1433759) (lf 15972868206) (lf 1433759) (lf 1433759)) (lf 972891882010476680) (lf 8855513644349823500462) (lf 128652189450324)) (node (node (lf 10805829787) (lf 8191291205416773091360) (lf 10805829787) (lf 10805829787)) (lf 1761367) (lf 2105565) (lf 1026920777309929500)) (node (lf 1351112876781576234) (lf 6510338127) (lf 3260743) (lf 1117018059967332392)) (node (lf 4228309023) (lf 131407277777063) (lf 3473789) (lf 1035945568885194836)))) (node (node (node (node (lf 872488965) (lf 1117024657037197396) (lf 872488965) (lf 872488965)) (lf 6644342851) (lf 16712016101) (lf 136347495137291)) (node (node (lf 14026940553) (lf 7305676342096147333132) (lf 14026940553) (lf 14026940553)) (lf 1495245659191197708) (lf 9445818464107209818288) (lf 1035951068658057312)) (node (node (lf 1843361) (lf 114361021104176) (lf 1843361) (lf 1843361)) (lf 66526963769429) (lf 3260681) (lf 1080983764853276700)) (node (lf 7449600047) (lf 12986944727638820388896) (lf 3244383) (lf 8265105209906579554348))) (node (node (node (lf 1138699) (lf 8486529214475047567450) (lf 1138699) (lf 1138699)) (lf 1630279) (lf 1071986469458493610) (lf 94567060373548)) (node (node (lf 1777815) (lf 108861718052886) (lf 1777815) (lf 1777815)) (lf 14966972619) (lf 2023543) (lf 1080990361923141643)) (node (node (lf 56628540153895) (lf 15570960464) (lf 56628540153895) (lf 56628540153895)) (lf 12765570287405265141786) (lf 3490077) (lf 1117024657037197340)) (node (lf 11215841098488869093392) (lf 6913024067) (lf 3457383) (lf 8634103141776224976940))) (node (node (node (lf 647215) (lf 9150621013826612281444) (lf 647215) (lf 647215)) (lf 14027382921) (lf 7449960551) (lf 1026920777309929483)) (node (node (lf 10478164998020239958028) (lf 122056126218266) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 1728595) (lf 1693419988264583256) (lf 126450682626076)) (node (node (lf 11745468587) (lf 8781650092559614853200) (lf 11745468587) (lf 11745468587)) (lf 6510321749) (lf 3178801) (lf 1026938369496236072)) (node (lf 135252682399910) (lf 15906676933) (lf 3375481) (lf 8412697182392592056374))) (node (node (node (lf 1140957193) (lf 108860778528776) (lf 1140957193) (lf 1140957193)) (lf 1044953874766004360) (lf 1974385) (lf 1008923973335646294)) (node (node (lf 12819095707) (lf 104464745218086) (lf 12819095707) (lf 12819095707)) (lf 135804653084887) (lf 210014640652350) (lf 117653516222492)) (node (lf 1351112876781576204) (lf 105784551419033653416149022) (lf 3391821) (lf 1117024657037197352)) (node (lf 1564831) (lf 135805726941383) (lf 3383707) (lf 1053962166686400596)))) (node (node (node (node (lf 188423) (lf 8634085150467459645526) (lf 188423) (lf 188423)) (lf 14161584323) (lf 61030076604459) (lf 9060384808)) (node (node (lf 7674638256168252833928) (lf 122055186694156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 5436465223) (lf 974947) (lf 1117015861950873696)) (node (node (lf 1368227) (lf 7674737344151785357360) (lf 1368227) (lf 1368227)) (lf 1777879) (lf 3162383) (lf 1053965465221333020)) (node (lf 16040468655) (lf 123710025179297) (lf 3440993) (lf 8855401020266358947884))) (node (node (node (lf 614411) (lf 9150621008329054142554) (lf 614411) (lf 614411)) (lf 13893165251) (lf 15906726117) (lf 1008900883591462956)) (node (node (lf 1777801) (lf 7453376400973216923670) (lf 1777801) (lf 1777801)) (lf 16040845519) (lf 8121147447) (lf 1080992560946429963)) (node (node (lf 819750800901554310) (lf 7674737355146901635140) (lf 819750800901554310) (lf 819750800901554310)) (lf 122610245066955) (lf 3277089) (lf 1026915279751708712)) (node (lf 132503030849709) (lf 15369789603) (lf 3457387) (lf 8855473077860397006892))) (node (node (node (lf 1302673) (lf 9150639029324633423974) (lf 1302673) (lf 1302673)) (lf 15638077637) (lf 132507192090831) (lf 117657073008724)) (node (node (lf 4228128799) (lf 91270202834976) (lf 4228128799) (lf 4228128799)) (lf 14698602707) (lf 1153058410315186392) (lf 94563637493788)) (node (lf 11745452195) (lf 6241820701) (lf 3424567) (lf 1026940568519524392)) (node (lf 12819194011) (lf 13208400242012121219142) (lf 3473785) (lf 8855446061760190873654))) (node (node (node (lf 2214731785) (lf 15570370568) (lf 2214731785) (lf 2214731785)) (lf 129207314800843) (lf 1657386792661942320) (lf 1026938372113596502)) (node (node (lf 14966841503) (lf 114360350015526) (lf 14966841503) (lf 14966841503)) (lf 135804653068487) (lf 2105593) (lf 126450682986524)) (node (lf 11879686285) (lf 123710025162911) (lf 3244369) (lf 8412535047308448284716)) (node (lf 12819292319) (lf 9076870068535266394278) (lf 3506559) (lf 1053965465221333076))))))
set_option maxRecDepth 524288 in
private def p16480 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14d61dd8432852f14d401f8039141217642bb82969413282433545358a6a19aa502c9eb0b3d14d618b84b9007600fc01c803d140a0e3c3088a1105d2128c26b85d90bae14d42ab895d01aa13e40f5842713f61ad2508c4b90b12178426b4a0f8b0e0ba2506c4270d69282e0f581e294130c5c26e4a05862e12e45028a078bb2135a502c03b007214d406986109407140c2794a018b3a167c2c285db05d2128426b43bf877e0ef400a433586a20cd24ffc03b007e0d341b1868d066a19aa4fec15d086927ee0f4864513f305740f049f78242058a4fac6b513ce1a924f9c03f007227ba4f3c03f007a279a4f8c5db0b7927be162829693db040410649eb8bb6135a4f4c03f007a110c21e86a50d6a279e1d9842693cb1414279433585b60cd24f1c041011a01ca4f0c0190476239e4b08030911f223c14888e693bf0d0406549dd878211c21d5c325074b0eac27783a4936f0b7c1b18379068d137e21f89b687ef03fc1c243f58792137a113c3f507ee12ba112c227044a12ba4edc20309e505fe047817e820f033408349d98542147a4ebc3bb07b127560fb80729383067407f89c082ff05fc026497b81fe25ea4e9c47308e227461e08438937f085411c49bd88be01ca4dcc2bf0be525ee0d5897a936f0eec21c45f7887a10e22f9c1ab08e517ae046804e8bd3085411d45e3859a126a2eec0910099060e0c1804c8a170a9428545d1854226e22e3c039136d171606e89bc8b7f0a7c4df402f803a00ba018c01d006100ce00e803282a700f40a940c58076031211dc0230475012e01c804a8473008c11c423d804608f2063c03b018d04e60108138814f007c05340a9803e02a2052c01f01490a56162829485db12d417642eb896a0baa174c4b505d109f601f827c89b312c426c44dd89621372173c4b505cd055601e815487a312cc1e843cd89660f321e7c4b3079d16d62ee85b48abf17742af45a98bba16a22d1c5eb0bd115de2f585768a9f17ac2a745358bd614d228fc5e30a3d159e2f185c48aab159c2aa45458ace151229cc5670a7116862d185a08b27168c2c945898b4616222bdc5a30af514de2d185368b7317442df45b78ba216da2d5c5d10b5516c62fb85b88b0317dc2d845658aca16022ccc5c70b3114fe2e3853e89d717cc27545f18be213aa2f4c5e909d517be2f784ea8bdb17b427549a78142007c4d3498b808a262a4c6c4fb13190a0e023828280a30104028413f805204fa142c0470509050e0148142828300a40a04145805205120b1c04502c502c601380b0809f0104027404d80820132065c0430195137e1e38014863b0c7426584de849300ac124459b888206122b1c59b0ac5273e277820a8a63178c29849cd823e04ca4e5c2470611148e0d2847480b3148c02c49c1813a0ac403949618ad21442285c01d007e142c4e04287808e0a1a2f2c4b112c115ce2f28572939301140cc8072938f00744e3450980b2142405349c78062001c11c4289808e0a224e2c029033601ca2eac5d50219270e2fc84f4850f0abc14349c1853a007410c823a937f007411d45278a4e01624dec01d014d25de1c78976937714542bf451f8a3e01622acc5150ab126e61c782c68ac3171c2b0454b8b36152a2b8c5650ae125de02c82c712ee147a4dbc01d00ee012c01885150a390da61a782dd06d20cc22e7c0290b9d054601e8150829305242a185de936312c44d849b5822e0eb24d9c4d909d617642f585e88a8717442a1450f8a1e16222e7c19b0b9d26c625c84d8935f17e42c6c5eb0b19176e2ee85da8a4b149402c45858bd616124d6c4c306da13e22fac5f70bea267a2a3c5e30a8d175629e85158baa145228dc5e50a3526ae27c85e789d6179c2fa49a992ba1692285c57100b2142c29345218a4201622b6c059047614842adc5d50ad914b60508506837706ec02c45078a0e0162295c5d50a55142629585d50a41141e2838522837714940dd85090ab514a62f185288a0f141c29680a4934f038c05245418bc615022b4c5e30ad1269629485e30a2116ee2fc85578bd616ea0dbc1b700b2155c2f1851e934700a40d385cf823e04fa286c50d0b9d257e25c84f712be135a4b0c4b912c1049e09384ae8a1f143c2f049a1815e076a4cfc4b909f126760808210933713344c84999824600524cbc395096a0b642cf858705d1265609081329327131427c455d8bee1572190c4cb0642264627f84e28b0f17742c3498f813608422c5c58b0bee175a4c6c41909bd07060e381c100e5262e0d08162931313d423d85f50bee17224c3c4d70726176c2ee859e930b04840f3498383c6079c02281210346058a185c2230615260627e84e68003001c0028001053e0bcc11c80a70ade0fc62e3852c87cf0f9c1f884ae92ff12cc1e8897d89d616a42ee85ec8247048c257497b857e01ca4bcc4ff09cd139626484e48443087c11084ae8b2b178c2ca49778bc615f24bac12b002925ce0cf84728617011c15a8282860f0c2c255830692e3011c10e82af050525be097801492db13ac2c585e78bee179a4b5c27b084925a625884d9079e259e2ec85a78bd6169a2a8c4eb0aa217442f74965895603d407b81d892c70d4c13d833485930b24167807292c3136427b895f8bae25762fb85f492b713f419384e289b712c425f84da852b0d6414a4959826e052226bc4b109ad) (q (ReplayFast.packedGroup 6 0x8741ec4acb9236285e50b85fa9593113c4af4ac783b203d607a80ca958b176426c4ac38186078a48dc4c1089e13d248bc1ff03b1238e48b88e3071e246a2c5c2db065e12e42c54ac192ba26b22c5c58b09b12afe05880c08beb17d426b4abd889e288a55dc0ef00e52a460e28a90956f0ecc55b4a1f943e0f3a55cc4b913652ade25c8968956b069424a49f193e2282254bc083152d29e615c8a78938f020c4e3418f8072063a559c07f0211191626186448a17020c285439f81e60e7a19bc2dd066d178e28085e28ba3021c2e845c7802e171a2afc0f90abd2ac607c8a2c94e3140c538458186ae160229ac43f0a692abe07c89de884f0ed42134aad858a0e4a555caab0c8610fc3234aab888e11043534aa9823e04fa553c31f060d2a960cd81448287047c0a14aa38a2200c2550c2b9034a10bc2374139823a04e220fc935127a107c48549f5846227d254fc4d107720ff254ec1e702f2260a54dc23110212a662e6847c952f0e441634a958116013a549c3c50029184625c86109523140c24b4a79885e0a124c5c1251315157e15b8a7888db1404540446b88d601c423644a5889e13dc2fd855f0b6a073c25283e08aa70ec42c3844f0aa52a3e0cd8140951b2a3433083150cb92a3618b83130ced2a2e1a882db05cd28b61a180ca8a970e741c241df83be083a0a8c1510a9628b2102c20509e52a2607582f5014d21de015802910ee23ea026c05d02f60132543c9af13612a1617a8676950717d44d84a81888a13ca53fc0dd0219184626b86110bad00262b7855b07e2148400480a694fb12b42548308880b0ec41e64401880a12a42004a7b897213d253cc3430705289e0718a2694ef110c1ec4a7583d60352538c1c5042124e649c861e89c3133427049e185b20b9a2acc21513c106e62ac81b8932301b4034802b004e0e145388382927319a409b8650925f195434b81370c45132e19484cb004e00ac1838029127224bc45e890305e6264426484cd14e71a0432981370c41132e03680690056009c1c28383099629c616f830890f3009443c4a6f8052009c0ed4a6d805600a448ac3b9080521de015802510ee051c48a49c78a2e15bc4e34a6b80c6018423a4499843a0a0a0c7c18d00f61482093c127027d04e60c78138892b1254276849894d312bc15c842d04560a12533c4d3095d1aee07886ba81ab0d5c06a4a5987722962197c34f06d60cba532c44b076a1082531c23300292746023804513a1298610581ad08f9297e22b83e08b9b16a42e64a5d8992138627f84e094b7242c45081691239296620683d894af045c1084a55822e0832529c95d09ed29462c482e6949f110c2794a4d889213da525c5a30bb21372524c041008a071451f4a4789e206124d9c4b1136529161d983ce948709ec19743e587ca12ba520c5ef0a1a11ea51fc445030928f64e984369477179c27b4a3986d60cc2287c50f05d128de26584e2946b019402d81c8946714342f74a0f941e17b2518c1a1024a0502517c19b145504a6257812903cd28b601e81890a4928ae08f8140843f087c2068234873f0e7c1c24a29813a0b52513c0a10a11289607685209447130427b4a1181e201ca506c09901e601ca2fac5f50bad27ee1d9896892cf0f444b384d89303009c4c049f587660f324f6c6bb00e6010c0f349e988fa26be28685de91cf239c11c4997935e0cc24c0c02b060d1aee02281a300e5142600f85088d6f0f0c35ac4d1095d1a9607a80b08bff108c2dcc1eb029e07822c8c5930bfe16442dc844d0842127c27a466b83e6078232cc325074d1916274858106da160c308c95d09e9180e19389808b8713a41b680d50b8607ac4f645c389d20c444cb458787620f3a2c0c2d906220ba22a9c3e1093b16042d240d585b2035214bc5a10bfd035618889ad05d2161c2fd40d3807200ec14b86bb0c2219ac24e85c30b7214e42fe80d503d2191427f80d30202083410881eb03e606040e286590c061adc26286b50a6f113427b40d5893a03542e0449d893a18440f489e90c8a284422089f4893b127406ac5370cd6035224eca230cd627a42f88a230aa600fc01e849d0d4a28324f4c61103d2180c32286b513ce27a2352c603007200f425986a5026205d432246038c22180c01b81e90c8a27ec0ae81f703ce04ac00a80cb078e0a0421c4a238c22284435284b313ce0d8435a85f1088207a43224a21887a13ca50fc5a90b7928662c285a7079a128c173433786e60cda508c03f007a110c21f8a110d6d285620a83d8861b134c1864a1389a607624ffc36d062a0e5234cc50507451a3628082cd075915362d8854c852f0a5c335c3610c210cce26980af03b10a5e50a868d052e1a641998a191426191428284f313fe19ac2c782db0b0e0bac11889e982621a92199ca150d1a0a5c34c84b113d21adc1998645142617b450bc5db13610cce27884ed097200ec01f803d08821ad42268a090b7a17042ab85db0b26172c50b833293d312c44f44a158962287c50a86b713d327a422285b90c8a284c2f74a1f852e1a6450ec36313c9286e0ae81e6943312c42f8853701ab00ec01c80d50c21285625c84b1136613b414b869906c612e401f803d142a1ad42268a090b7a16e42ab85db0bfa172c27a8a1786ce11ec26b82c3061e0e8a50ac4410c8a284e0f4861094231ad4504c44d0849) (ReplayFast.packedGroup 6 0x12ec56285a700361a5c10b85870d250c362228503038a124a10bc21700361a5c25d84d90bae25742ab8151061a0dd4036806906ce0e0c50b84490a6a0ce42218a0286eb00ac0138aa6861b1a5c036806b005600a4013869b08ea0ed422b8b03084224241b3827b125e0c3416f8688842f006c34b84bb09b2175c4ae858502a201b4035802b004e19dc1ba8693042e0eec34d847508ae2c0c46282f512a10dd62d3801b0d2e0ec41e682310cc1085e33b8a15045e1984546835d13c1006e00d8150837717642c289e0803711dc300806b005600a401380250036003c20784010892117434d89b1142e17942ec81eb01da155c10b865503da100c26781e10cee058c1ba887102ca071445980810375100e014802b08021124536869303c2053c59d42178052009c0eec4d103b905463088a8502a201b4035802b0052085c34f84c913ba100a10bc63f042e195231fca850052009c57d4611950a05441f5861114de1952308ca8508221a7c10bc63f0d2612fc34e8151089213642ef850d08f60b0c23e81af036a06b42ec85a7150a0f6c300802b004a006c43b829f12ce0f3c117821704de08ec187855b12be2894308463f950a2d3c34f815108921a7458d81310c7d2d3e1dc802b00522d3a542c15100da01ac239431d835a082a0a8c69d02a21a7c2658b670d2e113c27f802b004e2dbc3498417063a2314542895096df2d9c34b844f00522dac55e81eb16da24bc4834b6d8052009c0ea4b6b8bf22da62d3858696cf00ac01484110801054634e8b670d2e12ec26c85d712ba177c28685b70bb2155c48d844f157a03b40f58b1b0c7e006c08e89f90d35047622784bb14ca0ed42118b0d161e0a9c1f0811d02a12d9e0158029001e1004206869316ce2adc34d813313fb11044fe4151811205425b3c4b9005200ac200840d0d260ebc4b44b6585de2a3433883110d3d2d561fd8b548aa713042a949c7853e271a5afc43d16bd27ce1ac89f292b713344ad4507803e141a004c01f0011239e00c80308b8b271c1f885c5001a001447349af8966168a269c9af09b10c26269830896c712a40ec483585b60baa410c4d108052066410881910692d86170822c9473134c51c49a1823e26825afc45d08692d76021804503cd2d5e0238b5696b70ac41c24b5983d617925abc21d00292d463a581370ff92cb6114828294cf2cb4533499389f2264c5a8491990f624640a38900968b017c5a24a13815e26845098141834e0502525c1ab08e9289e17a8a26924712c4525488181fa0302438c87105ea2202459c8b305ea248a5aac1a9028120661b68818923b21fc48e8b53828e24124d0c4d313412d4626087e6969f102c2648402969b03cc1c24b4b8ece04dc4264a17942e29ea4eac1f513a900460088025005608d41374b4980220094015823504e52d1e4fb81e095df0b342078aee93db07fc4f64aef86322bba346c4d107fd1536192868c82e715340b94b4580c60e1a3f6c3150fd92b0e28181c104212a4e26784af07270f0c549433185ba17c41c9859303d62b0c1984a0b86e617642eb858d12ba282c19845f5897217d256ac9ad15aa17ea3c2c315062e1e125a1c5a914892d062078b4095df091c1364ad785c20f0c579450f8a1e13720b3c4b315ae059c4ac85ca82a306240a84a5389662bba4acc5a7148916be56689f48a8b16bc2a289588b93294c2e4459980b216641bb4b41848e100259fcb0503ad2cf620884e4932f130c16e8373132e13e24c6c32913192cae20c8b2a943f113427a89a9935229120b3c3b308fa059c50f8b3b8766108a094c129034515562aa85ae88970ed4263844b167304dc1f04381856e0e0259bc01305c92bbe57785ec966b2b341e8431d882e0c72599c44f163526be4d784809663105c5954b2f836211f251cc2e1095d27ae2268b0e8b1f0dac1ab84b9062e27ac2c785fb141628e2596c2e112dd2cae194897896530db448d447f858a11fa593ca6307b12c9622684c509e9270e2d189c296470ee458f4a1588862852590c1a9027d2c4e0908b12963f091c56e496385b6258a58ec44d08f528e616d8a38963706c4587416f836205ba252c4c509492c6615b893283cb010c02281e4962f018c1c04b1580e2018c0e44b138332058a499c21d050924a62268a7a8a5b007c29645ff876a115c2ff8a22913f24cc494828f113d2c460f981d6961f27a44d84b0d889e11ea585c0ff03c52c261b683150c2120861b9836b10412c1e583883506aa1c8a583c34f06b61c62582c98b03c1068e0f381e30346058a204c443077210241ec4af3899e12ba505c99f0186282a548c445152116ee57985bb1605294652885ac9607115c26084f496030b341d54ae595ca16b257fc36d09e92bf61d884bb12d12bee26881da95f316e427b4305899e091c1824af78976136257ac117074d206e189831710352bce1da845708412bc6166849095df16a44fa4aed83e6078a575c55102e92ba61ae836106b21bea573c3610e092b962c482ec95c7103c2004ae1855e0ae424b4adf90960c444144add899e0ff256dc223056a0a1256cc0cb03cd1c1e1898706903f0c4c40f4ad7876625f64be83ce880f133c203439389860dcc4d54297852e0e4a502ca0507292b5625c89ea8d071a741b6868295a70b8400a4ad1897e1362567c2eb159b16242d6422b8456))) (q (q (ReplayFast.packedGroup 6 0x123c1e183fd09e62edc02184ad06960d925dfcb03015601ca5b1c11f147e2ef42e7813f03522d8a5dec4d103b12d8e5d88a3f081228bc12b8bb9139a009458183c3151f04940f04a3f97622ee408f8a8f028628c40a08b63152a29dc51f89cc945f2ee45d8811f004a09b45aa8495145e2eee1218b5d00292ee608f8bb902822a3c05d820897730fcc05a8b9103e607625dbc0470d6e005245bc23b116d2ece17184ae95a72b4c4e542e385c600525ccc3170ea11ade11486b69243047c472c141173102965d980a49133248447288cf11320e44084475586260c5c3aa43c389a2047c1fe83c3002902a6155823d01512ed61518479058d2ece179823c9763009408f8bb116ba2d9a5d8cbb109a207445cc4bb18176173c4d18208844b134454f822517550e8e1d680f307452ebe424836d104d26964d280a68b3705742cd43a993de0ea25d6c40d153d273e4e78211022606aa5d5c02500290f7649e83dd12092b9e1ae8ae697530f1c140843a974f00f40c4852095cb0d741188ae5170d2c9e260836b09f112061628480825b04b4593466384aa198a5d2c53d0a56277257fc44f122d06564ae8a22832306540c888f28213036c0844a5d813629721dac4c10769272e26789ca8a9703fc2a5400b810e002a521c4c315fd1a6e1a98a42859f10f434d4115859e04525d1c29f137d2e860bd8994921301dc484402f802e00ba330c2f10cc11956014865493af10fc4eb4ad98122013a4cfc0251331264e4cf899293df0d8c56c49e186b227ba1c0c3430701042603c810893bb038c4ee44ab82d2278219dc0f9067506960d2842f13ed076e25581da940f0d641188317140d2ce61ac8b3889c3104c2704b9f86ce28125cec4bd062e0d5c26b85d90b0a2caa5cdc449142d2e6651881e0941f12d450749e993d21362438c87104212e5e1d88492972b07a42f64a5d856606aa208c41114b92e0e2818b828817102c2704a5f94be218422b886294bf1134227885e876b0ed452f45f581c2037c2fa455183d201241b0855102ed26f60d889bc887310e421981a508e517262e4847a8b9b113c2e64af387722bca5c9c0b304112e4609289a303c12e3e1d7849f149a10d2508ca1107fd17de1fa85f6971b140c51045c5853e1712525c4ff041923b62268b3a8a47148c52581e0912323b4147889081df03bc0654b8b85c625ba5c4c5011441272e18f89ca95330ae424c49bd889e2a642c34917858a11ea055c0ab122d126e2818445038a126a230c46113792e1e11883cc970b0d842f64915848e245208ac11507550e0607c83809707071410545cd87621732505c1e900920d8457544f5889213d216ec2dd14152e06220843296ff05745304b7d85b208c41ae82e696f711040ae8438942312a40eb41ab835628425bcc08516f1276604389d886770cec06542bd83320af25bcc18d0a4114260d2840080170a7c06e82f316f2002c2844b7981ba0bcc5b945e9853e17a25bbc0df02190a0e15b83430505289e1548a26800f001c5ba497781c225da5bac07f00612dce004823896e30bcc28449a5934a00ca11ec52f0ae208f215ec1790391092615e824881f703ec058409f806a027a4bbc2a112ed2dbe012809500e5062e06f818b0a3d2dae01e81910a41152e159854a96cf088400a43eb80c2018c2394289856e0a221f2c3eb07c926ee04182c7137600c2284c50900122d7e006823886eb23fc46f8903116223ec43a82a106e92d3e0f380f703c119e619c89a08cc7092c1ec465f8cbe0c4c18b86788cbf197c18a866296730b141cb4b2b85b20c4c1744b0b86c613ca581c041008a28fa084c0cd02112bee2268b1a95c30d842d141df83be061226fc045008e137a56ac1c50f152b160f4835b0b452ace18c8379074525864b0863e91cf020c4734a8d951a1a124d4c9a90a6d2a962208a19878210d2263c15d02c204ca249c4c7167105160a28aa5092508ae1158284851308a419f8288940f28645034aad81f22c2a53dc36b14f52a161b180ca94870b745214423889a108a536c2bf142529861e08b5e805f01dc0174a25896a0d7c2d14a13835611c24f0c0170095277605080a693930adc1a1849893430adc24c495f8656032a4a8c53f021924be10c82a50475242600b8030918b0abc499471d85460aac45146ed888e0f6227ec4fd0759068637686d3026e1c72092c125034204fa459c845100a0c5c42b4623856a088c12444f5887e188a1b7c45306de13d20a2c1a9028921de4ea81e11392082a438c1ad090106e604081b9005d1a7e18a8ad48a1f0b64189850e8d3b2684509467d889e161c33e85a703d6172c53045cd88f617341e6431d8a6e07ac18e469b95c2117c219434785020d1a34bc0ed03da1a4a33ecb6b15790f7e098867c823b113425c83b51362179450b8b1b0bb2177c07685570b6e14341ef802302391a4e04482a1036d1a262268b59041e06b45874677838a140c10741bb862606ec26e43dd87ba24c2330c2a9137d195602281a100e518fe152821904710e361c680e11565188e1dd8434880700a41b68403135918461e089fc8c030db42fa80d50ce1100e201890288eb09e4219442186b22ab2201c027039a22f20a8c357062e281200dc62302a2006c595869e86eb0bd42e2421783d627e200dc151042e1054349801b15fa1a5a10bc01b0d2e) (ReplayFast.packedGroup 6 0x19c430a84b513220e0c26783390d7204dc0f181e703d6053c4c98a0b0bf619342da8b7b067d00961f48011080e05440158027154e006c18b860b00ba00a44c884cf1272013c44a804903250046012802701820404004834d07d2006c0158029009a05445b68a6f03d6080425b891d00d6135c2f085a1072e0b0c13783d5002101ae33880d50d090136012802701820404004834d07d2006c0358671009a1a142c085850b3a0e5c161821516721b1a026c06b0ce2196c012802701820404004834d07d2006c0158aa706ce0e542ce858505d20b5c4e586b9026e0132035c025004e03040808009069a0fa400d802b00d62a9c1b383950b3e176c26d8a010ca101ae0528101005600a40138025123224b448088bb0402249c50281cd05ea194a007c1e9136500261f4800900ba01b40158029004a003c0358503040e24740a3813307aa0b5405e826e828f002403583e90a0604c4036805d028d01ae1f4800900ba01b40148025001e13cc035891d07a604cc540814785aa02f4008406b80d601740c080bd070e0722004c3f900120fbc0d4806907d201b41c2801b005200941ba81470406247413488e28407140c02e8203057a07821f7c06b00ba003c1f784f286eb00a446f807f0056009c012837504d224121f7c21103020fbc0e443f9881200241f4801b00da01a4012838510e621f41c783f8881302f41f48009080e009443d440796ca2a321fcc101035221e4012826910fd06a60138025018100260158027154e00240a8c029004e076c0d4404d80522402004c3e900da01a41c182df06ce0bbc00d8027063e272c4c881a7096e04040268151127219440048a82809b00a432d86b9026e002447b8205070e12943634009804a00a443a802b11f6009c45881eb03de07b40f181e11562013447e88950c7e0a9403b800887e704dc25243ef949e04ca1f4c32507250f0e1938393804e009408b80c0870f110c10a848916910cfe1da86c086130d8c5c442e58a02293a07bc02b004e260453e836701ed0b0622084f2856f00ac0138aa706ce2b2a12dc329063e1a1211dc325059a0856015802504ea105400841d186c22ae20d4c02b004e0c7c18441a7804e009418f80c0832719a431b8afd026219920a0c35f037504fe31086050c3e0d7c5954125898e078207bc02b00522e6c20340bf85c605840f340a996221a92052c4bd097e194a051c7850f2e0c4c3c4405780862aea01ac36305c9007e54a8025023e02ac12d801f030e28ac55483f307d20fbc07b81a7017e00d4135840f024a072c1ed805700a602ec5d880a301520fe409f80a1014a0f0a09fc8d90522222a054c05700a6064c0c6813f028206a417980a88353233c15e88c8828302844d380a50a5614f444c82bd112e0a44486413f8282269c297852b0ae214f409f8899057a24420d3c23d095d050646982bd119904fe2f4892f128504960e583db00ae014c08f84af047a05040c9818d027e0af448f8925024a23420a0c8dd12aa04944a7413f9226232c487812581420292051c01f030e28ac554811f004a2eda00fc11f0156028c0a083ef07d2268c0e881a7003e0d9c12d826b006a009419f82c113d9028e07b80a303c20494518401f823e2394055811f004a0fcc1f484af003e08f45c8401f842a2ec407b80bb017e02ac135825b07b60fcc1f4811f152a06a415180a3056e03741c98087004a007c0e5813f00ca01bc0388ad317660e1c44f401f803e102424385270a0e15c4006823b11b60a344424487807200fc4434409807614b21c9c11f01560fa41f9833e856f0adc447833f808e12bc1148baa856f0a34145888c835306a447488ef095e0a6c44841a981ba06a4451871d1152229c1798225095e028455788888353037401c80790352251449f82ab16e106a601c828f035225344a584af05370cfc15b8b2c842b02ac12d826b017e02ec07b8bb112420fcc1f483ef152a0e4c4ab8955129e23c44a388ab095e0bcc06e821500f20a3c5b9895305360cfc596439387260f0c00583f992920a4445643c392820a44452439391d60a44449423d808625945d980ca844b08f405340ab924208940378aa909a202aa112c225139a0e4c222811f176200d405f802516ba0054121826d059619544e28a9503090e4e07b80a3023e2ec45c88bbd09a208944e680bf004a2d741c983c3176e2dea1e1c393002a090c13683fd0566284a112cbb1044a29644d1843f02622c12112cbb1023e02ec01a80bf01ee028c5de83c316aa2d7411243c394b213c4276843f081209b45d682b305aa29b432c434b896612d44054125977a0492196c4450bc506a610a81a8854f28e400a427d8076289a07bc0b5124203dc5de8a8e8353008c155856c81ef03dc08f8bb9004a268c5dd8b5d078503de05f8bb117720d2c01a802507f606a41fc826d15520acc0ec80bb01ee29644eb84ed09e20b5453683a681ef0fe40ec83fb0352047c4e6826d05660f6c5ae897b002a01cc10980f708e210742208bb713a62e84153827d115d0a9e19688bf054e2302196c2a9054a230a13ec8b7116a15ac45c8573051e09f41968882869702fc5dc8bb1023e00945178257069629f453b89cd090e1a740a1448795a62b742438b0286972ec401a8bb9145e095c16582cd023e009451f8409139a11145b181a7134607441fb8bbf090e)) (q (ReplayFast.packedGroup 6 0x22162528a90903f207c3ff4883825e1882440c3110fc107fe0ff87670eba0c443a9462184b6188243ec7230e0a0c44387487b836227a23fbc26d04e60abc3fb48798e6a0d6c42847dd82ba1afa305c72b06b6212a137c13f04dd10d6414880b0b02212a1e1c22d00290bb63c980490e0908b6171822c8503005414082ec805710d4022802b0786005224fc49f0fb9168e57485a2897712ec25f860a88bb11741e08b1e82c7068c065806f80de058c5a748778c2a113c31b487384622b3c5c3481b91022afa3fbc09705a908b6140822c815b09040564439889a205a11fc223047e10e23f6c3b10fb9124625284908fbb12cc4be47cb8f8a07a439a47c38f8e07a439b465f8cbe19d435183110d0d1eae07588d6895b2ea44dc8068841312b410447978dfe07a43c641e383ee078a3c7c9d105c10cce0f9833286ff2d740a8437d86fe0df40c942e185c2005219cc1e91571062e19c8a7080e3058c030806f00e2062a3c2c99508691e0625a8550886b10d421b8047005508a611483e48673292419c4755852223fa3a4c28f11f9073e22281c5039e126a07dc0fb04190ea628281f70751173e2e789a304151ce65ae8382806b00d432c47339256228414889368e3f05e4589471d80fe0432383c82906e620f237cc33b15391bde0d885508de7045c07d804c8b870b642e18a0e8d8f0d8436f4487890e1fd41aa86fc879b169c2c283cd09460baa32ec40d0cb91b060418030822b04541bd8b4482b7056c35fc1e7169e032a0cfc1370769066e0cd819e80db0c5c036408981122ed2255c0770955171603f85c48c031034591434b881a1802008c3c5002108ee258834a83172d7411d4085810a062a35dc0e113b11ae60f280148d4b0d7452945078a0e0c5c18a86f68d1b07a43c746858fe20b743fb431d889a172c2fc831d08f90d661b083588d071b340f487388d031ccc0f487c28cf71c0c0f487908ce31c6c0f487aa8cd31e2c0f486fc8ccb1134521430586320c1232ec60116422c8a32dc6bf13ce1ab207dc0fb0181196628289b4860b0b7c1bc8304894f0d84253461586ba185232ac36106ba1c02253c35d094d18de1ae86368ca70c7c182465190120c4c413464d897a12fc3e8463786c21c0a319c2b308e118b618b83150fe118ae222849a838f091c056c0ad155a2a9a04fc2d10226071c04f461d86ba18721b5c81b06d518861008a148c3f2b6c46282728c3b0d8437e461586c21bfa305c7dd062e1f2a1acc3590e3d18161ae83610dd1154e1ae85528c03133c48a45f786c21bba2f4c3610e49179e04681848b6b1b6c0f487408b3f1e040f486f28adb080c2b6458380de07dc5a345738a022c2a02bc05703c5080e0fb82070226080a2b6c5030416083408781928ad70d642f38a428abb111c4f241a7841a0e9c0d383ac8aa70d84366454d97321d92096c447025915160cd809d039107fe3aa81fe8a5f04f4238452d9452263c16a419982c6066455a452b89a2119409e83fe8a0f1c1c37d449b809e061219cc30d09360ce45c144f5802604ca26dc1170a99132e10689cd095b02cc0ea44a786a61be2055c0ab04e1129616582d100e50dae3f687fa83ff1d2418a874a83fb07f40ff8072869f12e41a7836b130d02fe09f80bf00e512860f98ac715d9123e0f9820c86f70d8c1d683a706f604fa243c35f06a21c42234cb450229067e268819d033e2842230c13b104110ce061899685c30b8416b440983d62e3a203c28116f5100e226891687f3081c0f043ef82ba0fbc30843f588922d621f7c44916b207821f4c23107a10f0e1408432877f141452b439788ce11a403943938a8a161a1c3c5a50b622cea05fc1190759002600480be80af002402b423d801208f21c1c00917650b8e00482e2854f0024153437580122b4a1a3c009139d0cfe0048998825b0024096433980122972176c0090bed0ba60048b8a85af002454942c98012118215ec00916cd0ade0048b56835700240d5425b80120efa11dc00910ed08560048a66840f00244ea420380122b0a100c00914c5073e00486ba839b002450641c18012278a0d4c00912f5069e00489c0832700240e04151801225d20a3c00912dd01ce0048072827f002416440158012005207bc5b3092502f62ab85b2814b00ac4fe406d86ba08c4503849f094229441e6406b82c20782034c00905c60d1c00a402b80120fd2013cb87159a2df2012c14f09e9006e2808af0802304ec346400980120ca400483c30996006c4bc802506da0042012c417001100460048b3d06421a0432e80110cf60ec45724011801213fc187899b0022006c26583671302138c4bc84c906da1a0420c841714e61a0c2a9867a80230c3c1c9400980220fa400d80250012188418a84bd09ae17642c2813e804b00440048025063603dc11d862b056e18b2012c0090c3e006c00880090056009c18b8357004a069c5538101173d00960a8802480bb0b64507404d8a0a2952014c36d0841009625f861c802318cc004c00903e62db2004c011063e0c3c004834d09de13c41f4801b004a029405e820d03d6180432e865309b617642eb85850aba0ba417684a7045e08c40e7867b14b229ca012c011063e0fa412d865b003601b403483850ce216042c1895d0805004600483e900da01a401580270022101c553815114fa0d9c19d80250cb6) (ReplayFast.packedGroup 6 0xb4c1c24107851e23e205bc09b11be048c483810704a602da083c0e101be037448188f711620be42a540b791f6145c29f85110a52048c483809710ea007404d88df0122225404e88f500ea02dc15283c311fa0e7408382ef05f222c44ee855f118d041e1ce8381020e231a05bc5110ad2145401c808500f623dc47982bd05de152c48182a9016e22c215ec2390c7e084c53c88fc855b242443a4123813a23d40c6809710ea00740488895002e00e404d88df00ea2dd4288812312060ab4070851e824701d404e80970122225404d88df024623e443a801716ea144c28d8515003a23d403082bd118e033406d828f0956012c0c788fd11e6059415589f711f610c4215866313290af609188f9012222541478ab111f9048e04e88f5031a025c43a801d0122225400b80390136237c03a824b11f60aac5ba85110ad2021428f88f701c2036c06e8903118e22c4086c05b021a0bbc18182fd0472084c19f410d80be016c05881d3057a048c1a08b36810314ec040839102190c6e0d88392830b037c28f415782ae061206bc0d70636111c2228857070e07ac239438781ae0c6c22384450812215a18dc31b10ae035c1c38b8308110e1e06b831b08a613cc42b86bd03ea07dc25081c5094a125c22483870936117c101438781ae291c2cd814f070e217a24dc0d702f612840e2831b08a61af40fb81f5094a125c535849a894307ac18d885708e7218410487e7098a035c1bf82cf1352217a229c85704121f9c26280d70d7a140c430840903d626a442f82cf02a1102606b89f903c2217c52f8407829e0e1a18dc13101ad05de25986f681af1cc40bb884d06b61f040f48811096a1dcc06b88610bde143423a40d782ee213440884b50e620d6c3e081e90a06035a0bbc407105e05dc124c36306f20c6a0bbc17710ae04bc124816282ef05dc3e0440785de09244c18583150a141402683bf064a045c26d829783ea0452124c2490ee61cc43e086f710c203e618480f90d7d092625a881081af012427585510a7206b44ce80d6841305840f9866b14621c7c10441778e6207a402483bf035a05dc2aa8406842b145448441e386da0a5c5214199851a22820b0c66b16ba131c3358161087e0eec10a8201049101fe283887c806701fc019419384420cfa088c101149503e6090850101f228840b140f981f210544ca40f989e20b3409085e30036066419282cd008a117c0c9811103c603e41d244078b0e2a6c1e842f5907e1f6409b876080db17642eb858d12ba01b203dc07b174d0aa6294856905ea0aa45af8a8887f3006401888e700fe23821f3c2b308e50f0e47d82a912050ef6022841f0d890dd60978375042902ae31980aa834f069c1e1424984b60f640978249078603d2124c40d0c4610540d382490a690dd61de801486b3179c24d432f889e0c565198b2e859f0f1c20387dc815f02bc34e40f583e603d426884a085930ca44cd427f9582169211fc4ad0029065622b81950b720e1a0edc5af05d504ee2278a40815f02bc4e583750276076a0f3c2c911090726316881e834f090c11f40e781ce1eac45740e781c6039c45e4113962a25ca036ca7b03920cba014c3cb136217642d383d1046217842d081a7059e12e44b483b3022604ac57e81e70cde01b440687ff05c21fc418a802883cf1024089c359034e0b3c57e84b9136225a42ec85a707a208c411789b10bae25742ef850d0a860ebc2ec8b5d00a212c42d1867b0f2e1a0c26386bf03ce07840f585e5171e112422984ed087609fc1a2852d07f21ccc03a811307ce084443881ad052205342ac889c859f1a2416784b913622bf44b485d90766169c1e8823103162032167c1c50a0612e44b483af059e080c4fc46898d120d660d384b9136225a42ec83b30b4e0d641e88ab904621812231c463048a2b8a344cb8d069a26c455c8afd0bb2169c1e882310f2e131c53041118222225a342ca1d0fb9127e0d683be8357045c34441a7835612fc57e896909b20ecc2ec85a707a208c40d38655093e1814095880d0cde0b843428a1d03020efa0d3c50516ba013408b8325077e131c0fb89ef034d18163468700835706ac25c89b112d217641d985a707a208c43e641ab8c0a127c20481aa8dd3131c35f4409888212e44d889690bae25740ae840913f106ae25c896704621de40f486e8832b161c0ca85a4823329245488b8314e2117c08c81aa914f103c196418b881e062a175c23105d51b1e1ae86c683bb14040ee445d881e1172452c08712ed228e0e2862a84072d741014069869201a22a9c1f3170501b6427806d10250cb60e2832c893f127c4d94475836212021a4c043008e0d2218dc50506362bd20eec2cd06c62aca0e4c44908e903d63358aed146203d208aca35022a07220eacafb0aa503d607a81d4815302a40ee4385870a2d6c15f8496913f2a1c2014899822e2c021d5c1170755225e08c82c885330d8414c415f82be0fe2200c30b0801185630a85530c6e047432a469b905220f434d885a912702ec13a489189be051a447c443082a178a446c2210469222e02f8b1684f720f413d885a82e306c40b84387870e291225dc4bb1245127624e8586897712ec4d940bd84f602f21a9c36106a61c62225c7930f420c443d940bd94ca02f42254889876603de5b480f6910322043e7488795be202a440c8810fa9)))) (q (q (q (ReplayFast.packedGroup 6 0x23c47a800700c601845ba803300062d4c04088f7168a0fdc00483630a020eb2040c01d01be0214040406180f623fc02a88fb053e014c44a802f1202012c43a808d11be0e4400380750a2e146429f8565152e241423b800916ee23da004c06300b62d142f98a6d07ca0d040044055813a00660178901009621d40298895011a237c03d88ff0722023c47a800700320fe428b85190a7e159408380550e39014e02d8063000e018402988df039a23d40258875007200741b3807b11fe01d4434828d05260a4447e88f9043a2c64141841d118e022c48382a3031a11e448485110ace147c22d80e5098226ac0b680cf0b8d022e003807b11fe0a3447e829111f22c6420e805b00c6018402988df039a23d4025887501a223cc0c4816902460552029c04b10ea005c0178901000e01ec47f839116ea145c29f8109118e014c47c828d0131012e04588950126237c0178901000e01ec47f8075009623e414688fd043a2684141832b118e033406d8097018a02840484097872214c429d810a812302d4458404b8116014c44a402f8096225401788f900a701ec3aa402f84ca016c031800700c2014c47d804b0122237c0e688f510ea225403d88ff052223e404b851504c600ba04bc0070096225403d88ff051a23f414888f9043a0a0c4638b190536016c031806100a623ec04888df039a23d414f8023073e0bdc17c84af116210b4071818f120d024644a887500f623fc10a80910a6614f414888f9012e02de084828d118e02664e488fc812f01ec47f838911160cac14688fd0686231c06680db018d024617782f90b8a22c2025c00700a6006447c803184c6241200cc08d11be023c47a808b10ea01ec47f88fb053e008c03a806300c20064482855900620f6c28885190a2a1594025847708f2241c4dc846f11ee037c5b5828b11e610bc47e404b80f623fc2b48ba305de023446f808f11ea0a7c011807505160b1c47e83890702231c01d80db16f22e9c483809111e5001e025800680a70964482404b80be0184031807b11fe240c1c788df038222540498875002e026447a838b1202012c47e82c50522046c47c8907031a014c0dc826316a5014e47f829111f223d40b28169009223cc4ca83d5123a125436d404b80f623fc1c788df00be018403181c10349001e03d88ff1206014c47d8007112a012c46f8097016e046e04c88f5012621d403d88ff00c60a4406888f911e60874142841d0236048e10a8548823705a40c4815302360ada025c039004601ec47f82a100ea03840258521042a21d414888f9012b099c482404b816e01ec47f804b10ea025447a818911e6025c03d88ff01a30a4453c821d11f1012e07080b7089201ec47f82a100ea018c4348017042a14742cb828d05260a4447e88f9043a126453c832b11e606441bb84c3147605ac068804a816f241c05b88f5012a21d404c88df004601ec47f812308aa174410a857e824721d446f803900f623fc35d810d8a22242205bc039004601ec47f818d08f20224452857f11be145404982ac800f014c47d8023120601ec47f808f011a23d446f800711fa00fc05b8907031a11e445240b791fa01ec47f8903051623e447e803f011a237c070808f11ea022c43a802300f623fc08688f30312142c05b88a4821b05ec4ca83d5120902de1ed847707d5001e04688df01c2023c47a802300f623fc1508075000e144428c85150ad215945d3810d011223cc1098a79120d001e04688df01c2023c47a802300f623fc1508075016e0b1c0448477120a241c09188f3174e001c2ad810c824729e41148aa0800f023446f808b000e21d2086c07b11fe023c47a8089120e0a8403a82c708ee022c43a85bf07b60faa05bc08d11be022c43a807b11fe01d42bf855b021a023c47a808b10ea01ec47f8063031a062448388f3085e0a1410985bf07b6148a029c0b7024623f41118053112a023c1134053920602dc09188fd0446014c43a8095044f089c47a4053824623f414488f50132014a144c223044f06340c4890714f223ca029c12311fa014c03d88ff054201d446f89090a22145c28c85950a7e15941638291061623e4195837705de1154311824d120e089c4808345071a033446341a5851a2252017cb53005d048e03d88ff0516027205bc07b11fe240c15080b7112a022c047808d11ea041c43a88df00f623fc03a810d803a15fc2be85150d76000c018410780f623fc03a82c7011211dc483890507da0faa05bc07b11fe0a4404ec8f90137093c4824097851a23f2048c42f05120f94535407b80ea024404b889510ea005c01885110ad2024444a809b11be01ec02a80e101be036c06e890311ee231c4588ab111fa0a3c47c810d049623ea03dc0b71202144c28d85110ad2048c483809710ea024444a80170136237c04e88f500ea017c03d810711f60af412f88f90cc2240c169804b095605940d242d3819a28b446342bd8a26146c28a8875003a09cc30f8971085e23cc5d384ab078603341a188c6834b06944794107816e088c28885470246241c04b8091112a027447a82550c3e29e420e88f3031205a40aa407b8122225447e807b11f6092c083407b816e240428885690a2a048c483809710ea007404888950072026c46f809d11ea017c152863f125e021403d82ef05e20f6c47b88f3120629ac4dc8429090a) (ReplayFast.packedGroup 6 0x131c38f405780ae19da013c08b0eee01cc3b2841106421dc43ad808d0eda0ec43a88311004d02360458b310eed022e4d885d90b0a022c3ad80730eca16043a8408b80e61d9431786db06b602bc2a680290eda04c42da8922811312fc43d408586ba0baa041c3c508c102061a8883480fb141405f407b87520782009c013045901e6277834680ef0d7443940758c060c9c4ad84fd074e09ac40d40738db618bc3a883bf096a06b403987770aa21d04098876d005208c405781410eb501ce08b83250c5e14141df804d033a0dec190811502f21afa036cb4b0fc101861198a5880bf005c06b405b837e055a02ac1e91709014e0a18016809f10142d385cb0b4a25742278abd0b9a246c34b847c8097113c587404382c200a200dc4430ae6006c0218b008037006c0258b5d168a06a428080430419012e5ae837d111d006e22184150035010e172803387362262018c3970c21008e16d806c802f04dc000400d801a0b243e480310822003600680170ff5003600681310f110036006816100462ba401985ed0f9212c425988030ff610440a1841716a221aa019c7c90bb62b44401841100632d44017c14300010036017802300621ffc006880115d211340b387fb08161d2c235886f062900c63e487ff001a2004574844d08221d2c2358b51028621b418a400d80621fec0068017900600a425c89fb02c21ffa006c98d099a003400b87c88063140c221802f082613843e4841116a20514000402f900612e457489b3004707a437d40198ffa200400c8afd1005006627f867d0ff9005e2648b510001003626484fb0832051409a843d08861ffc3fd898d09921ff41da800b92b216ca004cb5d06e9001e35a81268007000c002cb5d1105000e5ae80030466051a001cb5d13ae0c7c12d83d909da13c40018257028e2d843fb828706f20c1c05c83a680070c7c1368241028d000600488f90066000447d82551209000600488f90006013c44a87490006013c44a800d11fe08dc005890100020e2400288b105e6001c1e183a111be005c55888c6802f2e9408440058016240400488f9016a21d448485110ad219844818ab10009001e001804f112a003447f800b1202002447c82f3137e15c428c8909000d00360178009801624040008389000600640278363112a026c47d800911fa25c433c8a9911fe240c1d283c3120e01f417880ef0166231c07388b104fa028400682250afa114416340098006013c44a8001001624041c482a50432002443a80b5116202ec17988df047201e42b7853f14fd00260018019009e22540058901000200241788903002e0e6447f40198016240400083890006026c47d8023003223fc56c8895007200c447e82a5009621d448480770012144428b82ef05e20bcc29f890311620ac41d080fd11be206c08488c7008601cc0fe8187030a23da025c01904c223fa018c21d008e051c11a401980160b0c32c8000802f012c0d2400b864a0002002c8c700020e2448485170a7e042400c40018006013c0008005000f21d41358904800b225401c8001000e0abc00288f90006007448480770a2214542b4890504d2095448088fb0cc2240c16a8489091a122c24188f5120e06341558521137e03641778384800f001447c88fd00960a3c44a40058002097c482400191fe00c448080010722237c05988b111fe00c448080010722237c0028903006623e400b88fb05e6014c1338875000e271c1f889dd118e0d0c47e80090015014e0188901002e23fc00083911126237a00bc8ff000200c4480839100a6237a000c03311f223fc00b80b31162000414f80548003001448180170062240400082ef05e623ec15d8b4c8003005c002890311fe000c02988fb000203a407188f7118e0cec558820511fa060c0d24053800a240c079803311f2000c10d82bb16ba01cc0af8014800300c448088ff0002003428880530d8221d2029c0bb002f00cc47c8095002d00362b4852904720034053401791fe237c0028903006623e443a804b112a242428b853f016d001647f8031120200cc47c800511be02cc4588053002e015604d88fa802f020c075800105522a8a002c031006623e40028101012a0302002c0e111fe021c0188901000602d443a804f112a005c0024053817621d2019c03311fd012e001804e806300c447f802f800600bc47c4033800600be148804f1129001e4e3800707e2237c4ee80ef118d006605988de801717ac44a400992c22422003c2f30b8900161c885d516e9000e03d88ff00ea001c0178901009621d40298895011a237c1c88003001600140048b7511ee145c06f895080170a8c14f829d120e23ec47e82fb05fe29a2004c053112a006447c802f1202012c43a808d11be01ec47f8391011e23d40038005137611dc23c8907120a26e410f83e4800b000c177801911f2014c44a808d11be012c43a800700f623fc02d8005001223ec2e288b106060bf40c9400980060bbc00c88f900a6225404688df011e012c43a800700ea0c0412788b1123a03744d24003803223e40178901009621d40298895011a237c03d88ff0722023c47a801d000e01d402f805b00aa23ec14f8009120e063423c8089001626ec2be88b10006021428f80b111ee036c0e988c70442277c19f400980f623fc02a88fb053e014c44a802f1202012c43a808d11be)) (q (ReplayFast.packedGroup 6 0x177414788a0800f002420683b909a20ffc54f8011027a001c56d80a704a6092c27286ed14ee15142ee898b14b6107c3e24007877210341ff84df0a6a001c171830a814f103449b8adb0162093412880a68163103449a80ab851624aa053c40d09ca09dc1de82008013002430080b08013029c1dc840d0106208409e8009127602cc05b8a77015502de206825d07ae24dc05b8935057208aa05bc40d040202d602081988167103404184df0402275a004c40d07722084004801f01060c3c045827309be0802053c40d0012091412180a7126e02cc448808a81630ee420684d1153e00441228243014e24dc05880b3927609344eb892b050a0a2c49a40b18116137c29a83830615029e129824b1276275c04540a389a2208429783fc8143286406b408f864a023a04dc1cf14e10256105807303c1024604a8a4e808706c40a48ad0807f1044017403d908a1d8c09b87da807705741404039833e16cc2db85570bfa17fa01bc35b02060dc41ca400b8122002c2ec85d70bb6169c2c2855712ba00e401b809b007600f44f3804300ea19b201ec00b0972155c258803d0d4e2e3418480650d2a18345628642807b002c258803f007a109c21280d30892103c186864300aa183201dc5d90b1a140c01d866b15da26540398ba102fa03bc0ef403b801600ec01f80290d160cd4333409b8cb6002c02186ac806f04c401b864b001612c401e8a0b0c2500de01b8882812b006c1b2409383e619ac38f820a8073024c2ec8039012a002c014809b0cae1a9c2eb895d02ba002c25f89f90c4e07ac27b83f308922a94069409b826200e204ac557007e00f450440398bb2155c01f803d1412002c01480391556025431e803f007617642c683350c7102562ec8577012900e62ec854f0071024e2ec854f007217642d380930aae279c04d8037007600fc0958587079e034c1d784d1095e028411e88d481431adc00a409b8016010c32340938bb216342bb854f006e00ec01f809b026200e40498aab06ea18ec19b863d012b28744f98640807300e401e809502ea07a4303409b8a9e00e401e862702e2024c35380370c862aac095809b07be0a9c1e38014813716342c2803b007e0cdc3458a1d0d2a16043334095807200f40b84093801600fc01e89f1136102464d8800a80cb05742208a1b13f20cf40f58a4d086d002e03280910646002a048c065007e00f404986c301360254358801b0d9219cc04885c11411026e27880930d86185c032803f007200f431a80950d62157400d864f0d9207a450481b102e5025604986c313ce2d0c2de40938c2e024c3278635012a10f421f86c902ee1ac204ac0930c9e019430b836103d200ec01f8a1d0d1e19cc19a84b512d9024e032850508822c2c3ee409180ca141401d803f0b260cd4585868e80cb0194033c3290015019630b86a100ca193c03386c9007e00f401c89e10aea16c450486c30af6174c48b8449089e1844069406780ca193c01f8039026219cc3588231053215e42d489f5080a1b0c5bf80d280cb07a41ad8039007a19cc25a8aea808b29240224047879626543354045808a011c03280671479021622281c506b229c203acb870946021200cc1eb07e5002e27f84e7083201d400c80a109fe002c33e84e7082e2cf44cd8143146e024400b87568123006405084ff001619f42738417167a266c0a18091012a005c3a64091802e1d8a00cc0a109fe002c33e844f09ce105c51b899b0fa201d43ed8b290bfa143448b400b8126028400c8091001602540ca88128017024403a8027003202844cd884f0fbe002c0cf40198122024c0508b3d07960ec403a84c703c207ac1e785a512ba26b400c4091812213fc2738075082e2122048c09309fe139c51b8389082e20245d780908033006416c80768127028427f8b3d146e266c3e98143002e009a03ac4ff146e024c08b83bf01361be403a40a189fe139c59e80a10146105c40280b1148a029a058cb3d0146028427f84e70832203c27184b70b4e0c74053c09b1019028e050800d01460db427f84e7082e106405084e3096e12a459e874f101e201450f82c5101a262422486ff02ee27f43c640a3814213fc59e8a370fdd028605084ff146e2cf42738419105a105c411875909c612dc254835d04620f341e885cb063a16b4415857b0136207423a8917052a1e6c22482791701028627f8b3d09ce105c04a8b5d013a2114050804d077e045c049819d01fe2a741bd80ca81432cf404e84ff09ce105c04a809b1089027616c8098813713fc2738419167a2d7451b804d011e024c4dc80a4813308c459a8084812b16042c2859d06ae0c441b680d5072a07ac0884093822e13fc2738a3713360e9413580fa81230c441ab84ff0b0216142ce8395020229d4106408b8116141408b809301160efc0d680950626024425888070dfa02342a88ad50ca1025e57085d8812b0244045830f0962141408b83bf009a06b40ce871f012a209433f870906f602342a884690ca2228c3cc40958116045c2828093891e00a2048c08b00360c3c098808f8a0a045c1df82970099023628281aa8117022c0e489b10a0e17640f485a701462914098836a81172ae42538ae9011a195430e801b0c6e11341a68a1706ce0d24045408d956e1952045c08b081a1852045c6370caa022c1dc8614811704b40ea86c680e7) (ReplayFast.packedGroup 6 0x27ac29b8371036a06bc4d885df0a8607c42b08035004200740a5401f8022004c0258059062e00a4394835b0666007a02cc0291011012e4d885d712ba00a4025801714f611342c78808809700a44d885df0b6e227c3f1819f10aa00a44d887290bb22024357858502560b8c01b82d7104d00de1ad8b2a802726c42eb895d0bbe14342ec8557097200a4008869110921c6c49489eb163a113429b80ed036a06bc15081eb03a213a40f0814f141225ac145808303760032008c04b0262022401b831709ba17642c28011002e2a2c2c5828b069d00460448037062e13742eb895d0bb2155c02580110c120ba45ce86cf15e61b5c2ff86d9087e0eec043805904660904009408789ba175c4ae84b9009607ac0fb81f509ee2b242248027082a140c24840378d9a004625c804b0112021c0f4861b0c32025c26e85df0bae1784286895d0b4200dc44180271672245c240836f08aa004204bc089062e1a0a043c08906b62ae2025c02909721b543148089096226c42ec85d7158a257439f804b0ed627e40f584f708920292025c0290daa021c3a289b10bb202242588ac50e7e175c4ae85570c4a012c2ff802703161da2043c029010d02260448131025e2d74023873d15d212c44d885db172a1b4a023c621008e023a044c029096218a43b18505009a0efc08b83250daa06740d6837b0aa21cfc0e2802713d61ba43b540878c521b543a680af06be143c3ab405f8036023a023c01b002a01341df8201048202b40ce8b1516de017a014c029136217642d383cf075e011c095820909a21ce407a406b860a005a023c0470051017e18c826e8063072c03540098d66002401882df010e1f943b78b9105ae017a043c333001101ae02980d68063002435983330fca1dbc35f8b910242000400a8137010d0026004823b0f761cac0f480311052130c03580170112212c305836d135607ac092406b8e560d54414837300121eec0f48330806300c40048069932a1afa018c23b10520224425836d00121eec39581e90c16216c26189c3135611340f5806b10b9002641484c30d661dbc04b884b06da02844fc816102ba286c0f581f70fca021406184f910ba17e41f9812b0b1a035c1b486110062005c0048467038601e403440a1812e212c414885b0142217433285f90b0a10d2050c0970c16212c4148503101602a42e140979052022400b870706a6024442d869b04f616442dd885d114e035a048c2170866286a044c08906c6136a044c6b30a0a045c04487bb064a0dec0fa81bd041d02261248165011d021e56b80d680d7140c04a401f909226c42f085a1104e12f435581cb175e1a7c58489ff130e065c22c80870bea007a008c1050021016603586b8809726c42eb895d0bbe143425c853713d62c7459281ef03da0162012c449089e028200bc0670096009400b883d01122c1c3fc823112fd02260128353011101f6282807c8113127c0128761009620f400b808901220b341968a91081e112406b8097108222242a987d8812f0b3408c4091908626bc2e5847d0892113422788410c22035a044c025009620f43d484b30aa21c62025c131004a024403387a90e321d8442181b10f021fe2012c04b0962005c01280970e21009605980890dd212e400b8131014613642ec85df0a9e143401281d10dc1028e36884b1002e025e04b89b08113005c374809103a21c5a00bc0170dd2028c00b875f1072022407a87d7007220dc0f487a30162062c41d40b1811207a400b80a30f4604ac033883d0ebe26c42eb895d0bbe14342ec85570b0a20e407a87d7007220dc25c8b5d09d2113429b847b03d607840a7842314120b84251828b01160b9c3fa40a3811207a40338b5d002e012c3d480f50fb2131437486bf02b62e444208179000200541df82f515ae062c40c8a1f1085022603380170e221c64025c0f5005100fe5a180a2802f02d409880170da21c540b086eb009602dc38c80b1026e00fa025c0170da204c437080b50e2a024438b81b102c21bac044804b172211240588535081a100200bc131016a07a43d38161087e1dec05c87a91722005c0588a5906961e1c11781410f29005e00b873a8123140c04840b989aa104405881e90f521cec164803f026e1dea05bc0b703d210443d440b788221c6205ac41d016704c4097816281631e940f48712815710e440a40a986d6221a020c5710081029e22680a2804b2cbc012816e814716f42fd8af911d901f61d1807c803f007c0f8404f89a2058457681f30cd6262c054401f8ac6007a005c00b009d020e005859880b3002c34940418016149a01ac00b00b1007e00585248023002c0db4009857e0fda003c011081a0ee400488211262001c1ed801f10fe00d415980a3126624d449785710a32020c02089091141020e2068009000e00d415980110146020c10040a3877229dc0514035877210340048821003e0044041800704ea02dc1384011816600261218891081a2b6c49a8009126e004412680aa8023103456d8935001224dc1dc8011016a04b2008c011081a0f6c128887f000e0fec00081cb15b624d4004893b09ca091c1218245077200d400d852b03fe27dc48e890b02fe04e44508541021900d649d84e50772029c48e81ff006a1ad2053c19b08e10046206800707f609141dc84d114ee284c0eb4009881a0ee412586ed1256))) (q (q (ReplayFast.packedGroup 6 0x2961ae81da81470c440f1409f804a13da04dca1d002d02165bd89f9078207ac55e808c8033023400c89f880f3140c04f80951722118c1034063838a140c042800f00c601e40ac809b014603c410840a3810a003c031807902b2026c0878676813729240f34079838a18ac031c085001e2e3452481c50a061114168849700c601e2042c08515220b44165809b1705021622481310012101c0424003800602aa018c003006100260018008804b000c01240a18006112a04ec0031101025e00182ec80db000c036408d8006035a045c0030f8502260018ae6810f000c52f408380061a8a03dc0030d0d01ce001867480e3000c365406980061fca032c0031065018600187d480bf000c36e405b80061c8a02cc0030e6d015e00187ce80a7000c3b3404f800618c2025c0030f25011e00187c6808b000c3d9404380061f8201ec0030f0500ee00187ea8073000c3d0403780061d72019c0030e8500be0018746805b000c387402b80061bd2014c0030ea5008e00187048043000c40b400f800600840048815001e0274418400f80061b1400781510eea0ccc56b80310fd10086098800f80061cd43e28021001212cc0078851077e06b42a8402180061dd400788510f8a006c40a8863096a1bdc39a400f801e07cc59f84d10411003e00186c50fd2003c3ba80030062160c4c182d705be032a007c003102a000c41882d90622000c1c487cb10f2283a001c00302c2003a00ec12f002a004e44184f48023140c265400f8022000c009800f0262007457b801f025e0eec26f8015040210fc0d3802d002e177c2868143000204dc02384bb004207a42cf8aff0ef900860088af700060084011872116661b8a010c70316661b7a00fc4df11050076007800309be220c00e800f0262004c008802d0672004c0078131003a04bc00184df09720044378872f008606c426982c5008e068200ec00f0262004c25c84b10f7e1b9c26c85db170a1e5c00984b909b2177c286812f0262000c21f84df003a011c3d6400f801e000c2208045003e2bdc2eb895d002612e4010802902ba27e4032812b007608fa014c017042e2c9a010c00f000611040098029005e1a1401e401f801e000c22080130052007c4228a1d0dd1007e1c480290026003c25c84d5100a22cc26e85df0bae14344ae812b0052004c2c780170006110400e885500ca280a00ec58f002e000c48b84490055003e0098029001e1c943da85e90671003e009800f00a60042007c4b900521dfc37785f7001d004e0098029003e0084019864d09b2177c2a1801d002100ce009803300420c1403440218026000c1e08021099e00d625782df0dd1008601980290026135457480a909ba17642c28021124500ce1f78002803f058400140138006137c003c43f000b01840a34003802604c40098033000e000c01b8035025e2d7400282010c0a0144097840d15d2296427688a100e2242c287816b0f3900160088005003d00de4d885d712ba12e40018005002600cc0038011003e00d401b853703d607942068b9103c2051c4fb82430a1100de4d885d90b0a00e40f487910f6200dc3cf40398e421c0c5ce870c806b197408f834a8067004c09880070006004400284b915d226cc4d885df0b6e00cc340859f033e1efc0f4872e806726c42ef850d096200cc01a8b3315fe1eba01ac72d0dee1ef2019c9b10bbe143408e8afb089a245c3d64005800a004a003c013000e082200fc0331571000e009803506c628741e9801f06f20c644db80030c3e1a6200fc013003e017a01ac01709720044009801f006a006c4d9812f136217642c680390346030c340804b03d2258c3c8404b92c61c0a01cc01709720044009801f006a26cc4d8803903d22c6c57d8b330e5a112430082dd0e1500e6009801f025e127c4f58649008d00d600d80338d8e18dc57d8654805b1b1c43b8b1b0c6d007e098801380260044014801f005a26c42ec85d70aae257401987270dca2bec2ff87290e4a2bbc56b8234806700a400980331362175c4ae85d90aae007c008802d03d21edc2ff87b5060a071c06589828067007c009801100662ae40088013003e00b4014848706be1c9c3728afb03ba1ca2019c02d00521e2c4038ab915f6121c0ee8808805b00a4574802d0cd22ae2016c02900661c6c30787270dca2bec4d887290bb2175c281858f0aae257400b85ff0e4a160c049802c80670ccc574802916ba2ae433881e90f6e1dfc2c78039002e1ed416f84cf02520324016889f0f7100b6267824715ae0b7c207888d1722267c5a0827108ca129200fc013003e013c104401f8116004c014864d09ae17642c2801f15d22ae4010c0290ce219a401081e9006e1e62010c029173a1c2200fc011011600a432684d70bbe150c00ec3250de60efc01681ad0299004e0148013003a201c00f884700521c9c2c78017062e216435489b10bc216842ef850d0bb2161409582c508420b8c01b8b0d06ce20943298852803f00a43548505012a0efc08b81f703ea01cc0c089db153a0cec09f807a8027004c00f802100521abc282804d064a045c1df81f506f601cc35f4021811a004a00fc01308da0b340198a9107ea19da009c013003b2924222801d08922a4416582d115b2081c02d8056803b140c2f281eb0129004e4d885d712ba12e400880130096072c00f836f1252) (ReplayFast.packedGroup 5 0x423b800f000600fa002c001026200241f485a512ba16a400284c5014e003c4fc815d088207ac04f4005800204c4004847704620fa42d285ad0b4e25742bd85890b960014021800b0132020416c806b00c100162018295001e09e40424001800a018c5ae8013028e001400d801d003e140c000802900a602a401b4001800a006c281809503d6140c00885cf0002002400f8021011a01b4018858704fe0182010c5030022173c2318202803b00445ae85030b9e007c04e81ff0062118c2b6401180c600740f98010803b018c00f801d0a0601cc041865f015201ea00fc0630029006e002801b00c603e44ca858313de136a002c00501160dfc002808b026200240138017007600c401082cf15ae003c03282d90149001600f802f006a10fc0388004805f008425a835d0be216242f785ab00ea002200fc00f0042007c3528008803f01640988035008e0124028840d1141005e0b081f30cd6082438f84d11726076200ac0150412005c00c801f03d200c4015401f802a005c00c8209003d005e00a8209002e00cc00fc0310079005e00a808d0412007c01a8017011200bc020832f026e12d402b404189820224014805f096a28ec0f581e1029e12d4505402f803e005401a808d0412005c260814301120bbc0268029009e017c01784b5144a270c51d85b30b9603b40f6847d036604ec1f083e305420edc0208238809b0cbc0d88867022621b201ac209015e009a00ac01516ba2b5c0a34015806a2b5c2678b5d009a12bc1e28014809b01340554035899e0f0401a401f80ee117403b801f011a002404484f5046a01e4028801900de0824118889b0062015203cc7ed001101be01181e9009501364c1804d00de257a03bc00f16ba140c0498883001201e4046845700ee115c1d9807d03d607840a78b3b0b7a16a45c3407d944617e42d38b8680f3140c441809300a201e203bc02900ae12745cb4055815a00aa026c98502422d3c4af4019806607a402f400d801a0b140104017889e0232005c1310012106c026800b0a0a006400b82c1010e11ac49e4019811a0ec402a80210412006402b405585b601da005c027009e05940468209005e002c1188028809b023400483b1096601340198055170e00a202ac5a900aa017a026c07d08360024046804d016202cc4de803c816702341d884930b66169c18d8b87009502c61d880f70075013602681f9127a0f9c4dc83aa80fb023420d8449010e113c038807d015f00c401d407d809a273409989950f0a07e40fd83dd079210ec278813f056a188c18c807c815b012401e4019811a006405e800e802f0d8c00b40ab85be005a054c3570b85)) (q (ReplayFast.packedGroup 3 0xc00a800108ee023a004c003002a000423b808f0002001425a8003008a1bdc02d4007800a12d4001800108ee005404780090016001c01c86f7006d001e00481610112000c16c8a0f03d2001c01e400b8006000405086f703fd001e0048003002a000423b808f16ba07a400c80450142001c0184009800600540008477011e05845ae808900be00ac016807f00b600c402e80078152001c32284ed098e0092002c0230052000c025800100a2025c43286f68007005c0008477026204ac004800500ae1314001800b001a110400089f902ba07ac01285c88017110400084770016022404d80910f1e01a2001c057098a) (ReplayFast.packedGroup 2 0x670002001c007844d000a12d40448003002a0024005803909860db432289c28017002400180150002001c007844d000a12d4044800b03620034562802d058a028a006c001089a172c23f400b8012000c00a8001000e003c2268005096a00642b580368013002c00480528017)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16480 : (runProg 6 (evenMask 217) (s16480,get4 s16480 0) p16480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h38 h52 h54 h63 h64 h76 h82 h84 h90 h93 h94 h96 h100 h102 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u92 := (R u96 (R u90 (R u76 Z1432 76) 90) 96)
  have u29 := (R u93 Z1447 93)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have good : Claims4 f s16480 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5771 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u96 Z1640 96),Z2662,Z3947⟩,⟨⟨(R u7 Z340 7),(R Z6867 u52 52),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1914,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4602⟩,⟨⟨Z758,(R (R Z7593 u28 28) u92 92),Z758,Z758⟩,Z2233,(R u126 Z3304 126),(R (R Z5017 u78 78) u106 106)⟩,⟨(R u82 Z1115 82),Z2449,Z3696,Z5219⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5800,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u65 Z1695 65),(R (R Z2740 u54 54) u61 61),(R Z4154 u84 84)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z6999 u28 28) u52 52) u92 92),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1986 7),(R u57 Z2940 57),Z4667⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z7714,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,(R u76 Z2278 76),Z3385,(R Z5039 u78 78)⟩,⟨(R u71 Z1167 71),Z2489,Z3762,Z5283⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5833,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u100 Z1793 100),(R u126 Z2807 126),Z4227⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z7275,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,Z2024,(R u63 (R u57 Z3029 57) 63),Z4714⟩,⟨⟨(R Z966 u84 84),Z7802,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2334,Z3498,(R Z5070 u84 84)⟩,⟨(R u96 Z1217 96),(R u121 Z2544 121),Z3808,Z5305⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5866,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u100 Z1857 100),Z2855,(R Z4562 u106 106)⟩,⟨⟨(R u7 Z714 7),Z7418,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u121 Z2123 121),(R (R Z3119 u92 92) u122 122),(R Z4929 u78 78)⟩,⟨(R u93 Z1067 93),(R u62 (R u38 Z2368 38) 62),Z3610,(R Z5170 u84 84)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z2635 u52 52),Z3863,Z5492⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5776 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u96 (R (R Z1653 u92 92) u94 94) 96),Z2693,(R (R Z4052 u78 78) u84 84)⟩,⟨⟨(R u7 Z344 7),Z6927,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1923,Z2916,Z4622⟩,⟨⟨(R Z780 u12 12),(R Z7632 u52 52),(R Z780 u12 12),(R Z780 u12 12)⟩,Z2239,Z3326,(R Z5023 u78 78)⟩,⟨(R u7 Z1132 7),Z2454,Z3713,(R Z5270 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5805,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u65 Z1703 65),Z2749,(R Z4168 u84 84)⟩,⟨⟨(R Z518 u12 12),Z7028,(R Z518 u12 12),(R Z518 u12 12)⟩,(R u7 Z1995 7),(R u121 Z2955 121),Z4680⟩,⟨⟨(R u65 Z856 65),(R (R Z7745 u28 28) u92 92),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u100 (R u76 Z2288 76) 100),Z3422,(R Z5044 u78 78)⟩,⟨(R u71 Z1174 71),Z2504,Z3778,Z5290⟩⟩,⟨⟨⟨(R u38 Z267 38),Z5840,(R u38 Z267 38),(R u38 Z267 38)⟩,Z1817,Z2825,Z4240⟩,⟨⟨(R u93 Z641 93),Z7336,(R u93 Z641 93),(R u93 Z641 93)⟩,(R u100 Z2061 100),(R u121 Z3046 121),Z4723⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z7814,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,(R Z2345 u125 125),Z3521,(R (R Z5148 u84 84) u106 106)⟩,⟨(R Z1231 u84 84),(R u121 Z2551 121),Z3826,(R Z5466 u106 106)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R Z6409 u28 28) u92 92),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u100 Z1861 100),Z2864,(R Z4570 u106 106)⟩,⟨⟨(R u7 Z722 7),Z7463,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z2159 u10 10),(R u62 Z3193 62),(R (R Z4956 u78 78) u106 106)⟩,⟨Z1079,Z2402,Z3642,(R Z5178 u84 84)⟩,⟨(R u62 Z1520 62),Z2643,Z3874,Z5504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5781 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u100 Z2700 100),(R Z4103 u78 78)⟩,⟨⟨(R u71 Z364 71),Z6941,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u38 Z1937 38),Z2925,Z4649⟩,⟨⟨(R u96 Z794 96),Z7669,(R u96 Z794 96),(R u96 Z794 96)⟩,Z2243,Z3351,(R Z5030 u78 78)⟩,⟨(R u7 Z1143 7),Z2472,Z3738,(R Z5274 u106 106)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5812,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u38 Z1729 38),Z2764,(R Z4181 u84 84)⟩,⟨⟨(R Z545 u73 73),(R (R Z7217 u28 28) u92 92),(R Z545 u73 73),(R Z545 u73 73)⟩,(R u71 Z2012 71),(R u62 (R u57 Z2966 57) 62),Z4687⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R (R Z7752 u28 28) u52 52) u92 92),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,(R Z2318 u61 61),Z3441,(R Z5049 u78 78)⟩,⟨Z1195,(R u57 Z2509 57),Z3784,Z5295⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),Z5848,(R (R (R Z298 u66 66) u78 78) u102 102),(R (R (R Z298 u66 66) u78 78) u102 102)⟩,(R u100 Z1848 100),Z2832,(R Z4330 u106 106)⟩,⟨⟨Z666,Z7348,Z666,Z666⟩,(R u100 Z2075 100),(R u121 Z3059 121),(R (R Z4913 u78 78) u84 84)⟩,⟨⟨(R Z1044 u29 29),(R Z7832 u52 52),(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u62 Z2354 62),Z3531,(R (R Z5154 u84 84) u106 106)⟩,⟨Z1385,(R (R (R Z2586 u18 18) u52 52) u54 54),Z3830,Z5475⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6762 u52 52),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u100 Z1867 100),(R Z2875 u127 127),(R Z4582 u106 106)⟩,⟨⟨(R u71 Z739 71),Z7482,(R u71 Z739 71),(R u71 Z739 71)⟩,Z2194,(R u126 Z3207 126),(R Z4961 u78 78)⟩,⟨(R (R Z1099 u18 18) u54 54),(R u63 Z2411 63),Z3651,(R Z5184 u84 84)⟩,⟨(R (R Z1574 u29 29) u32 32),Z2647,Z3878,(R Z5757 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5794,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z1672 1),(R u100 Z2709 100),(R Z4121 u84 84)⟩,⟨⟨(R u71 Z368 71),Z6985,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R u38 Z1949 38) u54 54),Z2929,Z4655⟩,⟨⟨(R u96 Z804 96),(R (R Z7693 u28 28) u92 92),(R u96 Z804 96),(R u96 Z804 96)⟩,(R u100 Z2273 100),Z3359,(R Z5034 u78 78)⟩,⟨(R u71 Z1158 71),Z2482,Z3754,Z5279⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5824,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1787 u36 36),(R Z2770 u125 125),(R Z4215 u106 106)⟩,⟨⟨(R u76 Z577 76),(R (R Z7251 u28 28) u92 92),(R u76 Z577 76),(R u76 Z577 76)⟩,(R u71 Z2019 71),(R u63 (R u57 Z3019 57) 63),Z4702⟩,⟨⟨Z943,(R (R Z7763 u28 28) u92 92),Z943,Z943⟩,Z2323,Z3458,(R (R Z5063 u84 84) u106 106)⟩,⟨Z1205,(R u121 Z2535 121),Z3801,Z5300⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5857,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u100 Z1852 100),(R u63 Z2839 63),Z4351⟩,⟨⟨Z705,Z7376,Z705,Z705⟩,(R u57 Z2086 57),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4917 u78 78) u84 84)⟩,⟨Z1053,(R u62 (R u38 Z2362 38) 62),Z3547,(R Z5160 u84 84)⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z2607 u122 122),Z3859,Z5486⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z6843 u28 28) u92 92),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1871,Z2888,Z4596⟩,⟨⟨(R u71 Z746 71),(R (R Z7589 u28 28) u92 92),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2222,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5013 u78 78) u106 106)⟩,⟨(R u82 Z1103 82),Z2428,Z3674,(R Z5212 u106 106)⟩,⟨(R u96 Z1584 96),Z2657,Z3882,(R Z5766 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5772 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u96 Z1641 96),Z2663,Z3955⟩,⟨⟨(R u7 Z341 7),Z6914,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1919 u102 102),Z2910,Z4610⟩,⟨⟨Z762,(R (R Z7594 u28 28) u92 92),Z762,Z762⟩,Z2234,(R u126 (R u96 Z3305 96) 126),(R (R Z5018 u78 78) u106 106)⟩,⟨(R u82 Z1121 82),(R Z2451 u127 127),Z3707,Z5220⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5802,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u65 Z1698 65),(R (R Z2741 u54 54) u61 61),(R Z4162 u84 84)⟩,⟨⟨Z493,Z7017,Z493,Z493⟩,(R u7 Z1987 7),(R u57 Z2945 57),Z4668⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z7716 u52 52),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,(R u100 Z2285 100),Z3386,(R Z5040 u78 78)⟩,⟨(R u71 Z1169 71),Z2501,Z3763,Z5286⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5835,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u100 Z1794 100),(R u126 Z2809 126),Z4231⟩,⟨⟨Z599,Z7280,Z599,Z599⟩,Z2030,(R u63 (R u57 Z3030 57) 63),Z4715⟩,⟨⟨(R Z967 u84 84),Z7804,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2336,Z3512,(R Z5071 u84 84)⟩,⟨(R u96 Z1222 96),(R u121 Z2547 121),Z3809,Z5307⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5869,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u100 Z1858 100),Z2857,(R Z4564 u106 106)⟩,⟨⟨(R u7 Z716 7),(R (R Z7434 u28 28) u92 92),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u121 Z2126 121),(R (R Z3120 u92 92) u122 122),(R Z4930 u78 78)⟩,⟨Z1072,(R u126 Z2377 126),Z3611,(R Z5172 u84 84)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z2638 u52 52),Z3866,Z5496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5777 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u96 (R (R Z1654 u92 92) u94 94) 96),Z2694,(R (R Z4082 u78 78) u106 106)⟩,⟨⟨(R u71 Z361 71),Z6931,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u38 Z1925 38),Z2921,Z4627⟩,⟨⟨(R Z782 u32 32),(R (R (R Z7650 u28 28) u52 52) u92 92),(R Z782 u32 32),(R Z782 u32 32)⟩,Z2240,Z3328,(R Z5025 u78 78)⟩,⟨(R u7 Z1137 7),Z2459,Z3733,(R Z5271 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5807,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u65 Z1704 65),Z2755,(R Z4170 u84 84)⟩,⟨⟨(R u76 Z525 76),Z7030,(R u76 Z525 76),(R u76 Z525 76)⟩,(R u7 Z1996 7),(R u121 Z2956 121),Z4681⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R (R Z7746 u28 28) u52 52) u92 92),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,Z2295,Z3425,(R Z5045 u78 78)⟩,⟨(R u71 Z1175 71),Z2505,Z3780,Z5292⟩⟩,⟨⟨⟨Z268,Z5841,Z268,Z268⟩,(R u100 Z1845 100),Z2826,Z4243⟩,⟨⟨(R (R Z647 u73 73) u78 78),Z7338,(R (R Z647 u73 73) u78 78),(R (R Z647 u73 73) u78 78)⟩,(R u100 Z2062 100),(R u121 Z3047 121),Z4724⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z7818,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,(R Z2347 u125 125),Z3524,(R (R Z5150 u84 84) u106 106)⟩,⟨Z1341,Z2560,Z3827,(R Z5468 u106 106)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z6441 u52 52),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u100 Z1863 100),(R Z2872 u127 127),(R Z4571 u106 106)⟩,⟨⟨(R u7 Z723 7),Z7467,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z2161 u10 10),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R Z4958 u78 78)⟩,⟨Z1084,(R u63 Z2404 63),Z3644,(R Z5179 u84 84)⟩,⟨Z1553,Z2644,Z3875,Z5506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5783 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1659,Z2703,(R Z4111 u78 78)⟩,⟨⟨(R u71 Z365 71),Z6945,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u38 Z1939 38),Z2926,Z4650⟩,⟨⟨(R u96 (R u76 Z801 76) 96),Z7678,(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,Z2245,Z3352,(R Z5031 u78 78)⟩,⟨(R u7 Z1145 7),(R Z2475 u64 64),Z3739,(R Z5275 u106 106)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z5814,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,(R u100 Z1741 100),(R Z2766 u125 125),(R Z4182 u84 84)⟩,⟨⟨(R u76 (R u74 Z573 74) 76),(R Z7246 u52 52),(R u76 (R u74 Z573 74) 76),(R u76 (R u74 Z573 74) 76)⟩,(R u71 Z2013 71),(R u62 (R u57 Z2970 57) 62),Z4688⟩,⟨⟨(R (R u82 (R Z913 u66 66) 82) u84 84),(R (R Z7756 u28 28) u92 92),(R (R u82 (R Z913 u66 66) 82) u84 84),(R (R u82 (R Z913 u66 66) 82) u84 84)⟩,(R Z2319 u61 61),Z3445,(R Z5051 u78 78)⟩,⟨Z1198,(R u57 Z2512 57),Z3786,Z5296⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5853,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u100 Z1849 100),(R u63 Z2833 63),Z4334⟩,⟨⟨(R Z674 u10 10),Z7349,(R Z674 u10 10),(R Z674 u10 10)⟩,Z2076,(R u121 Z3060 121),(R (R Z4914 u78 78) u84 84)⟩,⟨⟨Z1046,Z7836,Z1046,Z1046⟩,(R u62 (R u38 Z2356 38) 62),Z3533,(R (R Z5155 u84 84) u106 106)⟩,⟨Z1386,(R u82 Z2599 82),Z3831,Z5478⟩⟩,⟨⟨⟨(R u71 Z333 71),(R (R Z6783 u28 28) u92 92),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u100 Z1868 100),(R Z2876 u127 127),(R Z4583 u106 106)⟩,⟨⟨(R u71 Z740 71),(R (R Z7568 u28 28) u92 92),(R u71 Z740 71),(R u71 Z740 71)⟩,Z2198,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z4963 u78 78)⟩,⟨(R Z1100 u54 54),(R u63 Z2413 63),Z3663,(R Z5185 u84 84)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z2648,Z3879,(R Z5759 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z88,Z5796,Z88,Z88⟩,(R u65 Z1689 65),(R Z2714 u84 84),(R Z4124 u84 84)⟩,⟨⟨(R u71 Z369 71),(R (R Z6993 u28 28) u92 92),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1977,Z2930,Z4658⟩,⟨⟨Z811,(R (R Z7694 u28 28) u92 92),Z811,Z811⟩,(R u76 Z2275 76),Z3373,(R Z5036 u78 78)⟩,⟨(R u71 Z1161 71),Z2484,Z3756,Z5280⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5825,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1788 u36 36),(R Z2771 u125 125),Z4219⟩,⟨⟨(R u76 (R u74 Z583 74) 76),(R (R Z7253 u28 28) u92 92),(R u76 (R u74 Z583 74) 76),(R u76 (R u74 Z583 74) 76)⟩,(R u71 Z2021 71),(R u57 Z3020 57),Z4703⟩,⟨⟨Z958,(R (R (R Z7764 u28 28) u52 52) u92 92),Z958,Z958⟩,Z2325,Z3469,(R Z5065 u84 84)⟩,⟨(R Z1206 u32 32),(R u121 Z2538 121),Z3803,Z5301⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5858,(R u71 Z318 71),(R u71 Z318 71)⟩,(R u100 Z1854 100),Z2848,Z4362⟩,⟨⟨(R u7 Z707 7),Z7377,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u57 Z2089 57),(R (R Z3094 u28 28) u64 64),(R (R Z4918 u78 78) u84 84)⟩,⟨(R u93 Z1054 93),(R u62 Z2364 62),Z3550,(R Z5162 u84 84)⟩,⟨(R (R Z1391 u89 89) u92 92),Z2613,Z3860,Z5488⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z6844 u28 28) u92 92),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u38 Z1879 38),(R (R (R Z2899 u52 52) u54 54) u64 64),Z4598⟩,⟨⟨(R u71 Z748 71),(R (R Z7590 u28 28) u92 92),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2226,(R u126 Z3301 126),(R (R Z5014 u78 78) u106 106)⟩,⟨(R u82 Z1108 82),Z2431,Z3677,Z5214⟩,⟨(R u96 Z1585 96),Z2658,Z3883,(R Z5768 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5774 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u96 Z1642 96),Z2664,(R (R Z4050 u78 78) u84 84)⟩,⟨⟨(R u7 Z342 7),Z6925,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1920 u102 102),Z2912,Z4614⟩,⟨⟨Z773,(R (R (R Z7595 u28 28) u52 52) u92 92),Z773,Z773⟩,Z2236,(R u126 (R u96 Z3306 96) 126),(R (R Z5019 u78 78) u106 106)⟩,⟨(R Z1126 u94 94),(R Z2452 u127 127),Z3708,(R Z5268 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5803,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u65 Z1700 65),(R (R Z2743 u54 54) u61 61),(R Z4165 u84 84)⟩,⟨⟨(R Z514 u12 12),Z7021,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u7 Z1990 7),(R u57 Z2946 57),Z4675⟩,⟨⟨(R u65 Z849 65),Z7723,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u100 (R u76 Z2286 76) 100),Z3388,(R Z5042 u78 78)⟩,⟨(R u71 Z1171 71),Z2502,Z3775,Z5287⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5838,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u100 Z1797 100),(R u126 Z2813 126),Z4235⟩,⟨⟨Z621,(R Z7292 u52 52),Z621,Z621⟩,(R u38 Z2044 38),(R u63 (R u57 Z3031 57) 63),Z4716⟩,⟨⟨(R Z968 u84 84),Z7808,(R Z968 u84 84),(R Z968 u84 84)⟩,Z2339,Z3515,(R Z5096 u84 84)⟩,⟨(R u96 Z1223 96),(R u121 Z2548 121),Z3818,Z5308⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z6061 u28 28) u92 92),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u100 Z1859 100),Z2858,(R Z4566 u106 106)⟩,⟨⟨(R u7 Z719 7),Z7437,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z2131 u73 73) u106 106),(R (R Z3121 u92 92) u122 122),(R Z4931 u78 78)⟩,⟨Z1076,(R (R (R Z2396 u78 78) u102 102) u106 106),Z3613,(R Z5175 u84 84)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z2640,Z3868,Z5497⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5779 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u100 Z2695 100),(R Z4099 u78 78)⟩,⟨⟨(R u71 Z362 71),Z6938,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u38 Z1928 38),Z2923,Z4631⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z7660,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,Z2241,Z3335,(R Z5026 u78 78)⟩,⟨(R u7 Z1139 7),Z2461,Z3735,(R Z5272 u106 106)⟩⟩,⟨⟨⟨Z141,Z5808,Z141,Z141⟩,Z1706,Z2757,(R Z4178 u84 84)⟩,⟨⟨(R u76 Z526 76),Z7033,(R u76 Z526 76),(R u76 Z526 76)⟩,(R u7 Z1997 7),(R u121 Z2961 121),Z4683⟩,⟨⟨(R u82 Z897 82),(R (R Z7750 u28 28) u92 92),(R u82 Z897 82),(R u82 Z897 82)⟩,Z2310,Z3427,(R Z5047 u78 78)⟩,⟨Z1182,Z2506,Z3782,Z5293⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),Z5845,(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,(R u100 Z1846 100),(R u63 Z2827 63),Z4246⟩,⟨⟨Z654,Z7339,Z654,Z654⟩,(R u100 Z2073 100),(R u121 Z3048 121),(R (R (R Z4911 u78 78) u84 84) u106 106)⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z7824,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,Z2348,Z3527,(R (R Z5151 u84 84) u106 106)⟩,⟨Z1358,(R (R Z2581 u52 52) u54 54),Z3828,(R Z5469 u106 106)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z6445,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u100 Z1865 100),(R Z2873 u127 127),(R Z4575 u106 106)⟩,⟨⟨(R u7 Z725 7),Z7474,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z2162 u10 10),(R u126 Z3201 126),(R Z4959 u78 78)⟩,⟨Z1090,(R u63 Z2407 63),Z3645,(R Z5180 u84 84)⟩,⟨(R u63 Z1571 63),Z2645,Z3876,(R Z5755 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z5784 u106 106),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,(R u1 Z1663 1),(R u100 Z2704 100),(R Z4114 u78 78)⟩,⟨⟨(R u71 Z366 71),(R (R Z6961 u28 28) u92 92),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R u38 Z1945 38) u54 54),Z2927,Z4651⟩,⟨⟨(R u76 Z802 76),(R (R Z7690 u28 28) u92 92),(R u76 Z802 76),(R u76 Z802 76)⟩,Z2248,Z3353,(R Z5032 u78 78)⟩,⟨(R u7 Z1146 7),(R Z2477 u64 64),Z3750,Z5277⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z5821,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R (R (R Z1763 u66 66) u102 102) u106 106),(R Z2767 u125 125),(R Z4183 u84 84)⟩,⟨⟨(R u76 (R u74 Z574 74) 76),(R (R Z7249 u28 28) u92 92),(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,(R u71 Z2016 71),(R u62 (R u57 Z2971 57) 62),Z4695⟩,⟨⟨Z917,(R (R (R Z7757 u28 28) u52 52) u92 92),Z917,Z917⟩,(R Z2320 u61 61),Z3452,(R Z5052 u78 78)⟩,⟨Z1201,(R u57 Z2518 57),Z3787,Z5298⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5854,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u100 Z1850 100),(R u63 Z2834 63),Z4342⟩,⟨⟨(R Z677 u10 10),(R (R Z7356 u28 28) u92 92),(R Z677 u10 10),(R Z677 u10 10)⟩,(R Z2080 u102 102),Z3071,(R (R Z4915 u78 78) u84 84)⟩,⟨⟨(R Z1047 u29 29),Z7845,(R Z1047 u29 29),(R Z1047 u29 29)⟩,(R u62 Z2358 62),Z3534,(R Z5158 u84 84)⟩,⟨(R (R Z1388 u89 89) u92 92),(R u82 Z2602 82),Z3854,Z5479⟩⟩,⟨⟨⟨Z334,(R (R Z6808 u28 28) u92 92),Z334,Z334⟩,(R u100 Z1869 100),(R Z2877 u127 127),(R Z4584 u106 106)⟩,⟨⟨(R u71 Z742 71),(R (R Z7578 u28 28) u92 92),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2207,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4964 u78 78)⟩,⟨(R (R Z1101 u18 18) u54 54),(R u63 Z2418 63),Z3671,(R Z5188 u84 84)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z2651,Z3880,(R Z5762 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5797,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u65 Z1692 65),Z2719,(R Z4130 u84 84)⟩,⟨⟨(R u71 Z370 71),(R (R Z6994 u28 28) u92 92),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1981 7),(R u57 Z2935 57),Z4662⟩,⟨⟨(R u1 Z823 1),(R (R (R Z7695 u28 28) u52 52) u92 92),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u100 Z2276 100),Z3375,(R Z5037 u78 78)⟩,⟨(R u71 Z1163 71),Z2485,Z3759,Z5281⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5826,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1790 u36 36),(R u126 Z2800 126),Z4223⟩,⟨⟨(R u76 (R u74 Z585 74) 76),(R (R Z7254 u28 28) u92 92),(R u76 (R u74 Z585 74) 76),(R u76 (R u74 Z585 74) 76)⟩,(R u71 Z2022 71),(R u57 Z3021 57),Z4704⟩,⟨⟨Z961,(R (R (R Z7768 u28 28) u52 52) u92 92),Z961,Z961⟩,Z2330,Z3471,(R Z5066 u84 84)⟩,⟨(R u96 Z1210 96),(R u121 Z2541 121),Z3805,Z5303⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5860,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u100 Z1855 100),Z2852,(R Z4554 u106 106)⟩,⟨⟨(R u7 Z710 7),Z7391,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u57 Z2095 57),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4919 u78 78) u84 84)⟩,⟨(R u93 Z1058 93),(R u62 (R u38 Z2365 38) 62),Z3572,(R Z5163 u84 84)⟩,⟨(R Z1393 u89 89),Z2632,Z3861,Z5489⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z6845 u28 28) u92 92),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1897,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4599⟩,⟨⟨(R u71 Z749 71),(R (R Z7591 u28 28) u92 92),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2228,(R u126 Z3302 126),(R (R Z5015 u78 78) u106 106)⟩,⟨(R u82 Z1109 82),Z2432,Z3689,Z5215⟩,⟨(R u93 Z1590 93),Z2660,Z3884,(R Z5769 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5775 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u96 Z1652 96),Z2665,(R (R Z4051 u78 78) u84 84)⟩,⟨⟨(R u7 Z343 7),Z6926,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1921 u102 102),Z2914,Z4616⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z7596 u28 28) u92 92),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,Z2237,Z3324,(R Z5022 u78 78)⟩,⟨Z1129,(R Z2453 u127 127),Z3710,(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5804,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u65 Z1701 65),(R (R Z2744 u54 54) u61 61),(R Z4167 u84 84)⟩,⟨⟨(R Z515 u12 12),Z7027,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u7 Z1992 7),(R u57 Z2947 57),Z4679⟩,⟨⟨(R u65 Z853 65),(R (R Z7737 u28 28) u92 92),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u76 Z2287 76),Z3390,(R Z5043 u78 78)⟩,⟨(R u71 Z1172 71),Z2503,Z3776,Z5288⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5839,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u100 Z1799 100),(R u126 Z2816 126),Z4239⟩,⟨⟨(R Z623 u29 29),(R (R Z7322 u28 28) u92 92),(R Z623 u29 29),(R Z623 u29 29)⟩,(R Z2055 u36 36),(R u57 Z3033 57),Z4722⟩,⟨⟨Z976,Z7811,Z976,Z976⟩,(R Z2342 u125 125),Z3517,(R Z5100 u84 84)⟩,⟨(R u96 Z1228 96),(R u121 Z2550 121),Z3823,Z5310⟩⟩,⟨⟨⟨(R u71 Z326 71),Z6405,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u100 Z1860 100),Z2863,(R Z4567 u106 106)⟩,⟨⟨(R u7 Z720 7),Z7462,(R u7 Z720 7),(R u7 Z720 7)⟩,Z2157,(R (R Z3123 u92 92) u122 122),(R Z4932 u78 78)⟩,⟨Z1078,Z2401,Z3620,(R Z5176 u84 84)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2642,Z3873,Z5501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5780 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 (R Z1656 u94 94) 96),(R u100 Z2698 100),(R Z4100 u78 78)⟩,⟨⟨(R u71 Z363 71),Z6940,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u38 Z1931 38),Z2924,Z4643⟩,⟨⟨(R u96 (R u76 Z790 76) 96),Z7668,(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,Z2242,Z3337,(R Z5027 u78 78)⟩,⟨(R u7 Z1141 7),Z2463,Z3737,(R Z5273 u106 106)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5809,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1712,Z2761,(R Z4180 u84 84)⟩,⟨⟨(R u76 Z529 76),(R (R Z7178 u28 28) u92 92),(R u76 Z529 76),(R u76 Z529 76)⟩,(R u71 Z2007 71),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z4684⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z7751 u28 28) u92 92),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,(R Z2316 u61 61),Z3430,(R Z5048 u78 78)⟩,⟨Z1189,Z2507,Z3783,Z5294⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),Z5847,(R (R (R Z295 u66 66) u78 78) u102 102),(R (R (R Z295 u66 66) u78 78) u102 102)⟩,(R u100 Z1847 100),(R u63 Z2830 63),Z4247⟩,⟨⟨Z660,Z7346,Z660,Z660⟩,(R u100 Z2074 100),(R u121 Z3058 121),(R (R Z4912 u78 78) u84 84)⟩,⟨⟨Z1023,Z7826,Z1023,Z1023⟩,(R u62 Z2351 62),Z3528,(R (R Z5152 u84 84) u106 106)⟩,⟨(R Z1363 u28 28),(R (R (R Z2582 u18 18) u52 52) u54 54),Z3829,(R Z5471 u106 106)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z6565 u28 28) u92 92),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u100 Z1866 100),Z2874,(R Z4576 u106 106)⟩,⟨⟨(R u71 Z733 71),Z7480,(R u71 Z733 71),(R u71 Z733 71)⟩,Z2189,(R u126 Z3202 126),(R Z4960 u78 78)⟩,⟨(R (R Z1098 u18 18) u54 54),(R u63 Z2409 63),Z3647,(R Z5181 u84 84)⟩,⟨(R u63 Z1572 63),Z2646,Z3877,(R Z5756 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5786 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z1669 1),(R u100 Z2706 100),(R Z4115 u78 78)⟩,⟨⟨(R u71 Z367 71),Z6975,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R u38 Z1948 38) u54 54),Z2928,Z4654⟩,⟨⟨(R u96 (R u76 Z803 76) 96),(R (R Z7692 u28 28) u92 92),(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,Z2254,Z3355,(R Z5033 u78 78)⟩,⟨(R u7 Z1149 7),(R Z2480 u64 64),Z3753,Z5278⟩⟩,⟨⟨⟨Z194,Z5823,Z194,Z194⟩,Z1765,(R Z2769 u125 125),(R Z4214 u106 106)⟩,⟨⟨(R u76 (R u74 Z576 74) 76),(R (R Z7250 u28 28) u92 92),(R u76 (R u74 Z576 74) 76),(R u76 (R u74 Z576 74) 76)⟩,(R u71 Z2018 71),Z3018,Z4699⟩,⟨⟨Z926,(R (R (R Z7761 u28 28) u52 52) u92 92),Z926,Z926⟩,(R Z2321 u61 61),Z3456,(R Z5054 u78 78)⟩,⟨(R Z1203 u32 32),(R u57 Z2521 57),Z3789,Z5299⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5855,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u100 Z1851 100),(R u63 Z2836 63),Z4347⟩,⟨⟨(R Z678 u10 10),(R (R Z7359 u28 28) u92 92),(R Z678 u10 10),(R Z678 u10 10)⟩,Z2083,(R (R Z3092 u52 52) u64 64),(R (R Z4916 u78 78) u84 84)⟩,⟨⟨(R u93 Z1051 93),Z7847,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u62 Z2360 62),Z3545,(R Z5159 u84 84)⟩,⟨(R (R Z1389 u89 89) u92 92),(R u82 Z2605 82),Z3858,Z5482⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z6841 u28 28) u92 92),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u100 Z1870 100),Z2878,Z4594⟩,⟨⟨(R u71 Z745 71),(R (R Z7588 u28 28) u92 92),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2221,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5012 u78 78) u106 106)⟩,⟨(R (R Z1102 u18 18) u54 54),Z2423,Z3672,(R Z5190 u84 84)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z2656,Z3881,(R Z5764 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5798,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u65 Z1694 65),Z2735,(R (R Z4150 u84 84) u106 106)⟩,⟨⟨Z386,(R (R Z6998 u28 28) u92 92),Z386,Z386⟩,(R u7 Z1984 7),(R u57 Z2939 57),Z4666⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z7713,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,(R u100 (R u76 Z2277 76) 100),Z3382,(R Z5038 u78 78)⟩,⟨(R u71 Z1165 71),Z2487,Z3760,Z5282⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5830,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u100 Z1792 100),(R u126 Z2803 126),Z4226⟩,⟨⟨(R u76 (R u74 Z587 74) 76),Z7272,(R u76 (R u74 Z587 74) 76),(R u76 (R u74 Z587 74) 76)⟩,(R u71 Z2023 71),(R u57 Z3022 57),Z4711⟩,⟨⟨(R Z964 u84 84),Z7798,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2332,Z3472,(R Z5067 u84 84)⟩,⟨Z1212,(R u121 Z2542 121),Z3806,Z5304⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5864,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u100 Z1856 100),Z2854,(R Z4556 u106 106)⟩,⟨⟨(R u7 Z713 7),(R (R Z7413 u28 28) u92 92),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u121 Z2121 121),(R Z3118 u122 122),(R (R Z4927 u78 78) u106 106)⟩,⟨(R u93 Z1060 93),(R u62 Z2367 62),Z3575,(R Z5166 u84 84)⟩,⟨(R u93 Z1487 93),(R Z2634 u52 52),Z3862,Z5491⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R (R Z6846 u28 28) u52 52) u92 92),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1911,(R (R Z2902 u54 54) u64 64),Z4600⟩,⟨⟨(R u71 Z751 71),(R (R Z7592 u28 28) u92 92),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2232,(R u126 (R u96 Z3303 96) 126),(R (R Z5016 u78 78) u106 106)⟩,⟨(R u82 Z1114 82),Z2434,Z3691,Z5216⟩,⟨(R u93 Z1591 93),Z2661,Z3885,(R Z5770 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16480 ok16480)
