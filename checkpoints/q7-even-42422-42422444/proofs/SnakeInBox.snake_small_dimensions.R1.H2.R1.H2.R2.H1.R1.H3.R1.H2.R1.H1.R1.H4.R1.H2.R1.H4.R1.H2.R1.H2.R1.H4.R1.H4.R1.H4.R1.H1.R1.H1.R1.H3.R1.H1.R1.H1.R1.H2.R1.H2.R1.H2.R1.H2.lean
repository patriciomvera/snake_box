import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s39318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 57349) (lf 57349)) (node (lf 35736342749213) (lf 1053958870366240852) (lf 35736342749213) (lf 35736342749213)) (node (lf 1531963) (lf 9150639002936354357302) (lf 1531963) (lf 1531963)) (node (lf 122610379350171) (lf 134706147213416) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1155211) (lf 3350935) (lf 1155211) (lf 1155211)) (node (lf 8412526040113556504708) (lf 1117019159478976523) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8338874188302428700867) (lf 9150621005030519259220) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913024035) (lf 7969660049559096819724) (lf 6913024035) (lf 6913024035))) (node (node (lf 1812127763) (lf 864785695515344940) (lf 1812127763) (lf 1812127763)) (node (lf 130303739125925) (lf 819749695953223724) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832722061) (lf 134703462531080) (lf 14832722061) (lf 14832722061)) (node (lf 58830449360938) (lf 972878684648833046) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 50029859676187) (lf 1053942377423388726) (lf 50029859676187) (lf 50029859676187)) (node (lf 3959840787) (lf 1035926877187522612) (lf 3959840787) (lf 3959840787)) (node (lf 5839151123) (lf 1103490771363348516) (lf 5839151123) (lf 5839151123)) (node (lf 974947) (lf 909820590197129258) (lf 974947) (lf 974947)))) (node (node (node (lf 1597573) (lf 3244303) (lf 1597573) (lf 1597573)) (node (lf 10805813393) (lf 126450683002891) (lf 10805813393) (lf 10805813393)) (node (lf 12685107373) (lf 9150566947541339553850) (lf 12685107373) (lf 12685107373)) (node (lf 15101304989) (lf 747682203089190920) (lf 15101304989) (lf 15101304989))) (node (node (lf 10537246853) (lf 3178833) (lf 10537246853) (lf 10537246853)) (node (lf 8486322024707295297670) (lf 9150359765465805717532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613957) (lf 1080989262411497558) (lf 1613957) (lf 1613957)) (node (lf 55531981545509) (lf 8191093036038052151308) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 46732801187861) (lf 1116987273641295883) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 1008900880974135340) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 1103490769752735756) (lf 5436465227) (lf 5436465227)) (node (lf 16175177957) (lf 765696603209416730) (lf 16175177957) (lf 16175177957))) (node (node (lf 8043492070650799079562) (lf 1026922976333217803) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3557064724) (lf 9150611980239078457396) (lf 3557064724) (lf 3557064724)) (node (lf 46734747664404) (lf 1103478677137915946) (lf 46734747664404) (lf 46734747664404)) (node (lf 1728691) (lf 972886377069330494) (lf 1728691) (lf 1728691)))) (node (node (node (lf 4630585349) (lf 3195163) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 1080983766665396314) (lf 11208532131) (lf 11208532131)) (node (lf 96111964126363120197550110) (lf 1026926274868330560) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321423) (lf 936839987327189000) (lf 15101321423) (lf 15101321423))) (node (node (lf 1302667) (lf 3260783) (lf 1302667) (lf 1302667)) (node (lf 58827831894059) (lf 9150449837458353291292) (lf 58827831894059) (lf 58827831894059)) (node (lf 15503843527) (lf 9150621008329054142554) (lf 15503843527) (lf 15503843527)) (node (lf 61029942616103) (lf 909804097522712588) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14295670933) (lf 1026919680147488820) (lf 14295670933) (lf 14295670933)) (node (lf 35737416622125) (lf 8855473077860397006892) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714443) (lf 1103472078725873686) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090855) (lf 828753601907441700) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 103914386186381) (lf 981890277923356683) (lf 103914386186381) (lf 103914386186381)) (node (lf 65424633159703) (lf 8855301946572114755638) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 1103512762401538096) (lf 47834326425623) (lf 47834326425623)) (lf 2023655))) (node (node (node (lf 188423) (lf 3309863) (lf 188423) (lf 188423)) (node (lf 10773348923200854310916) (lf 1035953265466703883) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1597507) (lf 1080980466318360660) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 111055640969224) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 3288473609) (lf 85770967367708) (lf 3288473609) (lf 3288473609)) (node (lf 8633913991695816810634) (lf 8412724189696705167388) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12175328513094792527882) (lf 9150666049822886068324) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1108016365720617126) (lf 8781370836397368541204) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 12416376981) (lf 837769595577647158) (lf 12416376981) (lf 12416376981)) (node (lf 16174686381) (lf 7822284277342989189172) (lf 16174686381) (lf 16174686381)) (node (lf 1843409) (lf 134700510019610) (lf 1843409) (lf 1843409)) (node (lf 1974385) (lf 999900283486847014) (lf 1974385) (lf 1974385))) (node (node (lf 2214846487) (lf 116557292945492) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297269) (lf 8412697182392592056374) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711885013) (lf 134703328591940) (lf 16711885013) (lf 16711885013)) (lf 1941725)))) (node (node (node (node (lf 548869) (lf 3227913) (lf 548869) (lf 548869)) (node (lf 53330676293661) (lf 1117009264881107028) (lf 53330676293661) (lf 53330676293661)) (node (lf 34088820293658) (lf 8043735281518988918842) (lf 34088820293658) (lf 34088820293658)) (node (lf 122610245001371) (lf 738667307118723080) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1155085) (lf 3342661) (lf 1155085) (lf 1155085)) (node (lf 10846928735012479320070) (lf 1117021358502264843) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1459212463387459588) (lf 1008926169741606998) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15772459235) (lf 6272586616372495335436) (lf 15772459235) (lf 15772459235))) (node (node (lf 12013707411) (lf 954857688331354156) (lf 12013707411) (lf 12013707411)) (node (lf 103915728511117) (lf 8855256905078282829868) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027366541) (lf 16442523656) (lf 14027366541) (lf 14027366541)) (node (lf 131407411962027) (lf 720660606935629850) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 85232590957989897410068490) (lf 1080963975456096310) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12148170899) (lf 8412697181293080428596) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 134701181108260) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 909823886718648368) (lf 811059) (lf 811059)))) (node (node (node (lf 1597575) (lf 3178773) (lf 1597575) (lf 1597575)) (node (lf 123705863938193) (lf 131950724382806) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953559197) (lf 9150611983537613340730) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 891797393312530440) (lf 1826911) (lf 1826911))) (node (node (lf 253969) (lf 3178841) (lf 253969) (lf 253969)) (node (lf 12416589989) (lf 9150395794262824747036) (lf 12416589989) (lf 12416589989)) (node (lf 15369674949) (lf 1117019159478976598) (lf 15369674949) (lf 15369674949)) (node (lf 55531914428452) (lf 6494019602851450667020) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 10182981059645083369476) (lf 819754097556504628) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7449468971) (lf 1116987273641639980) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 1103512759985618956) (lf 5302214727) (lf 5302214727)) (node (lf 15906676909) (lf 792718200973688858) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143888236565) (lf 1080966172666970123) (lf 18143888236565) (lf 18143888236565)) (node (lf 9002857885867424759972) (lf 8855491096656953032756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 1103492970789290026) (lf 121510330671253) (lf 121510330671253)) (lf 2007253))) (node (node (node (lf 2483200005) (lf 3326235) (lf 2483200005) (lf 2483200005)) (node (lf 11476983971) (lf 1117012563684425818) (lf 11476983971) (lf 11476983971)) (node (lf 1581121) (lf 8412697187890150195264) (lf 1581121) (lf 1581121)) (node (lf 1008928926708908190) (lf 792726996127137800) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (node (lf 90068884532267569981440010) (lf 8486457122796149047324) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564335815) (lf 8634103170363527299168) (lf 14564335815) (lf 14564335815)) (node (lf 4353927054535982596134) (lf 693635710636474388) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 117110136283269) (lf 1035926879670681652) (lf 117110136283269) (lf 117110136283269)) (node (lf 62125695672337) (lf 6863008549512073887796) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092566125297862) (lf 134702523662358) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194343) (lf 972878685588357156) (lf 16175194343) (lf 16175194343))) (node (node (lf 121506840682645) (lf 1026926277485690944) (lf 121506840682645) (lf 121506840682645)) (node (lf 101717107957927) (lf 8265096208204882935862) (lf 101717107957927) (lf 101717107957927)) (node (lf 4353854988144777773078) (lf 134703731900490) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 66528440295513))) (node (node (node (lf 1368199) (lf 3244331) (lf 1368199) (lf 1368199)) (node (lf 99517413499043) (lf 1080989262411497483) (lf 99517413499043) (lf 99517413499043)) (node (lf 5033746499) (lf 8855419056655101018196) (lf 5033746499) (lf 5033746499)) (node (lf 123709890896033) (lf 5682263784414951669772) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 5436219409) (lf 1026906486276390940) (lf 5436219409) (lf 5436219409)) (node (lf 26941055131685) (lf 8486529180390187106332) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772278987) (lf 134699569741832) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642343) (lf 7453277320681902964756) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14564139159) (lf 954863185889493046) (lf 14564139159) (lf 14564139159)) (node (lf 12953460881) (lf 8855301945472603127860) (lf 12953460881) (lf 12953460881)) (node (lf 15101206673) (lf 134702523744288) (lf 15101206673) (lf 15101206673)) (node (lf 62129454063665) (lf 7969885243834116915238) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 4228112411) (lf 1008922871206674439) (lf 4228112411) (lf 4228112411)) (node (lf 1515703) (lf 8412724203990356328502) (lf 1515703) (lf 1515703)) (node (lf 1843417) (lf 134703462809670) (lf 1843417) (lf 1843417)) (lf 16577847519)))) (node (node (node (node (lf 286739) (lf 3178765) (lf 286739) (lf 286739)) (node (lf 87046201075363972919820304) (lf 119856096297046) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 102816351084699) (lf 9150539925943575281722) (lf 102816351084699) (lf 102816351084699)) (node (lf 990912328639266970) (lf 101164465094664) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 9887580933094851559428) (lf 3260743) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11745419427) (lf 1117024657037197323) (lf 11745419427) (lf 11745419427)) (node (lf 1614019) (lf 1117012562409111638) (lf 1614019) (lf 1614019)) (node (lf 15504007363) (lf 7674539165976971395084) (lf 15504007363) (lf 15504007363))) (node (node (lf 14161207443) (lf 1026915279751708683) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488486564) (lf 954857684774584364) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906414733) (lf 1103466580496564236) (lf 15906414733) (lf 15906414733)) (node (lf 1071986469458690218) (lf 828752501724708890) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 102814874558611) (lf 864793392096739386) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824099) (lf 8412724202890844700724) (lf 12550824099) (lf 12550824099)) (node (lf 981901281160872082) (lf 134702523793446) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007267) (lf 111063023042622) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1335443) (lf 3326229) (lf 1335443) (lf 1335443)) (node (lf 15101075617) (lf 136348770959446) (lf 15101075617) (lf 15101075617)) (node (lf 7084401006900703232156) (lf 9150666026733141884986) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690001951) (lf 792723697592205320) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 647199) (lf 3211615) (lf 647199) (lf 647199)) (node (lf 12349391012) (lf 8264961085922410414108) (lf 12349391012) (lf 12349391012)) (node (lf 56630687883331) (lf 8412724223781565628506) (lf 56630687883331) (lf 56630687883331)) (node (lf 1099008066820260036) (lf 765688909446594572) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 99516339626131) (lf 864790093830291508) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 8855419034664868462636) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 1103475377126588436) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929871) (lf 891797393312825370) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 17594132414484) (lf 1116994970222805003) (lf 17594132414484) (lf 17594132414484)) (node (lf 9002857885867424645268) (lf 837769592020877366) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 134702523875376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121147479))) (node (node (node (lf 11074117765) (lf 3277089) (lf 11074117765) (lf 11074117765)) (node (lf 15235113123) (lf 1035951068658057312) (lf 15235113123) (lf 15235113123)) (node (lf 35738289045536) (lf 9150611986836148224064) (lf 35738289045536) (lf 35738289045536)) (node (lf 53332689952801) (lf 1071950177184858120) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695919) (lf 9328836615) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 1026906483659030556) (lf 129204227498147) (lf 129204227498147)) (node (lf 13960265924) (lf 8855473106447699329120) (lf 13960265924) (lf 13960265924)) (node (lf 135805726941383) (lf 8781343814799604269076) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10256632915856606773254) (lf 1080962875676033076) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11216124835161333678096) (lf 8412535051706494795828) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1513271052884099088) (lf 1103496267982045206) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194287) (lf 828759099599880230) (lf 16175194287) (lf 16175194287))) (node (node (lf 6936696433977169445004) (lf 1053947874981527616) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1107986675685277862) (lf 8855392018564662329398) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 66526426882133) (lf 134706147819630) (lf 66526426882133) (lf 66526426882133)) (lf 8121024600))) (node (node (node (lf 1188959098322862084) (lf 3211569) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11611185285) (lf 1117018059967332363) (lf 11611185285) (lf 11611185285)) (node (lf 13624713411) (lf 8634085149367948017748) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976446263456) (lf 6272559594774731063308) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11879587985) (lf 1080949681804935196) (lf 11879587985) (lf 11879587985)) (node (lf 26391299309604) (lf 8855473069064303984668) (lf 26391299309604) (lf 26391299309604)) (node (lf 129207314800843) (lf 134700912082952) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621361844068098150) (lf 828747003898052630) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 14564139169) (lf 981884783653765174) (lf 14564139169) (lf 14564139169)) (node (lf 8855301943827497320592) (lf 8412670159695316156468) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16174948497) (lf 1103500666699710496) (lf 16174948497) (lf 16174948497)) (node (lf 62129386946608) (lf 792726999885283370) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 6375858207) (lf 1026937269984591879) (lf 6375858207) (lf 6375858207)) (node (lf 12953526453) (lf 8486529194683838267446) (lf 12953526453) (lf 12953526453)) (node (lf 52232909840411) (lf 134703731245130) (lf 52232909840411) (lf 52232909840411)) (lf 1949918)))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 1106053) (lf 1106053)) (node (lf 123705863954589) (lf 125353386082390) (lf 123705863954589) (lf 123705863954589)) (node (lf 846779546229620890) (lf 1080966172667199546) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1810651) (lf 747680004065902600) (lf 1810651) (lf 1810651))) (node (node (lf 95118293082253) (lf 3195211) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503581351) (lf 8043555121041219354652) (lf 15503581351) (lf 15503581351)) (node (lf 15369543875) (lf 1080987063388209238) (lf 15369543875) (lf 15369543875)) (node (lf 8634112179769926238370) (lf 720652910354235404) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1220629) (lf 1053936880133685292) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488437388) (lf 8634031084182186917932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472298791052) (lf 1103475376589717516) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16175177963) (lf 828753601236353050) (lf 16175177963) (lf 16175177963))) (node (node (lf 120407194820755) (lf 102263910219834) (lf 120407194820755) (lf 120407194820755)) (node (lf 29140480991253) (lf 9150593965840568942644) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 1103500667102363686) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023635) (lf 1071965575314260038) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1089541) (lf 3277079) (lf 1089541) (lf 1089541)) (node (lf 2617548835) (lf 1026940571136852058) (lf 2617548835) (lf 2617548835)) (node (lf 35738356211759) (lf 8486457142587358347328) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913153249393488019486) (lf 792724797103849480) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1187975) (lf 3309929) (lf 1187975) (lf 1187975)) (node (lf 32438747504683) (lf 8855256896282189807644) (lf 32438747504683) (lf 32438747504683)) (node (lf 12027736550504854511622) (lf 8634103167064992415834) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1099008066820014244) (lf 936849886958714892) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 12147990677) (lf 98965375336500) (lf 12147990677) (lf 12147990677)) (node (lf 16040452267) (lf 8634085127377715462188) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 1103489670777962516) (lf 14966989007) (lf 14966989007)) (node (lf 13503521126143666995246) (lf 828755800662294560) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 88521223397525) (lf 954868683447631936) (lf 88521223397525) (lf 88521223397525)) (node (lf 30239992635415) (lf 8855274924974350483510) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232775721031) (lf 1103492971191943216) (lf 52232775721031) (lf 52232775721031)) (lf 7986667575))) (node (node (node (lf 13221798021) (lf 3162407) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275619) (lf 1117015860944044039) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115490054304) (lf 1008922871206690900) (lf 106115490054304) (lf 106115490054304)) (node (lf 53332622835744) (lf 108863999754248) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 2214731789) (lf 819740903148535836) (lf 2214731789) (lf 2214731789)) (node (lf 129205167055019) (lf 1116978477548617756) (lf 129205167055019) (lf 129205167055019)) (node (lf 1663051) (lf 9150666047623862812768) (lf 1663051) (lf 1663051)) (node (lf 1108016365720846534) (lf 7305631310497920057364) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 12282159251) (lf 1116991672695062580) (lf 12282159251) (lf 12282159251)) (node (lf 16174686383) (lf 9150404814656219037748) (lf 16174686383) (lf 16174686383)) (node (lf 15101206735) (lf 1103469879971020826) (lf 15101206735) (lf 15101206735)) (node (lf 16040943791) (lf 891813892429758502) (lf 16040943791) (lf 16040943791))) (node (node (lf 8117414155484147122316) (lf 1080969473014235200) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1107986125593821334) (lf 1035927976699150390) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1549304248486510676) (lf 134705073340478) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 1121531563521802424))) (node (node (node (lf 106507) (lf 3162431) (lf 106507) (lf 106507)) (node (lf 15369281669) (lf 1080990361923141643) (lf 15369281669) (lf 15369281669)) (node (lf 14161600707) (lf 8634103163766457532500) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 7231790286609372577804) (lf 7181475939) (lf 7181475939))) (node (node (lf 1204243) (lf 810742500255236140) (lf 1204243) (lf 1204243)) (node (lf 97318390292645) (lf 9150666010240467468316) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832771275) (lf 134701985955848) (lf 14832771275) (lf 14832771275)) (node (lf 58830516477995) (lf 792716001950433302) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 118759605059732) (lf 1026920779659116598) (lf 118759605059732) (lf 118759605059732)) (node (lf 3557187619) (lf 9150539922645040398388) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 1103478676735262756) (lf 6107603027) (lf 6107603027)) (node (lf 132507124990128) (lf 101166479114282) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10671579287) (lf 1035944471588290644) (lf 10671579287) (lf 10671579287)) (node (lf 1581241) (lf 8634112154473037873206) (lf 1581241) (lf 1581241)) (node (lf 51683154018330) (lf 1103503968992739416) (lf 51683154018330) (lf 51683154018330)) (lf 3195139))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 53330676293663) (lf 1080980467862077524) (lf 53330676293663) (lf 53330676293663)) (node (lf 34638576050203) (lf 9150666024534118629430) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733373595) (lf 666609712007053320) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1269899) (lf 3178821) (lf 1269899) (lf 1269899)) (node (lf 1368103) (lf 1117019160754192486) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 8855491114249139077204) (lf 1613893) (lf 1613893)) (node (lf 7181459523) (lf 8191020978444014092300) (lf 7181459523) (lf 7181459523))) (node (node (lf 5570224147) (lf 864785690750451723) (lf 5570224147) (lf 5570224147)) (node (lf 103915460059277) (lf 8043600165833586163756) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906463885) (lf 134703730999304) (lf 15906463885) (lf 15906463885)) (node (lf 131407546245323) (lf 972859989864153110) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 50031738724379) (lf 1053942377691824182) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282405043) (lf 1053941275965440052) (lf 12282405043) (lf 12282405043)) (node (lf 6107586627) (lf 1103492970386636836) (lf 6107586627) (lf 6107586627)) (node (lf 974931) (lf 972878686393663536) (lf 974931) (lf 974931)))) (node (node (node (lf 1138823) (lf 3260687) (lf 1138823) (lf 1138823)) (node (lf 12953329821) (lf 126453166162006) (lf 12953329821) (lf 12953329821)) (node (lf 12685107357) (lf 8412724206189379584058) (lf 12685107357) (lf 12685107357)) (node (lf 1810645) (lf 765696601867108360) (lf 1810645) (lf 1810645))) (node (node (lf 11610988677) (lf 3211601) (lf 11610988677) (lf 11610988677)) (node (lf 11879637157) (lf 810733700605444124) (lf 11879637157) (lf 11879637157)) (node (lf 15369674949) (lf 1117018059967332438) (lf 15369674949) (lf 15369674949)) (node (lf 57731139018789) (lf 738667311682322444) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 46732801122309) (lf 1116987274916986924) (lf 46732801122309) (lf 46732801122309)) (node (lf 7449485359) (lf 1026915279752052780) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 1103492968776024076) (lf 5436465223) (lf 5436465223)) (node (lf 1974509) (lf 7305676349792728727578) (lf 1974509) (lf 1974509))) (node (node (lf 8043618172539944263818) (lf 1026922978950807610) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103915996995749) (lf 8634112153373526245428) (lf 103915996995749) (lf 103915996995749)) (node (lf 48384216432660) (lf 134702523826218) (lf 48384216432660) (lf 48384216432660)) (node (lf 1108019663920054450) (lf 8781623070961850581072) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 1409392645) (lf 3244315) (lf 1409392645) (lf 1409392645)) (node (lf 11476967587) (lf 1117012562409111559) (lf 11476967587) (lf 11476967587)) (node (lf 11732417495893935505438) (lf 1035933474257289280) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321375) (lf 972868784883023880) (lf 15101321375) (lf 15101321375))) (node (node (lf 1433739) (lf 3285391) (lf 1433739) (lf 1433739)) (node (lf 58827831861283) (lf 954848888681562140) (lf 58827831861283) (lf 58827831861283)) (node (lf 1035941177349128326) (lf 9150639022727563657306) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273252903) (lf 5903633724897170210836) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 99516339626117) (lf 1026919677798285323) (lf 99516339626117) (lf 99516339626117)) (node (lf 62126769446959) (lf 9150620983040286703660) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972615) (lf 1103473178237517846) (lf 14966972615) (lf 14966972615)) (node (lf 16175194347) (lf 7305676355290286866468) (lf 16175194347) (lf 16175194347))) (node (node (lf 121506572230797) (lf 1008911876090232843) (lf 121506572230797) (lf 121506572230797)) (node (lf 531458844581576742) (lf 9150449851752004452406) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 65427317907527) (lf 16443179070) (lf 65427317907527) (lf 65427317907527)) (lf 2023607))) (node (node (node (lf 319495) (lf 3326247) (lf 319495) (lf 319495)) (node (lf 11611185315) (lf 1035953267949748324) (lf 11611185315) (lf 11611185315)) (node (lf 4765294659) (lf 1117009263874195540) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 909835981346619400) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 5435957257) (lf 85771235803164) (lf 5435957257) (lf 5435957257)) (node (lf 8633913990596238000266) (lf 8486511165991677591580) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291233317385788735498) (lf 9150639029324633423974) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870067985174806694) (lf 828753600833699860) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14563860629) (lf 864791193073483830) (lf 14563860629) (lf 14563860629)) (node (lf 106114751766673) (lf 8265006135112823734324) (lf 106114751766673) (lf 106114751766673)) (node (lf 1974481) (lf 1103472079396962336) (lf 1974481) (lf 1974481)) (node (lf 62129856913489) (lf 101166210678822) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 4228128799) (lf 116554004594699) (lf 4228128799) (lf 4228128799)) (node (lf 12953526455) (lf 8486484158687564480566) (lf 12953526455) (lf 12953526455)) (node (lf 1777877) (lf 1103512763743715396) (lf 1777877) (lf 1777877)) (lf 1941693)))) (node (node (node (node (lf 155659) (lf 3260681) (lf 155659) (lf 155659)) (node (lf 53330676293649) (lf 1117009263874179083) (lf 53330676293649) (lf 53330676293649)) (node (lf 32438948806682) (lf 8265096210403906191418) (lf 32438948806682) (lf 32438948806682)) (node (lf 999920078253867210) (lf 747674506507681800) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 24740957921293) (lf 3162439) (lf 24740957921293) (lf 24740957921293)) (node (lf 10847144907794593103878) (lf 1117021359777448042) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1459221259480481796) (lf 1026940568519524438) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15369789635) (lf 828747003226963980) (lf 15369789635) (lf 15369789635))) (node (node (lf 14161191059) (lf 94567328825388) (lf 14161191059) (lf 14161191059)) (node (lf 103915460010125) (lf 9150404810258172526636) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832771213) (lf 134706147213320) (lf 14832771213) (lf 14832771213)) (node (lf 131407411765419) (lf 7453205266386399789082) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 87421711769747) (lf 1116992772206690358) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550856883) (lf 8486484157588052852788) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 1103512761596231716) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 7969930285327948841008) (lf 679987) (lf 679987)))) (node (node (node (lf 1204363) (lf 3195157) (lf 1204363) (lf 1204363)) (node (lf 123708011454621) (lf 136347495612423) (lf 123708011454621) (lf 123708011454621)) (node (lf 12685058221) (lf 8855473085556978401338) (lf 12685058221) (lf 12685058221)) (node (lf 53332690034775) (lf 747685501624123400) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 385041) (lf 3277145) (lf 385041) (lf 385041)) (node (lf 101166882275492) (lf 6863008536317934354460) (lf 101166882275492) (lf 101166882275492)) (node (lf 14295801989) (lf 1080992560946430038) (lf 14295801989) (lf 14295801989)) (node (lf 57181383196708) (lf 828755799320117260) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 10537312403) (lf 837768490630152203) (lf 10537312403) (lf 10537312403)) (node (lf 4228243495) (lf 8265123224305089069100) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 1103464382010146836) (lf 6375989323) (lf 6375989323)) (node (lf 1941677) (lf 7453277323980437848090) (lf 1941677) (lf 1941677))) (node (node (lf 18143888236557) (lf 1080966174479351866) (lf 18143888236557) (lf 18143888236557)) (node (lf 9002857885867424759956) (lf 9150639001836842729524) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 1103496269324222506) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2007221))) (node (node (node (lf 4630683653) (lf 3178785) (lf 4630683653) (lf 4630683653)) (node (lf 12013854883) (lf 1026943869403299936) (lf 12013854883) (lf 12013854883)) (node (lf 35738356162593) (lf 9150566950839874437184) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 101166478606344) (lf 1843297) (lf 1843297))) (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 8855392004271011168284) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564335813) (lf 8855464099248444571744) (lf 14564335813) (lf 14564335813)) (node (lf 131407143526599) (lf 7453178241490100633620) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7822230220957683957892) (lf 1053941277911760948) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446929) (lf 7822239241346715402292) (lf 62126769446929) (lf 62126769446929)) (node (lf 1712209) (lf 134700241240086) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 101166076461092) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 103914654638221) (lf 1035933476472012864) (lf 103914654638221) (lf 103914654638221)) (node (lf 101717107859607) (lf 8412670160794827784246) (lf 101717107859607) (lf 101717107859607)) (node (lf 4353827965996922093590) (lf 134704134553680) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 66528373178456))) (node (node (node (lf 1630343) (lf 3260715) (lf 1630343) (lf 1630343)) (node (lf 125905692565667) (lf 1080989264223535204) (lf 125905692565667) (lf 125905692565667)) (node (lf 5570650179) (lf 9150566961834990714964) (lf 5570650179) (lf 5570650179)) (node (lf 1013431976714764496) (lf 5903624713299868942348) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10805715085) (lf 1035913683047514123) (lf 10805715085) (lf 10805715085)) (node (lf 26941055131661) (lf 8634103132980131954716) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 134700106678280) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642341) (lf 8781442893991406600212) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12416458901) (lf 100064618528822) (lf 12416458901) (lf 12416458901)) (node (lf 16174817457) (lf 9150449850652492824628) (lf 16174817457) (lf 16174817457)) (node (lf 16174948497) (lf 134700912328736) (lf 16174948497) (lf 16174948497)) (node (lf 62129789796432) (lf 792726997066711082) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 6375596059) (lf 1008922873824018516) (lf 6375596059) (lf 6375596059)) (node (lf 16711622839) (lf 8486511180285328752694) (lf 16711622839) (lf 16711622839)) (node (lf 16711950553) (lf 1103512763877933126) (lf 16711950553) (lf 16711950553)) (lf 16510730462)))) (node (node (node (node (lf 548883) (lf 3195149) (lf 548883) (lf 548883)) (node (lf 10625756967207516225552) (lf 123154362794070) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 103366643826858) (lf 1008908577555529786) (lf 103366643826858) (lf 103366643826858)) (node (lf 999919527894007962) (lf 76969974792200) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 9887652990688889487364) (lf 3293511) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282290339) (lf 1117024658312331376) (lf 12282290339) (lf 12282290339)) (node (lf 14295802051) (lf 1026943867054456918) (lf 14295802051) (lf 14295802051)) (node (lf 15504007331) (lf 7969687071156861091852) (lf 15504007331) (lf 15504007331))) (node (node (lf 12013756563) (lf 1026915282369413164) (lf 12013756563) (lf 12013756563)) (node (lf 8707655931444491223180) (lf 8043735273822407524396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062970472298791108) (lf 1103469879031496716) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1071986469458493610) (lf 7453223280784909303834) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 120407060603027) (lf 864793387331960843) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550824083) (lf 8486511179185817124916) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 134701314981926) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 12348883006) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597587) (lf 3162391) (lf 1597587) (lf 1597587)) (node (lf 123708011454609) (lf 1008926169741606923) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738356244535) (lf 954868679890862144) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909938767) (lf 90164114522120) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 647215) (lf 3277151) (lf 647215) (lf 647215)) (node (lf 12349472934) (lf 8412535038512355262492) (lf 12349472934) (lf 12349472934)) (node (lf 56630687948871) (lf 8855446081551400173658) (lf 56630687948871) (lf 56630687948871)) (node (lf 1099008066820260004) (lf 792710504392294412) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 117108525670547) (lf 954862086109429812) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 9150566939844758159404) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 1103478675661520916) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929839) (lf 909811792090742810) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 17594132414476) (lf 1116994971498381370) (lf 17594132414476) (lf 17594132414476)) (node (lf 1499191) (lf 8043618185729653817398) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 134701986070576) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 8121147447))) (node (node (node (lf 13221601413) (lf 3195173) (lf 13221601413) (lf 13221601413)) (node (lf 8338730055520019054755) (lf 1035951066443415563) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362469408) (lf 9150620994035402981440) (lf 4362469408) (lf 4362469408)) (node (lf 53332287299617) (lf 101166881308680) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7600842271574581133446) (lf 136348502523915) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129205167038635) (lf 1035913683047989276) (lf 129205167038635) (lf 129205167038635)) (node (lf 14497136836) (lf 9150621011627589025888) (lf 14497136836) (lf 14497136836)) (node (lf 135805726941351) (lf 6272613642368306118676) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10256777031044682629126) (lf 1080962874132037643) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11879702701) (lf 8486322028001467220020) (lf 11879702701) (lf 11879702701)) (node (lf 12396716473473078771728) (lf 1103500666028621846) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040943847) (lf 792724798043455526) (lf 16040943847) (lf 16040943847))) (node (node (lf 8117288054694580748428) (lf 1053947873035026443) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1107986675685277846) (lf 9150539923744552026166) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 66526963769431) (lf 134703328297022) (lf 66526963769431) (lf 66526963769431)) (lf 136905708437720))) (node (node (node (lf 145136138895364) (lf 3244337) (lf 145136138895364) (lf 145136138895364)) (node (lf 15369347237) (lf 1117018061242564708) (lf 15369347237) (lf 15369347237)) (node (lf 14161584323) (lf 8855446078252865290324) (lf 14161584323) (lf 14161584323)) (node (lf 1013430876934635680) (lf 6493920523659648335884) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 14027071633) (lf 1116978478555529244) (lf 14027071633) (lf 14027071633)) (node (lf 26391299309580) (lf 9150620974244193681436) (lf 26391299309580) (lf 26391299309580)) (node (lf 129207314768067) (lf 134701180551176) (lf 129207314768067) (lf 129207314768067)) (node (lf 1621361844068098148) (lf 828753600967917590) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 101165808402580) (lf 1008906381149601846) (lf 101165808402580) (lf 101165808402580)) (node (lf 1466419) (lf 8486457135990288580660) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 134700912672800) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 8781442906086034505770) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805829787) (lf 1026937272333533268) (lf 10805829787) (lf 10805829787)) (node (lf 1515701) (lf 8634103147273783115830) (lf 1515701) (lf 1515701)) (node (lf 50033349713947) (lf 1103500669920936016) (lf 50033349713947) (lf 50033349713947)) (lf 16510730462)))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 1138821) (lf 1138821)) (node (lf 12953329823) (lf 125351037157387) (lf 12953329823) (lf 12953329823)) (node (lf 102816283967642) (lf 1116994970223034426) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832853149) (lf 101165136265224) (lf 14832853149) (lf 14832853149))) (node (node (lf 10537279629) (lf 3244363) (lf 10537279629) (lf 10537279629)) (node (lf 15503646887) (lf 8264916049926136627228) (lf 15503646887) (lf 15503646887)) (node (lf 125908377182403) (lf 1117015860944044118) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 7453205258689818394636) (lf 1876069) (lf 1876069))) (node (node (lf 29139004465171) (lf 1080958476085461003) (lf 29139004465171) (lf 29139004465171)) (node (lf 1433647) (lf 8855392013067104190508) (lf 1433647) (lf 1433647)) (node (lf 1062970471896088716) (lf 1103478675124649996) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15906726117) (lf 747682204699901978) (lf 15906726117) (lf 15906726117))) (node (node (lf 120409073901723) (lf 981886979388424203) (lf 120409073901723) (lf 120409073901723)) (node (lf 3557179428) (lf 8486529193584326639668) (lf 3557179428) (lf 3557179428)) (node (lf 48933972254741) (lf 1103503965637296166) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 111063023288394) (lf 2023603) (lf 2023603)))) (node (node (node (lf 872488965) (lf 3293463) (lf 872488965) (lf 872488965)) (node (lf 2885984291) (lf 1035947767908483083) (lf 2885984291) (lf 2885984291)) (node (lf 35738356211743) (lf 8855392024062220468288) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913148743045081579550) (lf 101166210138120) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1302673) (lf 3342697) (lf 1302673) (lf 1302673)) (node (lf 32438613270563) (lf 9150404801462079504412) (lf 32438613270563) (lf 32438613270563)) (node (lf 98531217821735768159698950) (lf 8855464095949909688410) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 972878683977744396) (lf 1892455) (lf 1892455))) (node (node (lf 14295474325) (lf 981883680853491723) (lf 14295474325) (lf 14295474325)) (node (lf 16040452263) (lf 9150593961442522431532) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 1103496267847827476) (lf 16040730831) (lf 16040730831)) (node (lf 110620845065368920025317422) (lf 101165808025632) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 88521223397517) (lf 105562176667712) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638307581975) (lf 9150422830154240180278) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 1103496269726875696) (lf 52232775720983) (lf 52232775720983)) (lf 2040055))) (node (node (node (lf 882795696851353733) (lf 3211559) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 29140078338053) (lf 1117015861950873696) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115489988768) (lf 1026937269984608340) (lf 106115489988768) (lf 106115489988768)) (node (lf 53332220182560) (lf 118759604551688) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 3288473613) (lf 819740903416971292) (lf 3288473613) (lf 3288473613)) (node (lf 129205167022243) (lf 8412697168098940895260) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829979639883) (lf 8855473108646722584676) (lf 58829979639883) (lf 58829979639883)) (node (lf 1108016365720846502) (lf 7453205263087864905748) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 12282224791) (lf 1116991671687872523) (lf 12282224791) (lf 12282224791)) (node (lf 132504104607919) (lf 8486340042399976734772) (lf 132504104607919) (lf 132504104607919)) (node (lf 16174948559) (lf 1103473178505953306) (lf 16174948559) (lf 16174948559)) (node (lf 16040911055) (lf 909828290939273254) (lf 16040911055) (lf 16040911055))) (node (node (lf 8117414157133615890572) (lf 1116998269764829248) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115288719541) (lf 1053942375477067830) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549304248956297300) (lf 16442523710) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 2007277))) (node (node (node (lf 221195) (lf 3244351) (lf 221195) (lf 221195)) (node (lf 125906229502117) (lf 1080990363735162982) (lf 125906229502117) (lf 125906229502117)) (node (lf 15235342531) (lf 8855464092651374805076) (lf 15235342531) (lf 15235342531)) (node (lf 6778806339) (lf 7305577262904345001996) (lf 6778806339) (lf 6778806339))) (node (node (lf 1543675923) (lf 819749693805658123) (lf 1543675923) (lf 1543675923)) (node (lf 103915728511147) (lf 8486313016404165951532) (lf 103915728511147) (lf 103915728511147)) (node (lf 15906513099) (lf 16443179016) (lf 15906513099) (lf 15906513099)) (node (lf 60480320979018) (lf 101165136592918) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 118759605141654) (lf 1026920777309929483) (lf 118759605141654) (lf 118759605141654)) (node (lf 3557187603) (lf 981883680853770292) (lf 3557187603) (lf 3557187603)) (node (lf 5704933443) (lf 134702523777060) (lf 5704933443) (lf 5704933443)) (node (lf 1085498367919390896) (lf 1071957877793341482) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14966579355) (lf 1035944469373550603) (lf 14966579355) (lf 14966579355)) (node (lf 16711688377) (lf 8855473083357955145782) (lf 16711688377) (lf 16711688377)) (node (lf 50033282596890) (lf 134704670769240) (lf 50033282596890) (lf 50033282596890)) (lf 3227907))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 155653) (lf 155653)) (node (lf 35736342732817) (lf 1080980468130512980) (lf 35736342732817) (lf 35736342732817)) (node (lf 32439015923739) (lf 9150449853951027707962) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066955) (lf 693631310173929480) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1400971) (lf 3195205) (lf 1400971) (lf 1400971)) (node (lf 56628540137507) (lf 1080992562758418538) (lf 56628540137507) (lf 56628540137507)) (node (lf 55531042021443) (lf 9150639019429028773972) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181459491) (lf 666609717644263436) (lf 7181459491) (lf 7181459491))) (node (node (lf 10134659219) (lf 864785695783780396) (lf 10134659219) (lf 10134659219)) (node (lf 103915728511141) (lf 8264961094718503436332) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832771269) (lf 134704133701640) (lf 14832771269) (lf 14832771269)) (node (lf 131407546245291) (lf 6272613645666841002010) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 85231410240267290920763402) (lf 1080963975187660854) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12550840499) (lf 1080962874132316212) (lf 12550840499) (lf 12550840499)) (node (lf 6107586579) (lf 1103496268921569316) (lf 6107586579) (lf 6107586579)) (node (lf 974899) (lf 101166881767472) (lf 974899) (lf 974899)))) (node (node (node (lf 1204359) (lf 3293455) (lf 1204359) (lf 1204359)) (node (lf 15100813469) (lf 128652189450326) (lf 15100813469) (lf 15100813469)) (node (lf 12953559221) (lf 8486511182484352008250) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 101165404733448) (lf 14832803997) (lf 14832803997))) (node (node (lf 11611119757) (lf 3244369) (lf 11611119757) (lf 11611119757)) (node (lf 12416508069) (lf 8633886960198017777692) (lf 12416508069) (lf 12416508069)) (node (lf 14295801989) (lf 1053968763756265558) (lf 14295801989) (lf 14295801989)) (node (lf 57181383442500) (lf 828753600296828940) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 10182836931262867980292) (lf 819754097288069172) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3154468903) (lf 1035922479141011500) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 1103496267310956556) (lf 6376005711) (lf 6376005711)) (node (lf 16175177901) (lf 7453250302382673575962) (lf 16175177901) (lf 16175177901))) (node (node (lf 8043618172539877081226) (lf 1035930175722176523) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 101716973625493) (lf 8855473082258443518004) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 134701583417386) (lf 117112149942421) (lf 117112149942421)) (lf 2040053))) (node (node (node (lf 2483134469) (lf 3277083) (lf 2483134469) (lf 2483134469)) (node (lf 12013838499) (lf 1117012563415990362) (lf 12013838499) (lf 12013838499)) (node (lf 11732417495893667069982) (lf 1080969471202082880) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967070927) (lf 999890383049900040) (lf 14967070927) (lf 14967070927))) (node (node (lf 1695883) (lf 3309935) (lf 1695883) (lf 1695883)) (node (lf 90067113590792198824411146) (lf 8265096193911231774748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027382981) (lf 9150666044325327929434) (lf 14027382981) (lf 14027382981)) (node (lf 56631493189671) (lf 6272586620770541846548) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 117108525670533) (lf 1026919680415924276) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737416605713) (lf 9150638997438796218412) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714439) (lf 1103475377260806166) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090831) (lf 765702103586127908) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88521223348365) (lf 1026926277217255488) (lf 88521223348365) (lf 88521223348365)) (node (lf 531458844581576726) (lf 954863182332723254) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 52232641372183) (lf 134703329247300) (lf 52232641372183) (lf 52232641372183)) (lf 16577781943))) (node (node (node (lf 581639) (lf 3162411) (lf 581639) (lf 581639)) (node (lf 12148056227) (lf 1053967664244621323) (lf 12148056227) (lf 12148056227)) (node (lf 5033730115) (lf 8412697198885266473044) (lf 5033730115) (lf 5033730115)) (node (lf 123710025113761) (lf 1071965570347876360) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 3288604689) (lf 981870490002604060) (lf 3288604689) (lf 3288604689)) (node (lf 8633913991695749628042) (lf 8855446047466539712540) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893198019) (lf 9150666050922397696102) (lf 13893198019) (lf 13893198019)) (node (lf 62129454243941) (lf 6494019607249497178132) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12416458903) (lf 864791188308672523) (lf 12416458903) (lf 12416458903)) (node (lf 132504104607917) (lf 8412580087702768582708) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712273) (lf 1103473178908606496) (lf 1712273) (lf 1712273)) (node (lf 62129856913457) (lf 1071957877524906022) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6375612447) (lf 116557561380948) (lf 6375612447) (lf 6375612447)) (node (lf 12953526455) (lf 8855419040162426601526) (lf 12953526455) (lf 12953526455)) (node (lf 16711885013) (lf 1103496271203270726) (lf 16711885013) (lf 16711885013)) (lf 1810621)))) (node (node (node (node (lf 286731) (lf 3293449) (lf 286731) (lf 286731)) (node (lf 10625612834976808796176) (lf 1117009265149542484) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 103916399648939) (lf 8412670162993851039802) (lf 103916399648939) (lf 103916399648939)) (node (lf 999920078253867162) (lf 765688905285599240) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 24740957888517) (lf 3211591) (lf 24740957888517) (lf 24740957888517)) (node (lf 10847144912193109417990) (lf 1117024657037197319) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11953940565910645915652) (lf 1035947767908483158) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369789603) (lf 693631312589963276) (lf 15369789603) (lf 15369789603))) (node (node (lf 10403111059) (lf 981879286095626284) (lf 10403111059) (lf 10403111059)) (node (lf 130303739076749) (lf 9150422824656682041388) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906513037) (lf 1103463281961631756) (lf 15906513037) (lf 15906513037)) (node (lf 129207851638955) (lf 7674566195271317061658) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 102815008792731) (lf 1116992771199516683) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282388643) (lf 8855419039062914973748) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 1103475378334548006) (lf 14698569923) (lf 14698569923)) (node (lf 64877763379250) (lf 8781623053369664536624) (lf 64877763379250) (lf 64877763379250)))) (node (node (node (lf 1335435) (lf 3227925) (lf 1335435) (lf 1335435)) (node (lf 12953329809) (lf 136348502523990) (lf 12953329809) (lf 12953329809)) (node (lf 12685058205) (lf 9150620990736868098106) (lf 12685058205) (lf 12685058205)) (node (lf 53332690034719) (lf 747687700647411720) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 647185) (lf 3342681) (lf 647185) (lf 647185)) (node (lf 101166882275492) (lf 7822239228152575868956) (lf 101166882275492) (lf 101166882275492)) (node (lf 15369543813) (lf 1117021358502264918) (lf 15369543813) (lf 15369543813)) (node (lf 125909316706469) (lf 765688906628022284) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 12147925139) (lf 837768496066019380) (lf 12147925139) (lf 12147925139)) (node (lf 7449468967) (lf 8412697176895033917484) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 1103469879568367636) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 972878684917268506) (lf 1957999) (lf 1957999))) (node (node (lf 15944730714125) (lf 1116994970222804999) (lf 15944730714125) (lf 15944730714125)) (node (lf 9002839869819446395028) (lf 9150666023434607001652) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 1103500667370799146) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2023543))) (node (node (node (lf 4630814725) (lf 3211553) (lf 4630814725) (lf 4630814725)) (node (lf 15235080355) (lf 1026943867054456843) (lf 15235080355) (lf 15235080355)) (node (lf 4362584112) (lf 9150593972437638709312) (lf 4362584112) (lf 4362584112)) (node (lf 53332690018385) (lf 93462649454600) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 9150539909450900865052) (lf 129204361732267) (lf 129204361732267)) (node (lf 118761216065732) (lf 9150612004428334268512) (lf 118761216065732) (lf 118761216065732)) (node (lf 131407143526567) (lf 7674539170375017906196) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1237015) (lf 1053941275965161483) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681342992) (lf 819754093999734836) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192783) (lf 1103489670912180246) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192058031) (lf 6494019617145101828134) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 121506840682637) (lf 1035933474257109003) (lf 121506840682637) (lf 121506840682637)) (node (lf 135802102669479) (lf 8486457137089800208438) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 134704671424600) (lf 1777753) (lf 1777753)) (lf 8121139304))) (node (node (node (lf 1188959098322862084) (lf 3309867) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125906229436579) (lf 1117018059967332359) (lf 125906229436579) (lf 125906229436579)) (node (lf 6644392003) (lf 8412724220483030745172) (lf 6644392003) (lf 6644392003)) (node (lf 1013431976714764448) (lf 6051198665889813790732) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 11879456909) (lf 1035913685531148316) (lf 11879456909) (lf 11879456909)) (node (lf 24741897609229) (lf 8855464061865049227292) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246211) (lf 134700240912392) (lf 15772246211) (lf 15772246211)) (node (lf 1621357445551800420) (lf 972878684514615316) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 14563942549) (lf 100061329932299) (lf 14563942549) (lf 14563942549)) (node (lf 16174686353) (lf 954862082821095476) (lf 16174686353) (lf 16174686353)) (node (lf 16175079633) (lf 1103490771094913056) (lf 16175079633) (lf 16175079633)) (node (lf 62129789796400) (lf 7453277332776530870314) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 4228112407) (lf 1008922871206674443) (lf 4228112407) (lf 4228112407)) (node (lf 16711622839) (lf 8855446061760190873654) (lf 16711622839) (lf 16711622839)) (node (lf 2040025) (lf 1103496271471706186) (lf 2040025) (lf 2040025)) (lf 2015470)))) (node (node (node (node (lf 548899) (lf 3244301) (lf 548899) (lf 548899)) (node (lf 10805829789) (lf 123151745466379) (lf 10805829789) (lf 10805829789)) (node (lf 103366643826842) (lf 1026922976333447226) (lf 103366643826842) (lf 103366643826842)) (node (lf 15101305051) (lf 891789696731021320) (lf 15101305051) (lf 15101305051))) (node (node (lf 9887652997286160605194) (lf 3342663) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 15503515811) (lf 6715389547731715719196) (lf 15503515811) (lf 15503515811)) (node (lf 15369543875) (lf 1035951066443415638) (lf 15369543875) (lf 15369543875)) (node (lf 15772442819) (lf 6272613637970259607564) (lf 15772442819) (lf 15772442819))) (node (node (lf 14161240211) (lf 1035922481624170540) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488486540) (lf 8265096202707324796972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 990906280788394124) (lf 1103472078054785036) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1062978719843958954) (lf 8191093043734633545754) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 120409073885339) (lf 954865384644313146) (lf 120409073885339) (lf 120409073885339)) (node (lf 6863008549520194945170) (lf 8634085131775761973300) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972369477) (lf 1103490771497566246) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007219) (lf 972886383511928902) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1597603) (lf 3211543) (lf 1597603) (lf 1597603)) (node (lf 8265006124671624773776) (lf 1008926172627337306) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356244527) (lf 8265096213702441074752) (lf 35738356244527) (lf 35738356244527)) (node (lf 105784551419033653416149022) (lf 891802890870751240) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 81605370723245044590002182) (lf 3318163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12349472932) (lf 8486322014807327686684) (lf 12349472932) (lf 12349472932)) (node (lf 12027664488512300269574) (lf 9150593986731289870426) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1099004218327990436) (lf 792710507210866700) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 117110136283283) (lf 954862086377865268) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 8412724198492798189612) (lf 16040468655) (lf 16040468655)) (node (lf 14027448523) (lf 134702523645972) (lf 14027448523) (lf 14027448523)) (node (lf 62129856897071) (lf 828753601639006240) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 15944663597068) (lf 954868683179196480) (lf 15944663597068) (lf 15944663597068)) (node (lf 34638307680295) (lf 8264979114614571089974) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106587207) (lf 1103489672657010736) (lf 48934106587207) (lf 48934106587207)) (lf 7986798679))) (node (node (node (lf 11074183301) (lf 3227941) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 1053965467436007520) (lf 1351717) (lf 1351717)) (node (lf 106115557105825) (lf 9150639008433912496192) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332622901328) (lf 96761184387080) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 1187857) (lf 774704907143184412) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 1053928081825906716) (lf 102816082649251) (lf 102816082649251)) (node (lf 14497218758) (lf 8855491120846208843872) (lf 14497218758) (lf 14497218758)) (node (lf 131407143297191) (lf 828750302298767380) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10256777044239291965446) (lf 1080962875944468532) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 132503030849709) (lf 8633895980591412068404) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513271053890756624) (lf 1103503964563554326) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 131407411994799) (lf 101166210334758) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 8117414157133615939732) (lf 1080969472745799744) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9076626847213796245654) (lf 1008906378532274230) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769429) (lf 134703462531134) (lf 66526963769429) (lf 66526963769429)) (lf 136905708437688))) (node (node (node (lf 145136608681990) (lf 3309873) (lf 145136608681990) (lf 145136608681990)) (node (lf 12148056197) (lf 1053968763756265483) (lf 12148056197) (lf 12148056197)) (node (lf 15235326147) (lf 9150593983432754987092) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 828743704692031500) (lf 1859683) (lf 1859683))) (node (node (lf 14027202705) (lf 1116978477548142603) (lf 14027202705) (lf 14027202705)) (node (lf 24741830492172) (lf 8855491083462813499420) (lf 24741830492172) (lf 24741830492172)) (node (lf 8634058124478159274122) (lf 134701314785288) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 7969741119849947774998) (lf 1925227) (lf 1925227))) (node (node (lf 118757994446996) (lf 1008906378532012043) (lf 118757994446996) (lf 118757994446996)) (node (lf 3691421747) (lf 8634031088580233429044) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1103473179177041956) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 101166478770218) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805829783) (lf 1026937269984591883) (lf 10805829783) (lf 10805829783)) (node (lf 16711622837) (lf 8855464076158700388406) (lf 16711622837) (lf 16711622837)) (node (lf 51683154083914) (lf 134704133898320) (lf 51683154083914) (lf 51683154083914)) (lf 3162371)))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 1204357) (lf 1204357)) (node (lf 15100813471) (lf 125353654517846) (lf 15100813471) (lf 15100813471)) (node (lf 12953559227) (lf 8412697184591615311930) (lf 12953559227) (lf 12953559227)) (node (lf 15101305045) (lf 82467533013000) (lf 15101305045) (lf 15101305045))) (node (node (lf 11611021453) (lf 3260747) (lf 11611021453) (lf 11611021453)) (node (lf 127005875298467) (lf 8633850931400998748188) (lf 127005875298467) (lf 127005875298467)) (node (lf 1745093) (lf 1035953265466703958) (lf 1745093) (lf 1745093)) (node (lf 57731139264581) (lf 7674566187574735667212) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 46732801122323) (lf 1080958477897957420) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719403) (lf 9150539918246993887276) (lf 3288719403) (lf 3288719403)) (node (lf 1062970472298741900) (lf 134702523580428) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1941739) (lf 6494019610548032061466) (lf 1941739) (lf 1941739))) (node (node (lf 120409073868947) (lf 981886982677020730) (lf 120409073868947) (lf 120409073868947)) (node (lf 3557179412) (lf 8634103146174271488052) (lf 3557179412) (lf 3557179412)) (node (lf 48384216547396) (lf 134701315325990) (lf 48384216547396) (lf 48384216547396)) (node (lf 1859795) (lf 118759604682840) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1409359877) (lf 3326231) (lf 1409359877) (lf 1409359877)) (node (lf 6644080675) (lf 1035947770391609434) (lf 6644080675) (lf 6644080675)) (node (lf 34638576148527) (lf 9150539929242110165056) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195727) (lf 91263626166280) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1433745) (lf 3162479) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 8855274910680699322396) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893165251) (lf 9150612001129799385178) (lf 13893165251) (lf 13893165251)) (node (lf 57731273482279) (lf 101164465848332) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 12147925125) (lf 981883684142137396) (lf 12147925125) (lf 12147925125)) (node (lf 1071953480082866342) (lf 9150611975841031946284) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 13893198023) (lf 134700107366420) (lf 13893198023) (lf 13893198023)) (node (lf 13503521126143398363182) (lf 891800691847708704) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 121506840682651) (lf 105558888153099) (lf 121506840682651) (lf 121506840682651)) (node (lf 65425170161703) (lf 7822284278442500816950) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426915254343) (lf 1103500667773452336) (lf 65426915254343) (lf 65426915254343)) (lf 16712130791))) (node (node (node (lf 1105927) (lf 3227943) (lf 1105927) (lf 1105927)) (node (lf 55528894341157) (lf 1117015860944044043) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115221553312) (lf 1035944469373567060) (lf 106115221553312) (lf 106115221553312)) (node (lf 123710025212121) (lf 12348882952) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 5435957261) (lf 864776894657298443) (lf 5435957261) (lf 5435957261)) (node (lf 6862972516324592599178) (lf 8855419025868775440412) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979607107) (lf 9150621013826612281444) (lf 58829979607107) (lf 58829979607107)) (node (lf 1071983720075411622) (lf 7674566191972782178324) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 819742003734659206) (lf 1116991672963498036) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953460909) (lf 8855274923874838855732) (lf 12953460909) (lf 12953460909)) (node (lf 15101206735) (lf 134702523695130) (lf 15101206735) (lf 15101206735)) (node (lf 16040911023) (lf 936849888703545382) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302559) (lf 1116998268757737483) (lf 1302559) (lf 1302559)) (node (lf 12416639157) (lf 1080963973643943990) (lf 12416639157) (lf 12416639157)) (node (lf 15101272277) (lf 1103490773510832196) (lf 15101272277) (lf 15101272277)) (lf 2007261))) (node (node (node (lf 352267) (lf 3277119) (lf 352267) (lf 352267)) (node (lf 125905692565637) (lf 1117019159478976519) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161633475) (lf 9150611997831264501844) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 7453151215494289850380) (lf 7181492323) (lf 7181492323))) (node (node (lf 1812111379) (lf 819749699509993516) (lf 1812111379) (lf 1812111379)) (node (lf 97318390292621) (lf 9150395803058917769260) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027415693) (lf 16442179592) (lf 14027415693) (lf 14027415693)) (node (lf 60480320978986) (lf 891813891356016662) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 118759605141652) (lf 1026920779927552054) (lf 118759605141652) (lf 118759605141652)) (node (lf 3959873587) (lf 1008905279020646452) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 134701180764196) (lf 6107619411) (lf 6107619411)) (node (lf 132507124760752) (lf 891806189405847594) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14966579351) (lf 1035944471856726100) (lf 14966579351) (lf 14966579351)) (node (lf 16711688377) (lf 9150620988537844842550) (lf 16711688377) (lf 16711688377)) (node (lf 423388398255423514) (lf 1103512765085892696) (lf 423388398255423514) (lf 423388398255423514)) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 286725) (lf 286725)) (node (lf 53328528777233) (lf 1117009263874179079) (lf 53328528777233) (lf 53328528777233)) (node (lf 34088820293674) (lf 954865381355978810) (lf 34088820293674) (lf 34088820293674)) (node (lf 122610245066907) (lf 720652908340805640) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1663115) (lf 3227973) (lf 1663115) (lf 1663115)) (node (lf 56628540203047) (lf 1117021359509012586) (lf 56628540203047) (lf 56628540203047)) (node (lf 1459221260487139394) (lf 9150666041026793046100) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15504023779) (lf 8781316788803793485836) (lf 15504023779) (lf 15504023779))) (node (node (lf 10403094675) (lf 954857688062918700) (lf 10403094675) (lf 10403094675)) (node (lf 97318390243469) (lf 8633895976193365557292) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906513093) (lf 134704670638088) (lf 15906513093) (lf 15906513093)) (node (lf 131407411962059) (lf 828750302701420570) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 85232590831888008332066826) (lf 1080963973643681803) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12148170915) (lf 1116991671688151092) (lf 12148170915) (lf 12148170915)) (node (lf 14698586323) (lf 1103500666968145956) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 891809487940730928) (lf 811091) (lf 811091)))) (node (node (node (lf 1335431) (lf 3326223) (lf 1335431) (lf 1335431)) (node (lf 106113677893777) (lf 131950455947350) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953559213) (lf 9150593969139103825978) (lf 12953559213) (lf 12953559213)) (node (lf 1810589) (lf 84666556301320) (lf 1810589) (lf 1810589))) (node (node (lf 6346382602072256233604) (lf 3342673) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416589991) (lf 8855247889082935050268) (lf 12416589991) (lf 12416589991)) (node (lf 15369543813) (lf 1080990361923141718) (lf 15369543813) (lf 15369543813)) (node (lf 57181383442468) (lf 7453232280287582666764) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 10182981046450943836164) (lf 819754091852234763) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4228243499) (lf 1080958476085805100) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 134699570495500) (lf 7449747535) (lf 7449747535)) (node (lf 1941733) (lf 828759098794573850) (lf 1941733) (lf 1941733))) (node (node (lf 1286173) (lf 1035930178205564986) (lf 1286173) (lf 1286173)) (node (lf 103915996881045) (lf 9150620987438333214772) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307415701) (lf 1103489672254357546) (lf 119311307415701) (lf 119311307415701)) (lf 2007269))) (node (node (node (lf 4630618117) (lf 3293467) (lf 4630618117) (lf 4630618117)) (node (lf 15235063971) (lf 1117012562409111563) (lf 15235063971) (lf 15235063971)) (node (lf 11732412989545260630046) (lf 1116998268757917760) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967070879) (lf 1071947978161569800) (lf 14967070879) (lf 14967070879))) (node (node (lf 1302663) (lf 3342703) (lf 1302663) (lf 1302663)) (node (lf 90068884478223274941366282) (lf 8412670146501176623132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564253893) (lf 8486529217773582450784) (lf 14564253893) (lf 14564253893)) (node (lf 61029808136231) (lf 828747003763834900) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 117110136348821) (lf 1035926877187244043) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446957) (lf 9150666019036560490540) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040845519) (lf 1103478675795738646) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090799) (lf 792723701350400036) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 103914654638229) (lf 1026926274868150283) (lf 103914654638229) (lf 103914654638229)) (node (lf 531454995955236886) (lf 8043735279319965663286) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 4353854988144777773126) (lf 134703463465030) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 2039929))) (node (node (node (lf 1237127) (lf 3195179) (lf 1237127) (lf 1237127)) (node (lf 15369281699) (lf 1053967666459263076) (lf 15369281699) (lf 15369281699)) (node (lf 5570601027) (lf 8486484175180238897236) (lf 5570601027) (lf 5570601027)) (node (lf 123709890961569) (lf 5534689831825006821388) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 5436088337) (lf 1008892087766876188) (lf 5436088337) (lf 5436088337)) (node (lf 1417261) (lf 9150593952646429409308) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 9150666053121420951658) (lf 14698537163) (lf 14698537163)) (node (lf 66527500755045) (lf 828759098391920660) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14563942551) (lf 954863185621057590) (lf 14563942551) (lf 14563942551)) (node (lf 132503030833297) (lf 8486367063997741006900) (lf 132503030833297) (lf 132503030833297)) (node (lf 16175079633) (lf 1103478676466827296) (lf 16175079633) (lf 16175079633)) (node (lf 62129856716849) (lf 891803990382592038) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080595991) (lf 981901276328181844) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184567) (lf 9150566945342316298294) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711950553) (lf 1103500669249847366) (lf 16711950553) (lf 16711950553)) (lf 134156258083004)))) (node (node (node (node (lf 548875) (lf 3326217) (lf 548875) (lf 548875)) (node (lf 10625756950164884652048) (lf 119855827861590) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 103916399583387) (lf 8855392020763685584954) (lf 103916399583387) (lf 103916399583387)) (node (lf 999920078253801626) (lf 792710503452475400) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 80999653353768227677749252) (lf 3227975) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 88859811120685952352403462) (lf 1117024658043895920) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1459221260487139332) (lf 1080983764853276758) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15772475619) (lf 7453178237092054122508) (lf 15772475619) (lf 15772475619))) (node (node (lf 12013723795) (lf 1008900883859898412) (lf 12013723795) (lf 12013723795)) (node (lf 6936768500368374268044) (lf 9150449846254446313516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832672909) (lf 1103464381473275916) (lf 14832672909) (lf 14832672909)) (node (lf 1071986469458690250) (lf 7969714100451206758426) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 120407194837147) (lf 1116992772475125814) (lf 120407194837147) (lf 120407194837147)) (node (lf 12282388627) (lf 9150566944242804670516) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 1103478676869480486) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 108863999754302) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1597579) (lf 3277077) (lf 1597579) (lf 1597579)) (node (lf 15100813457) (lf 136347495612427) (lf 15100813457) (lf 15100813457)) (node (lf 12684992669) (lf 9150639005135377612858) (lf 12684992669) (lf 12684992669)) (node (lf 53332690001999) (lf 765702099425329160) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 385055) (lf 3162463) (lf 385055) (lf 385055)) (node (lf 11812520100) (lf 819740899860201500) (lf 11812520100) (lf 11812520100)) (node (lf 1630279) (lf 1117024657037197398) (lf 1630279) (lf 1630279)) (node (lf 130307497435301) (lf 7453250294686092181516) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14295408787) (lf 864790088797028363) (lf 14295408787) (lf 14295408787)) (node (lf 7449600047) (lf 8486484153190006341676) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 1103473178103300116) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929895) (lf 101165405372442) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 18143888187405) (lf 1116994971229945914) (lf 18143888187405) (lf 18143888187405)) (node (lf 9002857884217955877012) (lf 7822257256844736544822) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 134701583761450) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8121147495))) (node (node (node (lf 10000375941) (lf 3244321) (lf 10000375941) (lf 10000375941)) (node (lf 12013887651) (lf 1026943869671735392) (lf 12013887651) (lf 12013887651)) (node (lf 4362584096) (lf 8486529200181396406336) (lf 4362584096) (lf 4362584096)) (node (lf 53332690018337) (lf 891806189405683720) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1695903) (lf 100064886702087) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 1008892084881113116) (lf 102815948431523) (lf 102815948431523)) (node (lf 118761216065732) (lf 8634112177562782056544) (lf 118761216065732) (lf 118761216065732)) (node (lf 127008828350631) (lf 7969687075554907602964) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 47832446984211) (lf 1053941278180196404) (lf 47832446984211) (lf 47832446984211)) (node (lf 11216124826914795126800) (lf 8264961099116549947444) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1513262256791076880) (lf 1103490770423824406) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175194319) (lf 828755801064947750) (lf 16175194319) (lf 16175194319))) (node (node (lf 103914386137229) (lf 1035933476740448320) (lf 103914386137229) (lf 103914386137229)) (node (lf 828762948696850582) (lf 8634031089679745056822) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332287348821) (lf 16443179112) (lf 53332287348821) (lf 53332287348821)) (lf 8121139288))) (node (node (node (lf 1188959098322862084) (lf 3178801) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12148121765) (lf 1117018060974129252) (lf 12148121765) (lf 12148121765)) (node (lf 13356277955) (lf 8486511196778003169364) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714698912) (lf 6124985642184786214924) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 14026940557) (lf 1053928084040663068) (lf 14026940557) (lf 14026940557)) (node (lf 26941055082509) (lf 9150611967044938924060) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772377291) (lf 134700509380616) (lf 15772377291) (lf 15772377291)) (node (lf 1621361843598311524) (lf 6272586621870053474326) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 14564139157) (lf 100064886964278) (lf 14564139157) (lf 14564139157)) (node (lf 132504104607889) (lf 8265096207105371308084) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101206673) (lf 1103496268653133856) (lf 15101206673) (lf 15101206673)) (node (lf 62129789599792) (lf 7674638261661448142890) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 6375596055) (lf 1008922874092453972) (lf 6375596055) (lf 6375596055)) (node (lf 12953526453) (lf 9150593966940080570422) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 1103500669518282826) (lf 1794139) (lf 1794139)) (lf 2015454)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260685) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 123154631229526) (lf 106113677910173) (lf 106113677910173)) (node (lf 103366643761306) (lf 1035930175722405946) (lf 103366643761306) (lf 103366643761306)) (node (lf 14832853205) (lf 720658405899026440) (lf 14832853205) (lf 14832853205))) (node (node (lf 9731940485) (lf 3162443) (lf 9731940485) (lf 9731940485)) (node (lf 12282355879) (lf 7822194192156302082076) (lf 12282355879) (lf 12282355879)) (node (lf 14295802051) (lf 1053965465221333078) (lf 14295802051) (lf 14295802051)) (node (lf 15772442787) (lf 828750301761896460) (lf 15772442787) (lf 15772442787))) (node (node (lf 7748434236364146507923) (lf 1053936877918584843) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709974640019669132) (lf 8412670155297269645356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963874826322060) (lf 1103473177566429196) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1071985919098699946) (lf 6272640667264605274138) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 102815008776339) (lf 954865384912748602) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482805) (lf 8855446060660679245876) (lf 1482805) (lf 1482805)) (node (lf 48933972369429) (lf 1103496269055787046) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023651) (lf 108864000032838) (lf 2023651) (lf 2023651)))) (node (node (node (lf 7158066364012550996100) (lf 3227927) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1335331) (lf 1026940568519524359) (lf 1335331) (lf 1335331)) (node (lf 35738356244511) (lf 8412670166292385923136) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913153249393756454942) (lf 765703198936973320) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1187979) (lf 3178857) (lf 1187979) (lf 1187979)) (node (lf 1400875) (lf 8633895967397272535068) (lf 1400875) (lf 1400875)) (node (lf 12027736546106338197510) (lf 8486529214475047567450) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003074083391570215076) (lf 101164465504268) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10537312389) (lf 98965106901044) (lf 10537312389) (lf 10537312389)) (node (lf 11745452199) (lf 8486511174787770613804) (lf 11745452199) (lf 11745452199)) (node (lf 14027448519) (lf 134700107022356) (lf 14027448519) (lf 14027448519)) (node (lf 61030076833839) (lf 7674593220167616217120) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 17594132365324) (lf 954868679756480523) (lf 17594132365324) (lf 17594132365324)) (node (lf 34638307680279) (lf 8412553067204515938358) (lf 34638307680279) (lf 34638307680279)) (node (lf 48934106587159) (lf 1103490772168654896) (lf 48934106587159) (lf 48934106587159)) (lf 7986798647))) (node (node (node (lf 13221666949) (lf 3309861) (lf 13221666949) (lf 13221666949)) (node (lf 29140078338083) (lf 1080987065200279648) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115490054320) (lf 9150666030031676768320) (lf 106115490054320) (lf 106115490054320)) (node (lf 53332622901280) (lf 891809487940616200) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 1140957193) (lf 810733704162213916) (lf 1140957193) (lf 1140957193)) (node (lf 129204361715875) (lf 1080949679992782876) (lf 129204361715875) (lf 129204361715875)) (node (lf 14497218756) (lf 9150639026026098540640) (lf 14497218756) (lf 14497218756)) (node (lf 135805189808295) (lf 720657308400746516) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 84023517546408279781031942) (lf 1116991671687872519) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953460911) (lf 8855256909476329340980) (lf 12953460911) (lf 12953460911)) (node (lf 1712335) (lf 134700241584150) (lf 1712335) (lf 1712335)) (node (lf 16040943823) (lf 882806693175001126) (lf 16040943823) (lf 16040943823))) (node (node (lf 8117414157133615939724) (lf 1080969471201902603) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1107986675685179542) (lf 1026920777310191670) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1549291054346977364) (lf 134704670638142) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 1121531563521802424))) (node (node (node (lf 1138699) (lf 3326257) (lf 1138699) (lf 1138699)) (node (lf 15369412773) (lf 1053968765970890854) (lf 15369412773) (lf 15369412773)) (node (lf 13624729795) (lf 8486529211176512684116) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 666609714825691148) (lf 6913040483) (lf 6913040483))) (node (node (lf 936845490254913676) (lf 1116978478823964700) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 26391299260428) (lf 9150638988642703196188) (lf 26391299260428) (lf 26391299260428)) (node (lf 14027415749) (lf 134701583253512) (lf 14027415749) (lf 14027415749)) (node (lf 61030076604459) (lf 828755799991205910) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 972878685320429716) (lf 1008906381418037302) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 3959857203) (lf 8855392017465150701620) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 1103475378200330276) (lf 5839167571) (lf 5839167571)) (node (lf 132507124990160) (lf 909828291207708714) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14966595743) (lf 1026937272601968724) (lf 14966595743) (lf 14966595743)) (node (lf 16711622837) (lf 9150611981338590085174) (lf 16711622837) (lf 16711622837)) (node (lf 51683154083866) (lf 1103512764549021776) (lf 51683154083866) (lf 51683154083866)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 1335429) (lf 1335429)) (node (lf 123708011454623) (lf 126452897726550) (lf 123708011454623) (lf 123708011454623)) (node (lf 12685107381) (lf 8855419042361449857082) (lf 12685107381) (lf 12685107381)) (node (lf 1843421) (lf 720660604922314760) (lf 1843421) (lf 1843421))) (node (node (lf 95118293049477) (lf 3342667) (lf 95118293049477) (lf 95118293049477)) (node (lf 127005875364007) (lf 8855211860285916020764) (lf 127005875364007) (lf 127005875364007)) (node (lf 1876165) (lf 1053967664244621398) (lf 1876165) (lf 1876165)) (node (lf 57731139264549) (lf 7969714092754625363980) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 29139004465157) (lf 1116987274648551468) (lf 29139004465157) (lf 29139004465157)) (node (lf 3288719399) (lf 981879282807259180) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 134699570151436) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 828755800259641370) (lf 15906726061) (lf 15906726061))) (node (node (lf 6862900449933387776138) (lf 1008908580441292858) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 29140413874196) (lf 8855464075059188760628) (lf 29140413874196) (lf 29140413874196)) (node (lf 48384216547348) (lf 1103512761730449446) (lf 48384216547348) (lf 48384216547348)) (node (lf 1859763) (lf 130854232637544) (lf 1859763) (lf 1859763)))) (node (node (node (lf 2483101701) (lf 3162395) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 1053962168901124186) (lf 2886000675) (lf 2886000675)) (node (lf 34638576148511) (lf 1008911876090413120) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321435) (lf 909818389160312840) (lf 15101321435) (lf 15101321435))) (node (node (lf 1695889) (lf 3244399) (lf 1695889) (lf 1695889)) (node (lf 32438747488291) (lf 9150422815860589019164) (lf 32438747488291) (lf 32438747488291)) (node (lf 15503777987) (lf 8855473103149164445786) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616135) (lf 7453376395475658784780) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14295408773) (lf 1008905281906409524) (lf 14295408773) (lf 14295408773)) (node (lf 1450033) (lf 8634112148975479734316) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 1103469879702585366) (lf 14966972619) (lf 14966972619)) (node (lf 13503516619794991923246) (lf 7969885240535582031904) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 86322065875085) (lf 105562445103168) (lf 86322065875085) (lf 86322065875085)) (node (lf 65425170161687) (lf 8412580088802280210486) (lf 65425170161687) (lf 65425170161687)) (node (lf 48934106488855) (lf 134701986414640) (lf 48934106488855) (lf 48934106488855)) (lf 16712130743))) (node (node (node (lf 73735) (lf 3260711) (lf 73735) (lf 73735)) (node (lf 55528894275589) (lf 1117015862219309152) (lf 55528894275589) (lf 55528894275589)) (node (lf 869298094524989600) (lf 1053958868151484500) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 123710025212065) (lf 108856349278216) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 2214731785) (lf 954848892238331932) (lf 2214731785) (lf 2214731785)) (node (lf 8633859947400709554314) (lf 9150566931048665137180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12175256455500754599946) (lf 9150639028225121796196) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1108012517094375590) (lf 7969714097152671875092) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10805764245) (lf 837769590141796363) (lf 10805764245) (lf 10805764245)) (node (lf 11879686289) (lf 9150422829054728552500) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 134700509675546) (lf 16174948559) (lf 16174948559)) (node (lf 8855513644349823500462) (lf 972878685722574886) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214846491) (lf 1116998270033264704) (lf 2214846491) (lf 2214846491)) (node (lf 12416639157) (lf 1116992771199778870) (lf 12416639157) (lf 12416639157)) (node (lf 15101272277) (lf 1103500669115629636) (lf 15101272277) (lf 15101272277)) (lf 2007229))) (node (node (node (lf 614411) (lf 3309887) (lf 614411) (lf 614411)) (node (lf 125906229436549) (lf 1117019160485757030) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235375299) (lf 8855473099850629562452) (lf 15235375299) (lf 15235375299)) (node (lf 6913024067) (lf 7674512144379207122956) (lf 6913024067) (lf 6913024067))) (node (node (lf 5570207763) (lf 837764098019508268) (lf 5570207763) (lf 5570207763)) (node (lf 95119232770189) (lf 7822239236948668891180) (lf 95119232770189) (lf 95119232770189)) (node (lf 13624713357) (lf 134703328296968) (lf 13624713357) (lf 13624713357)) (node (lf 60480320782378) (lf 909828289865531414) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1269787) (lf 1035927979182309430) (lf 1269787) (lf 1269787)) (node (lf 3959840803) (lf 1026919677798563892) (lf 3959840803) (lf 3959840803)) (node (lf 5839151171) (lf 1103489671851704356) (lf 5839151171) (lf 5839151171)) (node (lf 132506990543024) (lf 909820588183765034) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1318945) (lf 1053958870097805396) (lf 1318945) (lf 1318945)) (node (lf 2039993) (lf 8855491097756464660534) (lf 2039993) (lf 2039993)) (node (lf 122610379350219) (lf 134705073422430) (lf 122610379350219) (lf 122610379350219)) (lf 3260675))))))
set_option maxRecDepth 524288 in
private def p39318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a6e74d81ad1db5443e19080e508960d3241bc07b08060cac11f82c910d2232441b90aca21b1cac28950ad83d2018c1dd90ac9fbb19947ee50b9a172055c41d887f088d42e631990b9088d130e03584c290d71d0c3f8484590d6211285bd07510ff22d443f4861a16e2182821c7e508ad217619581e90806410c223885d119221ea77fcf5b07763bfa44fc881113d442e2b18512907f232c41f50a3802e428c430510981f60542883c3770f1944160fa80d290cf219c1644fc7810a3f1a2f9c5f30f19208e2a186e28517018c14540b5904602d2881c5e90ce5440607a853701a543fe07a90fd8a72034a401c803012543ee1ab80d2a1f30d64069482f918620ba87bc7670aa143d6225820ca1e701f484150f181a603b407881daa1df222c40250ed80be01b2875c8052189433623490cca0d341a405a50e9864a410a873c0f510394396362878ca0d7223444cc8cd11312076042833101a501c602f80b5103a232c4028071000e41121b3c36701a501be02f806e911f02d48358152904302d440e882111962324402888f00df01bc25a44f5810e13d2871c0690666034a03ac075210a084a870c3bb20a1437e3dc878ca1bb00ec04950db901221a286cc0e10a520efa86bc52100be11a425b50d580be12da869c8a10aa14346076877e80df00240374827904e02d2867c05f02a5433637b84e28ffb202445243bf80be1ff21dbc3bf076e1e32865c81d01694116822828aa1770eec85d50b9a17202d2861c05f218543264048872a18f037c862c05f00e9430e01f806ca183037c18f9050a17f017c82f509780be425a85ec44b06a142ee195905180be41d445a8861051200440039050a0eb017c406883b20e941a6834828ca173208c43ec8c310f9414e00b80b520a61fe2436c8b510d9221e4648886912b220444a50b7916a211a401c8030169207e40f80b4a0ab100c05a9055030942d619a8776a167421410650b180be035c047806f215f202440a50ad82020542162c403058942ae2be862b0bed42a603e82c4a14f17340ba486b918621aa40dc8a71102206a40cc86d116a2062840c08101da0c1c84050a5846219ca851c8b5100142860af8458904b209405a509f86ee0e7284ec3e907a1426e115845aa1330fe422b5097808201c284ac6e70f99424e22f903d81d640f2415c82b119a201a848c3770811423e2bc878ca11b14ec069508b86ee0e6a433c0b520a6219a432c8cb10c9422611f86c7051d421e464885ca10b213c404c8c91011420e03080b520d6055a839c86720e60d3a409c8cd102521be437834ea1030144053507980fa018c11f9079058e216c83fc8cd10cd41a6834885ca0cb018c83c485983be06ac05a80911007207446588108fef216443087f7100620144499064a0fb208405a47fd816a207441087f70ffa20144479065a0ca01c283dc8c9111d41e611f828aa0ef11a42e284baa0eb01b40028150a0e723344385071810e41be29a80d2a0cf419c05a506d919220da835c83720d32324410506790463fbc0a84875900621d2832c009096d40f604081c5207920ce4658832a0c7018401f906181be417e036903f816a40fc402505d9186211282dc88b109541368268858a0b3079c0a8505791962162420c8cd1081222e465888aa0ab2104829c8cd103d068e04181a2907320e4461885ea0a30544036904f906641364658804909b2134825c8cd10553f9e0438fe6a093200c43050478cf21bea822c861016a200c41241a581060692821c23f0511069608681a4a0830d34437c0b510de40fe465881ca07b013c053503b8106069281cc7490fd909363d4849d0c4616aa125c24b049a1e8a807c4290c4e403a81bc7bb0fab1e941fd87d4a06b026c28e5033830606c2815c7ab205540c619f844ca05f174c3e7502d8aee167a815c38307551f663d287d487db1e941f687d8a0533fa401b50278afa17da812c14d02e9408620f9020a0470824227502187e6407e3d4838502820eaa80ec56b0ef5406e3dd87ec8fa71e943e95019882a105c1c882dea02f0dbc1ad80d2a02b00c40198698a027189c04d822903ad4046128833905bd403e113809b03ad403621487e6a0170cdc16f50098c461c9c2548512a00f1c7430c84ef0a2540163d386b10fc216aa801c5770b394006122824308313ffe2a18fda9ffb021c29e847709e93fee3d583ef084a0ea2000c00700020c7c145834f10b2232c4374ff9884210627fbc0bb017e192243cc8cb10f13fd621387e69fe7002400280010a4616fc25a81531fe322447f7c8c310713fb620f838507513fae06280cb006d3fa612282470f453f9e29f84f49fcb2d1c2108c309fc71ddc3bf83350a8e034a7f0c10b0b213f7e30f85189fbb14e47edc1f70c9122be46588ae9fb3187c28e4fd78172031c11a4fd58e561f9a7e9c7a50f761f5a7e8c0cd04693f3e078837084d304b413480368cd319a43f3427f8f5609dc35c426d84fe09b401b4fcd8c4e10bc3f34fcb8c4e1f9a7e4c7051f8f0ce41704fc584920b727e1c7930e563f0630f87e69f7f1e843cc83e905360f527dec6d51f553eee2ae856f01a53ee608a81a09f6f3edc63985d119313ede2e985d518c13ed63d987ce9f6716242c580369f631f3c7d7c78507353eb61be8433080d3eae124833705413ea63158fa78afa17d27d2c34705e1) (ReplayFast.packedGroup 6 0x23ae4758a53139a27ec53a8a3aa38304840da4a818ba21f3a53ac8eb14a618fc5408a750c152a064758a530c7e29e63cc87ee94eb23ac529863f09de29d403f807d0dfe288639687f093f701ec03f85fb0afa28824e6c07b00fe185430e91d8934b0b4c38848eb91d629d48e4807f00fa1bfc4a3c72d0fd923ae8e791d723c228ec4fd89cd128e26948e087e70f2a470c47581950829298634486b2928f29843f3807b00fa102c8e1837711d610b44a349fba39e475c03d807d13f6269453087e7084a4752530c07b00fa1eac8ea49fba39e475c8e4841d0fce1fb43d487a50f4e1d0c4fd8a8114c2288453c85d50f621bac3e551e1a39201ec03f85f923bf18a43f751dd85a6104a8edc7430eed47664fd91bb1475475e8e4807b00fe1fbc31485f90c3228ea8eac94723a70ddc20551d184860b7a8e7c71d0e4e29d453091cd80fe01f48de51cb87de0ec28e4ca210f762a042e991c78f5a1f3a8e2c35d08ad470e03d80790365470603d8079084623ac0d9c209036546fe29c857301a546f633c8700a37715e42fd51b980c6224c83d904920fa003414551b7810203ac06951b58fc61f9428951b38c3218428d8c403088d46be27a84711fb145660799158a35b11a48cf50fd83ee03cc87e507780c2171483b8ff102ad1106190844b088146ae02091a981c243b28d3c68f0e1d4696190844b104a21fc220518781b6461a8d1c62103b54686020919f896e467687790eca3370cd43b9853b0ebd466604186410c7e034c01281a0a32f07e4086819ea32b1cac28d51938c0e3ee28c8c5e90ce13fa63d18fe9006e1a2c140518f8896078c036518d87d205728c5c1ed077605428c4c10703e606e40cf5187808e024a8a3c71b228d46160cf81a3022a182a8c1c2e9047641ca334c6970cd146062f786488da300cc084810b0986141e36586d10f4511ee31287e688f311ec23c87a288ab141c22a505580fa0c9c82a517f885a0ea2433c07d064e100c433517d90ae005a8bdc6c300e645e6826828aa15b0eec8568839051145de1dd80fb21d220e40a84eff9dfe3e4222ac4550fcd45d60e681cb0fcd45ce3a787eaa2e30e0c1d4516f8a4a22f28b6c03b22d743b48b4d0af0121459e38e8714a2cb06b404851638d121ac28b0c42f03b1457e38c915d8e861c4a882c06722091dd63ba87e6a277035c89d515b8bde06228acc6650469073e0e787e6a2af149c45e51558c461f9a8a9c7230fcd45462178725062d0f5e11d82c707ae09828a7c68f0e29453623184b48e8b1d14069514b820a05728a4c5430985451e3448714a28b1c6438a5143a18a1ff42a751418ca644fe8629085041d44f631185ac9d7f3afc3618ec0a27700ec876430d86ee101a185c30d06161f9a89cc37d081144de2e28156a1a722f486951358b36049a899c7150d121a5c140513188de130a897c6bb098544b62008184a2573fa41405129a09a43a286ac0e121a9449e23184b683a7074c11a51258a6e130a891c71f062144862b6877e86271514069430f86261f8c187511f8ac61dfa839c31d20e60b1a88ec8a10a9d446e0e580a6a2331c743f3511790124312884c80921d9440638f8314a1b7436c876447588ea11cc3d150dd83d622f286cd0ed209e416286ac7670a4e154242ac37507350f5e42a8868879f0f3c3cd83d6a17307c485c407580be01d2401c079100541160319044a0d3018c834485981b22162867c07f21b11fde03287f6a0c707848314269827a09a242ec06310b90b1603e82c4a19b038c2a750bd864242f2865c07f21994306299863aa113019484450778a5641da858c079216141e60f09108919b01ac88048cb83c2433a464c1e12181231e29190d4918b01e486e48c3864a41e2039c05f00e5061603d81848513018c144409380f2024a163c07d058d061e03d8186831301ec0c444b780ca12da047c079011d138603f84e0896b019425a44bb80ca12ea25cc06509710a3e031828e851b018c146415780c2055a0a9c06102a50556030815482a301840a844df80fe137a048c0790121025603c8094859301f416444e380fe138a3fdc8c90ff521564648854905b232441648bd9196432a3fac8cb0fe922ee46588bc912f232c44b48819102231a45cc881117522b644088ac914f220445348899102222245ac8b5118922ce45a88b890af22d442b48ab918622ca442c8c31155214646188508ff323343fc4853919a2212400c8cd10a5005e40080168fff1ffc00b47fb8ff6005a3fcc7f9002d1fd63fa801680db037c02f806ca1d3018c87450598202018482c511183be444280fc41f203d40460429010a01702148054fff8cc63ffa359c7a70d650eb63d583ac875f1eac1d74fbd80d23ef2150c06905410b9604282e485bb021416e42df810a0b7a170c08505c13f160428fc485c7021417145ad8f5216b27e4c0851f910576033815c814f020405346b18f4e1ac235cc7a70d711ad63d386b48d6f1e9c35b45b38f5216ca2d7c7a90b5d16ae3d485aa8b631ea42d843ab8f560eaa1d8c7ab07610ea63d583a88faf1e943eb4fb981063ee20d0c0830341067e041819e9fdb1eac7f64fab80d23eaa88ac7b70f19444e39387e680db42cc036511180f603f40d4818480eb194c03a46698d2a00da0e9c50d0cd107460e987e503a13b6e39583109d373a6c0d581a91cf9)) (q (ReplayFast.packedGroup 6 0x3bbc205808b011a07bc3c4838106fe1bf43fc8733103d3cb630f92be9de31ea495b861d12e2060c769c0870102006c04280831e3e3a2c15e82ed13063c4438e920522652956118817688134b4c21f929f07f23ddc52a8ed306fa02040418f2d0306102c7458ef105d60bb42048f271e220eec1518f189e5b10fc52a92b7146a08c41fc929f0bbe05ea769c8e70c3a3b4c3d992bf0e4e23c48fc88e89da718743d487e7084a235c1be87b321160e7496187cf04aa046447485cd0b5a1e743594eab8462117a52ad2d3087e0fe47bb8f2d2572295475589ef057a0df4769840a9d570af41be8081010a102c96d8eab035608c479c52db8f662a0450b4a55a5a610fc7968087010a4b6c52a9147149e4b0c49f87ab084a4462769c1831da6279a96dcf2d0f661f3c2e682310ac219ca968c08701024b4295cd2b911bd4b4638e92d0a5731ecc54088e29e5b4b4c21f8f770c3e1f841be87b3010e021447389ef0c3228d42bc8183253629547968714a5370df49564f77a57a25dc7bb929aa5471c843f3443f8102020c21f92b9254610a478452a3a5a610fc94f83f925464ae496d88e92586235c0a08fb50b9a05e296dc6230f524b6c46b8425247605043f387a107621abc2d852db8f66427c3e781190b9a482a95cd2a32572192c94d52d98c4e146295cd2a3253a237a94dc37d0102020c214822303ae074430d811902720e7494d52a38c96020404188db08523ddc95189690446075c0e8861b02324ae27bbc4290102020c784c6250446075a21fd2d9087e25a495b897103062806855896e887f4b6421f8fb50ba6279221fd2b7253e0fe496992d9087e192c06280c1010e021432487ef0f2e459a21fc43f06fa1ecc0d3864b14024adc7bb8a3f1e1242ac5124f77818a030415e86790dfa1cb477bc6490fe12806043808314020af433c840b0f1a060c2ba91b313cd10fe3d98087010201dc04280830f9e174c21f8a25228e287221fc37d057a4a4c78f8ef71d563ddc21f843d011606ac94585210a56196296cc5d51f6a17543e787b112dd4b5e34787530e2d3b5e38c8ed6a5ab185476952d391fa0fe494f87b30f9e1734969890f046205ea969c5d312154afe39192bea5a3158428c52cf8bba16aa966c7b30f994b2e139830ea593109c040808506ca4aba963c37507394af6214808101064af2962c73d116a2092961c25d21154b0617682e91d654afe04380810ace1462955c6790d4d3b4e04380830c7e183a74ac08525563a540d581ad1da53a569558081010a39c40d48e949e133c2447752bd8c4208ac0eb52bb8baa479294dc93f126a4a6c49e52b98b3e15e44b852b7810e020c30b92b58b0e1842959c6290bed3a662158e98a563152c3b552af8e4a0c52956c2bd08154aae040808501063a2478281af1d894a6601d91ad8a5246b28aec37d25553c260c18a3e9daf021c042915c9d3309bc18b4e8d9d1a4a6476b81ad1d313a367468f089d8f02040418f071d1606bc76352ab83061022954c2ed0815231601d90ed215e2312953c9e70baa28d2952c22308b14a8e4b485d512ed4a86219844ea53f00ac060815ca53b17547da4e91835e06a47485243884e490a94dc5d51d9315e42cf4e8d9d9206bc7465299835206ac73b4e9f835a3a7a796c6750f193bb67768f2d035a3aea94bd097252b413c0a85293857a101a948c24f04a21e8a947c07d063a2092946c52d08d21b1c25d528b8202223a944c07f0a5622f2943c32b03e241f2942c13d076118e63268638a50703c4940c1f701a549fe19882f924fb090c16e527b8af217da93cc6eb0d553bae33c86a89dd30d1c2264ee59dd23bac37b8ee4a4ef467425a527581e603ac73f52738a46467425c52718076024240cc2eb011e2064854526f8daa0a82936c6f709c149ae0f38101030949a63fe8550a4cf42bc0475135809644d2932cffd24c71c74388482b8b3620ac876526181f60404734482b9056049a0e6c65f039a08d292fc7f9100d223e030888ea4bb016401b525b84760bb485452598d221f143d142c7863a08ec17482c6a4af14c435f84b6a4ab07e4086815ca4a70e0c21683aaa4a30e2c209524f8c4e02940ed524d8bd63f4a925c23108b149262bb85cf0b3d491e33b878ca48b19dc353524386ba117a920c3fb1fa548fe09c83aaa47b09bc1d4523b82820fc41d552398c3a1f9a91bc107033d48d624f86b0a467120c2ce52318f3a1ac2917c4830b4548b62c3824ca457161c2d552298e321f9a913c07900fa489612e82f4a4471c843bf52218f2e1aca90fc6170b0e16b290ec7890d49486e1c28418a433161c2d8521780f201f44e65215832a0762909c277075948461b58778a41f17543e7520d84ee0ad2905c4a30b654826078866b03ee3f8a903c56d0ce5481621287e6a4070e0c1d6520189521ada8ffc2d31ff147f6314860ca3f7173433551f98dd61f328fbc5d10b3d47d6344870ea3e708ac22c51f18c3213bc30551ed8c3647b28f7c4eb0c1547b60ca860ca3d7128c80251e98d1a00da8f3c36b08bd47962cf87830f9d478e3c086a4a3c305142d851d98d1a1a2c01b51d78a3a07fc2a5865aa3ab161c305436787f211721aac35506cd473e2e88fb4a39310843f34a758ea2034a114c7b10f9d0866114821901a5294e2ef866a947717343e749fb827616b24e6c34705e5) (q (ReplayFast.packedGroup 6 0x1c7434a84ed0e1d4ea612082a0a74f0b4c18853a5844610a422c53a380a6029a9d0c07b0202079c829539f8f5e1f324f5d39d13d6174c4f0539d8baa1744509539b86ea1e32884c6c722114e6631381daa72f188c2d853958aea16729c9c85b051546063309180a72318240d0538f8fb6146a9c6c0c901720fe41b8538b8b221e8a749c1af03523a4a9c4c3ff14594e1e42b8260a70b07bc2e28152a7070d1c229538185521aca9bfc1ed21754df630c8518a6f306bc9bc537b80fa08fc3fc537981b202429bbc043035a049a416c127105a210a9bac79d0b614dce31184a9246216c2464c3bb11914dc61778092a6df1c8496d536d857a3eb29b5c4230341196e104865aa6d320148765367847e4112832c32520c94d9615b8faca6c701a4157536180d24cca9afc42706314d760ca935b87161052993c7c3264d4d663c2839ca6af1a1c3594fcb8f563f2a9aac8f30412276a42cc07b10b11b8644c885a8dbb1b843cb86dca6a7003c25d53518f161e142e3534f89de1c3a9a6c72b014a14729a5c7230eed4cbe3e0932ea69311a426f528b83ce4a2a70fc5790b39381e48f895904ba29ba702ce051c0e06b470f4e05835e06a47025347a4be43b29a2c3eb06fd467e00a8007233d4d0e39086b0a6830104876933f89164cf64298806a6771ca47fa43e78f7e0f9c3ec53398e521f9a8d0c46323414cde864834ea66b0a3c41c8156a49f10bc9275333867e0aba998c3750aee437a997c06b00d21d24370532d883e1f9a7e5c42d1f954cae20e845aa653186c3f3532780d2019c1c583d8a64b01a4033838307a94c8e3dd932187fe1f6298fc06b00d24c7634386dea6371ed4923531980d2019c1e7406f90162244037444183c611023fbc7f705154c5e3ce87a104a54c561c5931388421052988cad10ba62b82987c23922130cb414548878a9e211e88488a49033148426f8489110e226a38bc68f0e2d205e3e187ec858b181c81d408f88060bac0478185000a004440c408f908e41744368817058a001c047530d88463f2a985c5f103114c260f8832f088d206618e8818a60f079c0808156a60b03ac0dd80a6918711fc3d14881864a0a3a39dc11102b90d2603f86f7047e411414588c310c60d24440873aa60310bc0eb91a325ff041c81d429d8f621eb414e8c8f255b18fc3f7501384324b9a14ec7b10f021e0c3d687850f661ebc97f8c45194e28a45138bdd0fde1fb431486430c821cb43ae875301a632ac8098c19053a107c2108423170a2c9c56b839b073a1bf42fb82e90352114a14ec38b0bde28a45138413082a034c2b4829d05be02743959304853b034c018829d03420f641e88219013605848d1501399564c043f1872b164e4ab40bf818320262b5a980c569195617bc98092ad164e0274982d1af1fbd4c062b485ef02fe060c56b809b235e493297fcca71452289c5ee92e30c8619043f6875d0ea6034c65582332602306497f8429084e2b5c593930383064ab297fcbdd194e4b8c32187ed0eba19045148a2701a608cc97f5301883a4bfe1f28458a5fb107492852fb89b21bea97cc1830bed4bde3dd87d2a5eb10743f352f38e924bc63e087eaa5df1ebc3e5512589a6449426b52ed8f120e7a975c6790d494ba63c1859ea5cf188433752e587be494a971c7c30fdd4b8637592df8d4e1e043e6509b8fc6426a3c3c7870b321aa296ec4ef0a354b6e34386b0a5a719dc352521da43a0e72968c72f257f19f437d52b9885e1cac0528314a49b187c2b4809b20261f8c28c5205892a129c01b517987e605e28a7c5df243d40e60438085229d40262ba878c9eef28040454f3981020214394827b062d2806040808506ba09bc187499f84de0ec24b0c0810106088c0e8408b811640dc4d98a011356267c4b04ef18dd21f324cfc7b31de2267c3e785d313313c2625184d29de3021c4cc87cd0f9e1bac2e889a3132e15848044eefa2f243b2500c02d0186280476382a09da718a432c4a0186d60fe40458961055a0954500827710aa24b2500c3f9011640dc4d988ff1402269c763c7490e464842500c9a306d6020404286e71ef23af41758f8492ef0fe4926443f8c3e4b42046c5611fbd022e046837d01160fe481b843f010e0204311897715161c7424e851a92ef248c15e8623256e29243d480810106102c0c188f7085207643f38457028e1c9c19f895d14e6236e12e82f0887f022c81b8923011a0df4506843f11b62a2c15e892915061f043f6872d0dfa19d433c8a7312df1c9c91a49298f6e19f43c648db810e021438e87150cea1a3c3c687b71505233e3e090388faf1eb43f644dd92ba048447b443f810e020c2ba857923662922204ced715150e0604380830c36183a1bfc7bb0fb102361fc8087010602344bb837f12e24adc4b4896f0702492431481190c1e184c3f2861b0f42236c1d5812112510e0604080830b9e15dc32b81ff0b3e04640e888db03523b1a1bfc08101060dfc46d84291e120dfc46d842912ee0204041896912de189c0ec811924910dfe0c18a0112ed0236045898f07f2023430f92bd11b6060c3d28ed311f902361fc8087010625c430a86110f3217ac3eb408b87f24a7c969843f1eee102446d89771de2022c96a8970811725a40c18579237617dc2958183119e020403b808501063cb430f898925a2260c15e84dd1d12) (ReplayFast.packedGroup 6 0x6bc1d0551da91a31b2a8dc36b08ad54661048452a16b42d43bf5517a9c621527f4c6191fd154569c087d8aa271f141ea551184aa1acaa87c5cd245d4e5624193949fd3127c2b186b10f3e50d40358fe8a98f1a1c3e294c69fd31e9c24f851d0d621ae43ce879700a23fa2a86c36b223d542e1b680d2a9bf108c0ca94dea9d719e4a7586fa960f54249638b06aa130974a1355078ace19baa81d249194547ee09091fb2a0554161d0839d0f161e142d086a30f9947ee8f2856723f5540e09091e50baa54069638be8a9ff07fc22954fd8ace19aa87cc36d21f153ee1f2894ca9f3158c3bb54f78ba22df2a7ac29b213953ce3dd87eaa9e309741cd54ef8f6e4252a76c597073953ae39687768bcf179c3e954e98ba22f5a301c41d0c05539e5cd8ba10cfa1eec3f5872d0df5539612e8854918711f446154e384aa4d5aa70c56d0eed537e30694dd8f261f9aa6dc54101a5536620e935aa9af1f144a65417a82e0b7aa6ac5d31585534e1ba8ee0a9a30cfc18854cb8f5e1f3a5b3cb6b16c62d945b385d52995533e9638beea99b3ed45a88b5329971b9c97754c98a6a19aaa63c29b0dbd531609093faa9870cfc22854c18a821dda770c25507353b467688ee103563a1aa5fc58f033a1832a5ed2c717e54fd62e88ad08c074fd43f7860329771e6c9f154b981120c62a5bc54b0efd4fee9fd85a0a917522c66654b382424792a00c27306210bee17d842128021404a5952e7a5ce1fbaa5ac5d1159d52ce1b08314a963188c27b85350b5616242c384f4a95f188c7fa54ad841251c21f6c7bf07d952ae27a85350a39478631184ab23c152a62ef866ca94f174c7da54a58bc60932a51c119213d52862ea87d0a93f00c481d549d8ba21754649549b86ea0e7aa4cc6eb2599525e2b280d2a92b152c3b8549385360f42a48c1ff089d523e19f8452a91b174c62d548b8b9e328aa44c21501a5521e14d86dc88ff11fc27a547f89064d32a29c577191d0bee17d945328fd5216090909ea8ff1fc42a0833928fd520e3e183d08dc71f04371546f88fe51baa0bc331282d51261289448a9031cb440b547f85ca00d427a547d8ba2325aa3dc6e925dd51e624f92daa8ef0f4ca3ac1f9021a0682a39cfb5157151c63158656a8df11c43585453a8a6504aa36c5610cd551ae2ea94698dd61f42a33d3590f99519633b939aa8c715e4a1b5461893e508aa2fc209036d517633b86e50d49507e1ae941ea8b719dc88ac3752229516615082b0a8a70d84a2954578412195aa2ac0e921a551162bb9444a8a710843bf84f927e951462bb91f6a89f17542d153c5a78a05ea817c7b1205d29e653c860ca89b173ca1b544b82424aeaa24c2430d65511e2e88228a88b04848fb544380b21472a20c565287f128428e543d9f6a2acaa1dcbf715de50e609092c6a86f04842cf427d895a09f435b54358ac6127c268543395f20484643543183e6034aa17c255074150b63c4942b82420e72a14c6772831509e09083a0a84b0f941e7542384e61ae2a10c2730d65507e1398318a83b0fe4159541b841206c2a0cc5772735505e19c8778a1330d9484c541584920cdc17254138fe21fbc3e093c0a823132436e540f86ba42662139098a81b1eec3f7540b820e052aa04c20918ad501e09085a285f718649fa82fb0fe21fbc3e0911f278150160f98234a8070d843bf540188424fd29ffccf5077633b29fec59f27f71e2c1ce53f98baa173c5c3539da73a1f3a9fbc57712514fd63f393f38f1e1fba9f8c0e3110d4c063109300811f0c84047505583d241528a0c0e32281219e0f4886680eb038c03a53ef8dce4e7a037c0e300dd20662328818a50f018c94353ed81be083a31cc5250c7149ce0719272a0ef07bc83b51b1864e46c28ccc1fb233145de0f69176a15b0cac85646d18a8a1b429e8c79f27a13a7e3d88e9ea74f1c7c9d3537781fa4dda9b8c04526e14dee031937aa61707ac98552dd8c324b729f5c0dd012107360fb81cca23f1c8c88f53e981ba45b285ec0e52179432e29490caa18307c4860508986524222967c61d259d4ec629093b0a7cf07ec9c8523f885a48fa9bcc04326f14d36313934ca477109491d53e58dca4912937c33b24dd45660fb9158a0f3018483c53e3883a10529e9c38527a547d638d91f4858b07ec1624f3988563ce29f0c13925c94f7e0fd9192a0231c248084fc5866e3f129eec05105011df616f833906621df29edc6c70fed4f6603d807d23a54f5e2a3833901a54f5619882ae928704ec2d846ff8dfe250a973c79b08252996118866c922f08ac97346ff8e4e245c391871d14d2299403f807d0dfe4b4439688eb244f1f043f64917a44e1cac38e8916929b0e2c1e84917a39a245a4a1c7270e3a25348e689428fab1ef43ea53d3883e104a410c8210006003c93b53d1882a106c2109010a23703ac88d53cf8f8a0f549e6c79f0dbd4f2e344871b0d654f2682790eca78f0e1420f8414a78b452c0be53c385d2443a9e0c54106721c2c3af47f7a33e1fda440c23f11013c3e02a814a9d3f17442bb85ca9d273a4c74f8f0ea77f18742d6430781da0c1c1b853bd8d0e1b62858c03b21610b1608a82c482ab20e40aa53bb84720cac14453b98b0e18329dbc1fb246d4ed63498036a76717543e553b188ca137a805c24920154ebe02686a309154eb61fb87d8a757)))) (q (q (ReplayFast.packedGroup 6 0x58c4315817f0c4e55e432b55ed970e2e3c9fc862b0cae49ec92481ff02fe189caf75557ab92580c9918423032a4d6caf695572646580cae495ed084606549ad86792be209745949331161557c69918423032a4d6c30d8855131e262cb0b87a12c3e1842af6c423032a4d6c5ac8b8717561ee42bb86790f1a0dccb0b55c9ac064c8cb1a95c92be257b4ae9c4230f864d6c97187ed031a574aaf8c423032a4d6caf6d5f12bda097458894a715fd57b67d885d310aa2f12ae4d3232c0658d421196372bda4d6c0bf95c90ba63edcb1c8b6cab9351a4ae455edabe257b42e98fb72c73317c58886eb23f558de211819526b64c8cb0196352c2e58dcaf6d4692bd958de0ca861b0f42184404389eb2c3d585e0ca9616ac6b108c6318b1d16f20974b1a817f032a42ac6355635a6b621545e956338e464c32b18cbdf21562f9ab17c0b5115618d2aa5c38b2a962532b16c0a12731587e30d8195084613acb0f95a6ac570dd486f562984ba4f92b13c17f03a958968558c5aac47120c35456218cf21e329eac41720164f52b0fc13701420762b0ec6790df9586e80d85472819586624e958eac2f108c20a56158a7e1922b09c5cf200558462a088c309e9525e2ab9496862701ac189560f82fe42aa95ac625032a4ad21fac3f506fd583623c84c2ac170ce416f560984ee0fcc7f656078a8e1922b02c3dd0755580e1c2960187e648faaffc2770d6957f60bf927aaa171dfc85a874f2a1557ee90286b0abf30a9436f54198cfa1edca0c55f78e5e57d61a3876c894f129c35a5591806a5642af9d5111f4957c65a594a716d957be08c81d4abdb3ed45e855eb9f6a2d5aaf4c54b0c521952af3c72d0fd55796a238b7cabc71d3c2af8776a9db53b449455e1852a1b7aaefc2432b3d57763fa88830915576e9ad817f0bee576631492e2abaf1c849ab55d58e421ae29d2c3f902f9061607e81848fff0fe49d24185830a41743ff54fba5fa402c3e194faaba71d3c32455d184f21ae2ae7c7b30f5e2f32ae5c3750f660f0aad9c423082a105cae583912b65573629c84e70a25572e04180232b5d572663490ab18c1564601885912b21571ead38412ab6756ccad455c581061052ae1c5d52b7557060799034ab7f08a47da896aab7b179497b54f38a7e1504a7955bbab6e1f3aadcc67d0e5e1bf2adbc7b30f622d32adac7b30f9556ce06482deab631164154845aab5f105420b80852b4d56b60418085082d56ae2a38fdaab53108cad3803703221052ad3c391072600daad2c08301020762ad1c4232ad30e2c3e195690825567620b8415010a1e6cace55a1a9761fbaa55d4ab0a35567e19882deab3b406420b959b86721fb2accc7b10f662f52acbc6492b2b151c3f65593882640443d1484d824e213410752a38f4e4a8aac8c7a707221a343d1558f8c4a04ecac6c5e30b65548e09d9522ab171f1414d86870db556262e685b2a9eb1f14a7a54eba9d60e6aac3c5750b55561608c942ea8f31c9ca3c55838f4e1c9c986558182fe17eaabfc08905e555f639392db89524b6aabdc3472a3d55e60ff81d4a3ef04648fb55778e5a1db2abac3472a3155ce374939eaae30d1c3b7556f8d0e1ad2ab6c2ef0741552625487272a9155ae42a8c00a8271074a0992e6aad3402c84e52e184ba4b82ab3c5cd0fa155963d887ccaac706e40d05561809e029aaafc4a92abb1c9c358555b8f725192aacc7252391555e5a294e5180155563f08776aaa753945f3555197ce5394599554f8f8a1a4c3d1554d809e03b405349438c4a250aaa5d00b0825552634686b0aa7f1ea4391862325e90beea9f82faaa8f1e7c20942fb85f63ff424e95458ac61342aa1c48325d5550608c92c6aa7f0beca9ec587294954ee34682670d654d669ac87ceaa731a3413586b2aa6f120c775553587d2535aa99c5e30b5954c69638fb5023217342d6552f8ba6317aa37c72128dd54b63908776aa4f1e6c36f54ef8716106aa73c33f29fd180e2be8c6285f7180c17d94ef0fca539aa77c60305f6158c39194ef09ea11c43f88751006a0b7ca9380210a3a434405354ef8a821fc25aacbab174653bc5aa552b8af254a62bb8c90aa4f108c97354e78fe24b9c2a0875129ce13d281ac62720690bee39182faaa4b17342ce55238446076a34ec69d0f1919c60ff8670a9af0a6ca6b54fd84ba3ec2a75c3730825539e01a82dea9bf13e43bb54bd834200c416f52bf8baa2fa28fdc25d25553fa607580a696cf173426a4b078f1e1e4436c4aeb8c3e53f255bc79b0f3e1b62301c7230c052a963c5839e8c07021c17d8619297e3fa430c8a790c061fc43a884e7010e2a944ff94e6954b1fc439692f309b22a9253cc19b14f12a9682392bf18ed180e30c94bf05f6021c7f4861929be4b8c17d8603160e2a9454e8aeb29ca2ada583c6190fe21cb4a6f84d925e6411c95f8ae88c070bec30184d916ce4b8c8fd8121160d47ee09092e329792d9e30c87f10e5a4b8ca069047024247ec9638bf68c074bcc3018b9d174650345b354e781a653362b594cc96cf4fbc5d54603a5e6136430187c70f761fac3968b66a99b0db43bf4b67a08e539a301c6030c324bcc26c8b670ace19ac2e692e325e61364a6694eb17412d9e5b38563223e1ddc19f872d08a6411c1048b90aa4317545c9551f88a6547c17b51e98d721acc25691e8aa3f) (q (ReplayFast.packedGroup 6 0x3bc0e9506780c242e2465c06120cd145e0f191a48a2b145c3f0851480df01bc7f788cb0026001493b528b80f64a2ab60d6c12bc955b6ab684529d6f11341758eb6add71854b75436388b60d8cace570184e64d5a91ec42b247917ae2b085eaadff1f043ae87ecadfb0a6436d56e78afa4be25fcc6b12a7648124c0c42b0fcd17ae4c08bdb17f2187c33985eb045230025fcc9810b9a19cc30e96e725ee30025e7c6430cdd26065e789810fdd2fce079908c930326045ff8bf918022f6c3d886630cca1f3c3e696e70dd62fccb7dc4a309ad5be63f683392b365bc620b811303412fe63318bcf0fa526065e787ef179e1fb4321898313025bc25e7c7bb18022f6c5fc9447179d5bc61178a7497f31eec60096f10f321eb43e08bf90f9e4fbc2e68bf32def128c2d556f58bbe4efa228c34708a129d63a78a74ade3197c30e8bcf2dea260c4c087ef0fe250345ed87ad0f8230042e88bf9043a08bc069874f2de15bd63f787f1281a2f6c3d687c10ea230042e88bf92de35bc45ff56f389ce182ab78c6e90f955bbe22b96ed866a4a0a84dc7ed066a426a532c5df14c95bae31f866eadd3107422c56e7979e17445ed56e58102021c28d56e38106021c30856e187a60a941ec56df88661132b6ec5a312695b6e3cc879b022d5b66345849b0d61023e06d808eadaf0f3c15186b32dab1e7c3cb83d2ada70a4c12956d19082201a369c6d30f455b3e1f482b4ad9b1f1436f56cb8b0e162c81d56c9827608942ef866d03a20b142d656c7a52632b292cc38324b15b163a387109e973d2c75e82ed1ef15b0e2bb8b86ad83108cb4856bf85d21132b5ec7410e215aee39086b2a93f527c16e56ab810e5aaab5cc1932d015ade19882e0ad6b0cc419a87109f070cc416e4f499e923aec1778f82a7d7011c9f556b384860b8ab58c38507555abe15e82f0ad5b0af48e956ab88e200dab54c0fb02a55a9e1b28318ad375a6c57e56a5837606fc0be55298c0654a4635418f831e1832b51c7c52d261e8ab50c03d21d95a7e2379696ad3b0f5408887a2ad372d7c15e8baaad331acc3cf83a8826304c401b5697870e0e2401b5693871a5a4ab4ac1fd02f55a4e1c7803686930cb41a4418b831604ac10a81d0ad2318843f3568f83b6076410a903aad1b029496c568b82720ec2b44c7a107a15a1e1ca87a290430194410410b8212042c3d15685871e0f42a44c22129115a0e3139194a8431a2438f942090cf08fc43353018432034c04c9300ad03163c306567f8e3e0b4c21780a504e60c5a8d7c54309a93f7e7ef91af09ca3f9ab3ec4fb0fcd59eeaf2964d8c425932b3cd25502e92e9637386eb174959c615b9670acef065430856758f3216aab39c2551dd559c626c8700acdf2d0c12e8ba6acdb19ac3398641043159ae2b684d4a8a715e4a2951e787de479ab30c7a12cc159a6ae483a8accf037c8765665853a1f3ab31c5e9240d437e33c90deacc318fc8f6565f968e09745d6565d8ac2596e2f484d6acb3226445145e78f7a179ab2bc423031a1052b2ac7510fd9594e9f28c52aca319043f8564f8cf24e6ab26c2252c97158488156498bd64bdab23c2b72c39180e2bc8602ac8b158426a564385be104ab20c6e50e5e568aacdd59b082558fe31285acac7b19f437e563b9f6a2f5ab1cc48309a55236a4e948cac6f04642d656358dd62fb2b18c5cd1f694ed634893b4a2171c8c24e910aac4b097435355e18d265782aa7d54f006d561e2419586ac47125c2d8561f87f21162b01d3232c05583e1f1951aac07174c9fc8b6cabe3174c2ea8b10abdf0fa415855ed84ba0e841cd81190f12588c2d855e790aa2c2aaf2d6190b0557261328275006d55e63e2829b0d2212fc36f54fb89b217d2a53c3f923cd1a86391851c8b071a84ac185832bca17e663694471925160eaf286a12b06108cace817f032a17e4a5394fb0b05529e2ea8fb517c242ac5eb53d58f621ecc5eb45f9ab061a84211959d032a05fcb128c648b075794ac186a10b06175421185f927aa511c64f53d58baa4f543e1935b24a205fc15b94470f9e1e043c1957919154f562ea85848bf3108c0ca935b0b0b3ed41148bd68b0730dc21194a718ca580c5b8858317964d6c0bf96248b0731e458b89f713ea27c43d9837510aa3ed412a825b04ae4ccc21c843b27aa05fc2c18453067e0d1c88f8c7a8b07082c32785f70bf216142c195c8a7ab4f5480c5333878611341419332a94f108c0ca935b18b6529c5e555e58d424c8cac18423199a56740bf8195197a42ac65155d3ac1e328aae4c4db20a5206e40d854eaaf317dcabc86fcab8717547d88e1f0d461f42ad9c7810d4d15263ad8548ab474aac3b682e92c3955e631495e6aad30adcaabc72d0df91a86b0186a12646108caab95792b4655a4a238b2129ca2f52ad1d6030d424c8caab95e52af34c8c2118cd719362e64abc956917dd55e62bb86792c55555e63a8c590f621f348fc86e718e6233c63746a1ab921a842ea95572af23ec412e8fb5288e51a458095d3164d55e6b0195c90d42108cab495c2aaaf175421181950c364794b0b81190f42076430880a109d656ca350d5c92c064c8c21195572bda1a842e78cad16520974775956b8b360e82350d323084657b4ad195512af2387c33c86a12ad555e6aa885790b3e0464abc88552c560974594557997be) (ReplayFast.packedGroup 6 0xe7257dcafb16b60af45d142118ca20842bbbc05f01c20c7405a57758fc21f8c0eb5773806a00b4013801f0846571a864d0c921855dc63758ae8aedf5c4440b845d045a29d2bb6c7a90c2e1f9a426c0fb03c22132bb0c6150c420682b80c0570b555ac639497009e0f1a3cb584e97aec23c1c74b576b8e4e1ae2bb4c6250b615d9e1ee9170aecb021419c8bf2aec71f7c3ee81d4aec306bc74b575f86560a32baec4eb09015a263cc9688aeb71c2c16f53db8a624f6a99fc04108ca4cfcbacc0d721d95d5e3af85470fdd5d5619c82e49dbf0f8c14d82ac9ab3188c2d94d138dd64baa688cd131ab206bc6884d13835a06a46894ecf9d023b3c0d58ede9d2f3a5c0d48e8a9e0f06b4783575394e6248c12e895caea304040a9574f8202061aba6d29105b95d2e0f0806cae9317bc0d050c9a1920d32ba3c32b11795d162348529096d5d0630e9740ae8707ec0cf57418bbe19ca744c07d00f63a22b9fc6ad2e514dee192937a906f39dc7338e691cde20dc738573d998e31dc2ea8cdcae7714f423b84c290c71b04987886311721bb2b9cd1b9096e4116007801520895cde39092109ecf1c6c7b353938a661cfa9bdd37b2725471621391c4ae6b41b43fd857f2d515cce27791b2a993185431f860c8c7b18f4a64860aae6310749e9881d08ad4cde070933721d95cbe19d93a8ae5b088c21494a6ae5714842a8572980b20a02b93c71924215c96b4b8037025a0eaa3dfc41f075d0f861f087bf0fb15c8e13b868707525c863f186b2a1430f7c3e18383084a5c4c85083d2ae3f15b4b2d5253828e494a92cc7ab24b15c76311851cae370adc186571184361172a5ac42504ee5c42562d4b515895c6620e841708b607cc5f957178daa134ab8ac7d507f60f9c7d582ac84b7096c845571387b640aab88c3db22e15c1633c97050d4d5c3e213836508b55c3602c96aaae17019cad7810d006d5c0e2f88f18ada31b1c3608f96abfb0b6416595e4a0df07cc04180f320dd207e234852900ca01fc0f38827103e227c83f881309be42a40c18094a1ef03a487b53cf81d20d3c2a888a710ed4f2601e80fd0352037c0c396d121d94ee60f785bb2d514c66297914ca4cb148c2df914ca4bf11dc7fe92650d1e130a89bc085066e034a872c52908d212d283cc0fd03be061a831c64f03ca4fb27ebc10d27cd20ae01e882a9f4307bc89b4f9588c6166c2444f698ea65c0a7b3c6890e213cfe1f293189e7b1d0c3bc4f018e861c4277ec61727713bee8ef86569deb01a41584ec38e4a3fd270bc281055d296e21a844c9497037c83c803d2791291612a82b08b971a3c4d245c991223fbc0a94287a05e25ca0a7c7bb149617247eb8973029e0a1c2e985cd00ce24dc0ba93cf02324b1c50f87c512d517260a782870f3217344fd89ea850f2564525814f0b9a019c1438fd702ea04643e184b3a58e262a143c14f0f3228b42e689fb2d71053e52591c70b964c8c4ac8a5b1c2e4c8c3cc87ad12e65c243e08a7f0f86262c7618a090aee12c425988d300ba195c9aa8203041629142e4814f050d291699187c313161eb43cd9707135e108c76c84152bfa2912143c287050a414c2ce804d10a93b663cd96169d874c8c4b985e313f64d5432b4e17a38e4c8c52587991e02471c2e5932314b61eb477a8a0894b7471c9918a2c8b97471c2e587bb1459172e3dd91c712e61f0c4ac8a4b2e121f0453f862b148a18bc31886290f5a1e6477d85cb0b8a12c452d898b06ea25cc2f1817102de28241e3898b11a6019c02e8285050e3b6470b8ec3023a048c92f80729db3262c469806700ba4d5410591ed117a26bc4028433218a38722e5d1c712b2292cb8487ad0f323c045048ed90aee3bf42e54ed99e0228244c5897300d601a47b4817102de3b648f689af08663d9a77ec7991496471c780898b07760a1c77e4f0192e601ac2f189fb26aa3f5c79f4efd9496471c4ac879900d628247d088d312e601ac0b8816f1db247b44d78f3d1cbe418c8454ed980d64d5447981211db13bee4c5806b00d2019c78085e314123e5477e8f5907763bea7cac57706ea01a403385c521ca3bca780c06b00ce3e542e28f00ae134c8c4ed5533a05e26ea7c7c255055d3bee03580671df617147c7458181f616042e449fb8c4a27ea525ca4b2a66471ab5ec183215554ce3e089730ba64f3c50f54a58c4a04eca9953cf80d617344f584d309464fbc50c500d8bc6487a781c6f50ebd3bd62bb85c69497292c99189589497292c9918a2d141225cc1fc924900ce04640908173044623ca52dca7f00d2019c77a86c31e052946312900c94971e64a524a1387f205ea4b9ca131496294452d93cf12e5296e0348a4b14a201ac9918a5b0f821b7cb5e8fb494974c8c52d87b10f9a4c8c52d86e714961aec11480290b9a27ac2519124a79f01ac034806707d24f3ab83c37d08660f0ab82d61d04aa0adc18851dd88424772b81c06b00d21b724d2c71f13495af63ce85cd049a27aab5cc9eb1412173c52d560588560e0cb0250a38472428c9dd541f884e507a8d8c1e923615ac638c96bcad070294b41568b885a5a2a8f3c42523cd59de30d9676a217188c885427d8e5609f2a9cc729284548063939200a74f10849d3537181b64dc296ec71d25b9073607581cca4ef186cb5c522b8e5254e28d2c41f2d6142e630b922a83a7))) (q (ReplayFast.packedGroup 6 0x17c431d88b11132137abe5ce370dee391abe4c1ab041d5dfe0428e4aaa8b1f14bbf521b9cc647140454e63810a020c7194a018d76395c04280830f82397c4678a0126462a2caa2977f1cc64714719808a9cc729cc1cb89df1cc6399490d577f85361b7c3cf83d0aa8b397c5458a73072e233c35d83f913be398c73283e9243726cc0328087010201dc0428083131e4a7c2198e131cc2389c70e8e4d0a5211a408082c3096e22343fc8047008a3baa732c0850106108420b4e6393be2a4c06180b7003600b41b8892305025d4c1a38e309c67107420b4a01919e1f049918083151625749e38e3314020fbca49808a9c671aec4ef8e3307ba398a719c083278e26cc0328087010201dc042898f253e10cc7098e611c4e3874726852908d2040415e82c3096e248c446826f0ff201147194e638706030c05b829b247a0dc41594e49810a020c20f921a9c5f18643074e0d9c1a38bc1778e489cbf1f04347977e9caf55149918e570fca399272bc0831c5202147278d01018602dc3e08e630e92397c7328a9308061f8c4d992f52392277c1b88923068e395abe3c4031cbd39960418e29010a393c011802f0036397cad784031365398e0428e4f010e398c73286d90dee1a3c545408d810e02040465545af8e4c8c53986e5152655140438081090612742b18723141a13549be85cd1c3e2922be3ca8307fe39628f4c72723d1500e3f19402872b00d40198394af8b09bcb4553758c4612a49ba9200af8700cc2c69743a3665d0c30557c1810a021c8a357bf885609bc18857bd86f6046c1ce5555aaaa19aabddc7691ae55ee6274870eaf6f1f6c3bf57a18f4e1eacbcacba517361ba45cf57938c123f6abb1c0e301c236eaa66c53f0a8e1c3a903c789073522a644588a89a2701cc5b3d0ef21c92b3e1b0911e95870a0c157467b863e0a2a10ac67b023217340be83e902ea08546b98ac3035249546b04ac3842a342401e80731016214410a8d731a1204642e6817d07d205d43d4976324aa2b3c5618d610baa077c9f64a2b898a37823aac7a70f4a1eac5d0812115dd1d3615082aa8cf71d343d28755042a1e9c3d5979516ce344c2cd85d527f228ac5178ca3023a048c35586a504b219ec3fc880700e63422689c2150f4a1ea46318dcf07d24b345e24b678f4e1e3c3d287a918b2326c649859b1a264fbc64b8c9515ab1d4c3f647558b9a481c332875509ad239e07190968eab239c112864b042a2d9c684803d00e6202c44285d7090603443c8878f22620a6436d875515a92d9e903866516cd2b3e3d287ab159d481e2e687dd28d9239e2e68225043a239c903866509ad4dde01784c291cf1734112821d11ce481a56ac2150f4e4ddc56892eb15a94dde3d387ab02422dfc9758b82a40f5e4c3ee87a90f5619ac7dd893911c604844f248e7af36087447391778cca1352473c7dd00d613143358543236e5e84069474d842a17343ee87db11ce44842b692070e9a45dc33584d50eee087403596ed236e5e82567cb870f4a1ea4631812115b127ae573812118e9239e10a94cd0b9a04643ee87df0e9a342401e8073100a201c419904b159e45dcbdb89eb01060204ad284dd1ac2349c0d693770baa239a4f5c7a50f52034c4f58a2caf6f07740fa96a91aad45de3ed83590ef20ce419d8daf1b3a0acc6ed917702ca355a567c2151a1200f4039880d10ea17343a694cd0ec204640be81751ae60fa4033929f159e034c1ac8dbf217a376a567c2151ae6173408c817503fa5d8c6ff864f159d5ed62b99796af67033c3ed85391fc55ec63d387a50f525ebe63e8c870dca3202bd6c22327495eae12a908aaf4f1e9c3d497a72f531ba43758c76af4f1e9c3d497a598f65e8e3738c7ea99b1f6ca6644dd82321f743ef87a50f521eacad284dd14195e863ee87db2f3f021c28c474b95e61b9457c42158b9a04643d387910f1e1e943d487ab0e962e1c6318a31194628b40908ad92ec60854bcf8caf0dca32a4bd09489098213545f986d8af431e943d58b870f221e3c3ca82990db60cd484e82af29a62f7abcfc7a52ec628b451887db0e9a5224bcec3590ea21de23a6c7db0abe1ddc2a284d48e970464bce85d50b9a1f743ef874b0e9a05f40ba83e924aa0754b258ace8e9b1e9cbce85d50f561d34375949d16fe08940908ad08e9b32645c2822502422b5a3a5d79d0baa1734bcf87dd0fb61d2c2b68225045e087433597931e5a3f8a3a5c7a70f221e3c6498a1712e62b3c3738215044232543a5855f0e9a5bf4069579f8baa173408c87dd240e2b3cbb1d76302fa05d41f49254af3b1e9c3d48c5b0dd61b9c63088cf18b948263ee87db0ada44849049206a1e315c43bf50b58fba1f7c878474d8e9a2fca3a5c7db216a1ddc3a59488af371f74bccc56f2f2f08bc3394f9580963e52bcac7a50f523edc6574acf8f521eac5678b7d02423162bc9c7a90f5627844708121126d5bbe0fb81f32b41586eb0d940d20361074b77579188224f7cac956efadde5ba2bc7c68f0ea61c42a68c4331f5a113415b94d0af1b1cb4b0e578b867e5c1223dc7a9085e11eabc4c2bd1f495e1e23e860509e95e163a9868f0f821b6aa49c38329255e0e8d993b70c155e0612e92deaeff1d4c36c577d8ea6205a9afc2730e524d7abbdc2730e521acab7bc6232ded5bb62a396ecaef307ec20a4b5b86f2) (q (ReplayFast.packedGroup 6 0x263c1be843307ce0fcc4c787b70186102415c802d05424a7c043808305623bfc13b8a730cee17cc524878d0aea46ca15dc40905720fd454142b988120fd435d84091c920b040408085136625fc4c782b90dba2adc15d808b1246277c219871715160af47088eac8e2f021c04287169c2300ec06b8087010a3dfc8d68f7c85770204042826f247a0a9c18742b9858210244bf8e490102021415c842b04de1cac18b42b9a53e263c4d9805f018602dc0438081010a020c045892313be10cc3a48a9306e20d1c7948f6b1f0e3acc7c48ef905760ae4294846901ae00ec9d0497f9c9226cc1ee8383053648f4b6682b30562248c347833f04aa5abc5454409a646384420489df07c65514991897f12460214708840913be4bf44d983e3003600b45418e1706d60ad414097c12e6e2a2c3968a018cfa280270bd323150625fc49180851c2210244ef92fd13662a4c3728a732f822a2c707c67d0e5e280615e86fc92ff3844991840913be0f8c040835d25924d7c1598a9314e60a6c3728a8288133844991895d01020214500840912fe0d8470789b28813384400d802d08121f1414d931d050257ba204c2c12646248c50087611c222a0c204869b2f82385c545833f080a26cc15e8e2088134c8c500801b005a29ccba9828108124c8c4918e11010a10144d982bd1e861afcb0e4e2185e6387601d86f32eb222e44074e17a6462a0cbe08a8b0cfa28043908e11080a26cc15e95570ef128062248e112646031406180b7010a020c5498a0112460dc41a38e1715061b9453997c115161d7c3978f73057a53bc4d94e17803600b43e2829b263a385a500d323152638442248a0114e61b94541829b0f8a212484e4a019c1a280270ac081010a1134845833f1c2709541874e11a64602140418e131c2223dc21184169c23384c9918e11131e25741ba80c30046021c017801b010a020cad78e6508361f8c3cd879f0e2a1fb4bab839d0242215450692db2ea5384e99188b113be3844549898f136610cc7099031086625740418e1d1c2a3ca270ec081010a0d1c70789229c270b0499188b113be263c4d984331c222a4c4ae808511ee384c70e83472572248a70ec081010a3dac42a8eb3258242c2709c9df086640c2708d32312ba22c44ef8e111c2626cc4c7836112463eb415e8a8b2f8253945394e1592ba060c52492b728722832709ce112b5a1f8c3f2808701020214041841b0f36233c8af87ed23361462708d32312ba263c061802d119e0a8439f4e0faf560c3a704c081010a4aba40fc427083a022a1f3cf310d863c6a161c72707cd0b06160934505850f9e24f96e48653267415e8a3e85870ca41f38a01103e0b04be0808515162a0c4918e0f06520f9c50089232f822a2c160840513660af416182a52efd0f9e40f82c106525f0406280c3010a020c70483e729b20dac1ae8a8b150626cc3af8a9312460af43978e509c13382419482c1268a207c706836112462a0cbe08a8b010a0a8c707ce0f057a10144d94e09865238343908e089c1b030c05b83711c171ca4a304e09893e1ae24bfc08501060e2c7fc4905acd608d240fc2c1298e0ca2160c3290582207c343977b120a398c06180b706e2575c1518e20920b1a1c482977b01152416343977b018602dc4678370903f0b0419497c101860204042802d054238244588e0d1c160aa44bf881f1c1e384417688fd11fe38e44824e119c6a1b0c7164e0f9c9e1b0c71b497f810a269c4bf89cf14ee245415e84331c99383619480b70186382416088b106e21c8404280831c7e106c3cd879f2a29382e061802d05420dfc5418e3b0d863962704c32905825f0406280c32ef60d843cb875f0fd9207e70a86c31c151cfe1ba8ee1055d0b0e04080851c1a0b0c70482e91c1d0b0e17582ed1c610b0619497c1010e020404280831c564c8c4c78a8b13be38fc39f929f136638a42198e271c9a384c7308e551c3a0b0415e82c301b6207a39fd7c10102021404184171cca1cfc3f1892326ae0a947258e1105d6394a71fc32913be263c0618085005a020c54182a11c7226cc724841b082e25743cf87e31c7b534c3594e399c5210cc3618e3c9c5302140418e4f2f8e38a2711c3471c4538ae04080851cc6022c39484270629388e15e8f6a9c431a1c3e086de9c331e7cb904a018102021496548b187f2486a424c79b27991cfe36e80850106106c9e895268c7739b43518e788b9329cc3728a9309bf1c8c2b1978d0eed1016042808329dd0ca60428083065253bc1948a011cae137c35f934514e626cc3728a931e5a3b5c545863b0b921cfc06080b7010202140418405057a248c964872506c20c3cbdf831504aa2574217823511ee38141cf473f810a393231dc0850106388c15e8acf12451726201961c89bf4d1454143299402395c061802d0542021c04284df0b9238dc71f97cb1c8e14a423486bf06521cfc45f907b096d137e26f85c98d864c8c54144df80560304061802d0542137c0ae8e1889bf030c01682a1010e38fc23485290102382c0418e21010a38dc03280c5018201dc08081e709be391471e8327080617242df8e430c7619242f781891092417444f80b509c6036c06e86f51c72466c720463b8cc2198c7208e2b01ba06ac82a45c9810638840f38101010e38fc2e490e489bf020c71081e7010e38fc23485290b8a) (ReplayFast.packedGroup 6 0x28fc2f34a4f94ae1bac5274a3f9f6e1baca4e4a359372020c04391b30c321f8c393872b2b4a247496a8083010a1e8420c80c1016e08d404583e505365a224dcc08701021c8c4a4c56326f924b6194881f11cb1c8c79680c1016e021c04085632a1a1464313823491bf021c88548d784aa3ec240fc08d1c5e2904374947914790ca604680810106074440f893d11ca3a5471f88d71c5e2904be086e9147e28f437c86872ef6243419488df080a25c246fc7b3258e0dd47da81210f1a17344f3857523d5235e40f808d11ae28e437388cf1479235e40f893d011a235c46f8a110ba638b451a48df8102020c0e888e51c86177c51a902f1421235e040808303a223944dc89e6903f020404181d1011a4adc72b881f2f821c8446f88d7126a253c74a892d1263174449c492d810e020496a893f125a24c432d854b26f924b696488f9057a24b246fc0810106074404689491c0a23b4a6592b711be17444714e05811a020404192b7018200ac70289fd1c82532c74b85cd1c9f0fa40ae81749c0b4adc4dcc1211c81252604695d704aa020404181d1256e395472081211d2e0fa442a8968903f020404181d1256e0234727808101064adc72b808d1d2a39844a48121023e27dc37389fd103e38144dc8073100a3a5c432905707d241944b487b310aa5394ae584392e0e09648544949811a25143738949103e3a4c498481f803600b496494a706d60a0476f881e9d274adc49a92d525e624fc31485d528ad39860468e61256e24d4a2889389cc3395c95b808d1cc227dc96386e712d227f41f4829b05660ae41584e61a8a2541450e4e57a56e020404181d1011a395c7288e610dd62514474812125aa293c9248a1c9cc3020404181d112aa39844784e57a56e020404181d11cae25544788a051cc3048496a8a57249228a272bd7c1256e020404181d1011a031406186e928f21d7c4768a7713fa252474a8e3f0dee0484768492d925a021c0428083082e106c3f287a10c21395695b8e4f9c9e237a729c4a32add38e63938e389ca3023450286eb13ed2476046891d14d61ba4531491d923a0232727d44711c53936212971307cd392e04080850e4a3a62723c081010a3a62722c8e5121a0ca474a4e178ac6385a721ce931d9d38fe043808101063a6c71f8f0b035e3a3a720c721073a1e2c1bb83750742095435c84830b42265c20289689c7f021c04080831d363b2a71cc62309525b9271bc11908460e741bb83a1134e538c70e4e35a6b20232718c08d12aa1bac374894528f22522717c08d14821bac51c4e2d8c3a17749054e2b8e52507a714c081010a454215cc01b005a0ae2713c08d1c46251437388cf1291388e1ce8377074209744d14e21811a272437589d89c3b02344d186eb1355247637386eb14f5136e04688ed0dce23a2204c08d123a1bac48942b986c20a02046c08d08124adc06280c10c92102470e854b0c46023426d8a5f256e292415c80870102006c0168083098a1324b0c85b3232a0b0c51888f7028218ac14097530cb23a840d58f149c3b021c040849d0a29102626d80870106102470e8e2f1491387626d8a0d010e020470e85150906023426d8a5f2c2628c270ec4db011a297c2a58a310b9e18ac32a44098572031401784090985385e0438081093e1452204d479081138569b78721098a1dda204c4db081229ca708c72329f1102620484db0f8218a40468a5f141a0ae425780c50182021c0418a310c92173c2bb8e11131e0a6c36d879d236538463dc85c688131f0426d84091516023450682b9018a030404280830daa28c43248e111366106c20b87a10fca5b8a708c5770cf2021c0418e11213a1e848d94e11931e1ee4706c37d0f19102626d97c11dae29cc54986e508122a0a6d4c79d0e2925fe15e961c8bcf48ccb7244db8572031401784db09851726137837089b71ef4990408d85720314017808d0bce130a046cf2d01190f8620e95c485831c941b08778811b0f8404692bd11ee021497e89b325aa4b8c52486292dce28c2046c2b905820f842048a8b13be1f141d98a930d76030c05b808100ee021404194ef13664b543f787ed149218a436a85c9086e10d44bf808d09b6248c1b88347057a15847b78ea91e9a0374834497f93be2a4c06180b7010e02144bf892306e20d1c15e8f6c92ff021c040897f24f6283430e849d232925fe04380850806060c6d488f7085e18847ea45c9811a172238bc72b1f9917264ef8a93018602dc042892306e2388a1f0c2c107c210263a9871687c30b0415c80c1005628c40ae83e11cc6022c046c72b01190f8654589df131e1ee4011802f0036020c3e092d5149215f43f686d507c210cc4d995af0fc602321f0ca9313be030c05b8087010a020c1f0892306e20d1c77c8f6b1e523e247a983b90df217ca1f0ce6513660df470a895d1e72588453942c1857203149bb42bb86c2500c70442b988120aec1f082c108120aec1ee82b91506277ca5a842514e61b94a8d8a928583102415d83dd070648f415c8e49010e02141f089b31506248c1608a730dca2a4c8af8a8b057a1722160c2c108120aec22483e11c9226cc1ee8383247a248c34d97c104ee2a2c15a82bd067e383417987611c390aee2048e4905760fd44d942bb88120f9c15d83f513bd0f9e7248f7685770ae4061802d0542102404182bb07ea))))) (q (q (q (ReplayFast.packedGroup 6 0x179c046827f0046021c04088ef126a158c28a84831262400c49c48efa9fa09741cd87890d52120cb8f8a1691bf237c13f45e79c92023413f80230dce179c46789a68bcf0fcc0468409004609fc0e480871dae179c477867911e223f43d9837d086644e42f98f9091e30af426f48ef810224644c184331d6e3eb22f3c27f011a072476b80230dce4f842f388ef14ee060c51292f3116315f495945e7811a102401186e704fe179c396961d057a1d2448a45e79c2209fa26dc1470bcd1026567827e804709fc04080850812251401183611c120c3c21082552116268a011c27f010e02148af8913003600b42048281128a136c4e4808d04fe0724011802f010a020c53388b112fa1ecc1ba93330866233c4d18a632b5e106c49487e50f4215e4a9889f691630fa415882b505360cfc53180850106114ca6581ff0b9a53bc0be81191c45136e204827f003600b496483f906d60a0415a44099c92268c13f81c9081239348f38119027207fc81988e8881339244d1827f1c96244c1f98081010a272420484db12fa10cc75b8f7489b70fcc1c19482881309fc725891307e639244d181c908120a6c9f084db0306020404280831d163c7c17682eb1e220a8c79344099392268c0618085005a25f415084331eea3c1c15e8a6684ff023413f891d11e21bac2048e4907e638744588e210b920a0c14d897d0f665c1a2e4c0c3016e0ac42e482b2916309fc204808d11e21bac72681411ca2511c50e440984fe24742048e2107f2258414d88b092c3006c0168996881309fc04688f10dd6251448e80c3016e006c016844912c210241408371068e0abc141829b12fa0dd43d98fb508a60e742e681ff023240941e3496184fe023447886eb123a0204042896104aa0c3c19f844d1cca3874219899d12f9258613f80850106422c70e839b06e63fe2478c9b912aa39244d5808101062814478813927c225840e8898913b207fc9504a059372255472489ab04fe0fcc046891d0d76072404080850106060c7458f1f1c4a00ec039880520ae41945148f19288e08a414d8a050b9a4a7c0a09178937309fc535891d137223c452b8a05147a0464963898907d20a6ca1782b094af0234527c1212a0928f613f85e3137223c40468081010628f471083f91dda05f41188a570ba628a251ec27f0bc626e40468a6b010a020c51e93bf0aea1e8451487b1083626ac1bb908b147f1a7c3c64a3d8892030405b802b046a279e727817c937309fc535808d0102020c4dc81d1044a28fa4dcc27f011a046409d95051ca1265e15982b106ba0a0240fcee126ad0aee14d82b284ff5f0413f9479103d09febe081c90bde0204017808501060aec393849f04fe52acaae89ab0fca1e7c20c492d8906557213fc2bb011a1c9c0e48e39140a15e4a3c849f14f609fc3d7867d220e38c215dce0b011a020c374892d0576265c4dc94d9116126e6a3c89a6932f24f412a82bd2d5e1d94476c6fd0cea25ba472c41d2b390aee0468e0b125a1ba406180b706e223b41a382bb11c925c612a893d893e5daa496c08d0dd251e448a48eda8f2273a472c08d1c62114c0ff86e91c720204041872711ca189c0e88e3703ad2396be080c50186021c015801b010a052ca3c875f13fa23b40908ee491c7060cb56481f811a2a143748a768bcf10b431295a48393072495b881f11be07221c0c1392b490ca61ef920285770fcc90641c9811a021c041892d127a0ca408c81c9103e46cc30c85750c1e18a415d8e511c42179c96a83808bcf179c32b87e304121f3cad287b111c50aee30c82c283930724724808d0102021404189b91c2e28e437388e5147a07442b182bb1e0e391249ec1c921420f9a496c08d125a4b5450b492d903e02344dc8f2d254d0ca60438081065226e44f38563245e1452194c1c906521f8430c897104ee38ba194c081005e0ca471797c10e4e127ca554329810e020c8d9857506521c9c2cf8e508703293c0464329adca120c16185a31ca1072604380810056006c0418329023207241c0814b2eea24b430d81d70c22108c3ce89b9011a24f4498909f132e17444cc4931926224d249ec08d1c6a2554b6e86eb09061ac44a2492d8652046449e942f127a0ca408c83a1003600ac19483810296020c0e480812eea24b44b84e278c42598a4b8c08d1c5e29049ab86e9147924b61c0893d01060724040801b00560ca40a59775023238a4486825d14721e9cbe096c112590e061948119011a4adc49e838114721b9c51e839d06ea0e844b88a3584aa26761f4858385360ac21c0d2b70652046449e8381285e1c8425186b887034adc0468085010638bc52086e9147a178c2518687200a1ac4ab787a10fc6095420c839f06ee26720e4c32902320234015801b02da057c1c081c902964adc49e8e2f14821ba451e84a30d0e40149638fbf12e107261c08329023202340438085010608940e4813b038e390430887a1083238c4161909f1c390e0619481ff0232023451a8225039204ec0e38e3f1c820e043148a171dae4a8c2c186571c4e243a720d2a723ca279a71fce291c124a8c15c4a35865200ac00d88df029524b684f899c86530ca451a892c9c0b021c0429144947f295c8178a28942f28fc2e885d5142d28fe4f285d313dd28d695b808d010e020404191b30c3215d44dc8a3526fa5b942b0849f1ca2) (q (ReplayFast.packedGroup 6 0x3d4e1958e76864b0c9473e807f1e3618ee3198e6f1efe3a0c8628809250e39da192c6331cde3dfc78d81dd098a39e48628041100e203442988b30dde3a1c4848325063e39c4739870b0c76466a484c6331cde018c0ee905f00f639a40fc8f528ddf0cb4484463b8d76131473c84c91d023ff42b084f928f23e1c121863b0dde52742474f87819a0b9416f819b0c1a1e849894f77a5220b9278dcf771d0e02b47bf8e830a5e39ec78d90ea9eff18cc73781dd03fa399c7bed0bb1ced3dde05680b30c6639bc0ee85331d0607f47a9ca671ced3c6e82b883f016618cc7378f1b0d764194145828d1ce208dc0088f531eeb399c7b9c3bb1ced3d4e0ee80cf019a07e40fe8e691d0614ac73e84770e160b9427a840122b53c6e05686331cde077473b8f1b1d0607f485d8e669e3714acb9d8e7c9ddb1f843bf46339e9a18cc704c0e11c0518ce7ba81dd019a39d41528e031d0a39b402f8f731ea6203474188751cee0c849448e7d0c66399c0fa8e6b08964f0c88783511ce20b9c74382492eb518ce73a8e770642380c7b9880d10ea3a147a98e831012017c70482a51cda3dd441f88331dda3c6c7438e6b03e618cc930834d270a0ba473d8fbd1ce118ce0ee81f503e63cc47338e6924c239dc21c843302a601ec0c4863320f93dd64028f731c050d4619183509ee73d347b7c0e12189382652b8e6d1c123d32798c1f503e63cc2704ce03007e0ecc0708e7507963a1473390d91e3638247344f319e62399a7b6c0e31ed7149485f4f5383fa07dc7338f1b1cd53d0e45588908973171425c4eed9dda01ec73481f31e8639aa776ce031cee0cbc7a18e6b03e607dc7348e830a663d4c01f8e6d05463bb40708e729ea707dc7418533065e01840ee905f01c23d367938e729e873a1478dcf271e353cc682c8e689e373cc47438e031cee07740668e7306423ce41d98f1a9e73380c73b844b0642037c52b8e6d007e432417382e91ce209247de8fab05be39ec35d870b235a39f2798ce0301be39dc7938e730eca42f44398a5710123ca68618e6c9e4f0a9c73a4f1b81be112c85b844486a31d941a84eed80f6077477690be9e2b22f400393689e23038c85f4effa4c65e1a77cc6d51ddf15142614eed807e3a52773c321065e39cc74380f50a76438a772c43908993b7e07891049dab148423284e09da30cec2a2875e9d9f1da4b9548639cda18ec4314ecb866e39c403e83331ce60cec7438061063603a4293876725893ade2018188851f07b403083bb1d6e41f4841908700220a3a75bc00b001a4cd2759c31b066639bc73b823f07763ab61478839260d3aa63b39454869314b41a44ea18c96084a74dc1e31ced3a6673e973b1cf538d60f28e6b1c6a380a74bc0d514ed3a5673a82a51cd93a4e37a82e49d17004c00a815310720a2a449c89111263fbc824815300220a2a732c401034e067a730c1e3064222f2728c07d064e41f2722ce511c8a395e0b28e749cab02b405885230a4214942938e7b1cfa3a0c74380872e765bb43658e729ca305a473a4e4fa09a0a32726c31f064a39cc8738e709c9702b4058927501e2148c29085250a4e39cc73d8e7d1d063a1c365973a9c8b05640ad89e69c8311d492e4e3f9cea0f2c7334e378d863a1271ace7301d200fc8768805111628f474385470a823a0c73e90e50b8a16e473381671d0138c601f8e289c5f00fc8d64e2981c643b2712c3211ced154e07487690aa5388e45f8e849c430ba41a74e1d879639d270bc4692196226c83d92569c2b14fcbc34e0983e639aa6f5c15b07a5367e03e93669b2b1b1c298907b210e12dc00a9108950b008c7424a7b8c123ff2484c6c11212000c0068eee8d971aec03586d51cde3a1418f80230eba43f473f8e0314d61b2c73e4a6b80fe148403846cb9c061b5473786bb03ee343473b8a6b1cce1b2c1dd8e792ebe41348d54a6b8d7629ac1d9975f20ae43aa53bd0c51c051b2e73386d51cde01ac74280232dda39cc18f84f71cfe03a473b81ed1cee1b5473781f71a1a1b2c5338e028d971b2c0358471010e128424e8a6b2d460444302859094d7057439d810f0a0d299e8708e66917f1afc19187670a4622fc25b8893116a1cf245fc76706461afc2918a67117e1cf2533c00901d22024531d0ed1c0528f6739832301d24f6c7378a3d14af0a9473a4a3d9ce63a1435f87670a4603a4736803f21da49cc406880f1166229c378902f0aa5281650281651cd528160ef92551cd127668848e7a939f034c53a91730a721dea4e4c36d056926e63e1841f0fda1d0caa549a78e4a0d84bdf4997a7520ad2106c0df041926262108412930733e42258cfc92fb30f4560812116d5063e30d818e92c3189c28949459d1a251474b8ed4928b112c74b8ee6908f038c423972a926b118c92b49318c8245ca48ec1c5122924667008de90d8e3672462c0d711892456027814a921f015c0a54909865a01c215cc2b9062d23e611c90ac91df23bc36086c31bd523be6cf86bf1b29237e00984b491ab087433645e783f618040d144098226067a13fd5c90759008e13f8e170045072634387490f82385436c408da9fe05d2011c409039209fc04680230dce17bc06280c10bce273c796864925e5179ea86827e8813023413f8023081207242f388df11de242447c8a572b86235448788fd8c420894b3148ef91be) (ReplayFast.packedGroup 6 0x34428f85430a8a0a849478e831d0e0ecc36bc87f26111b2e68683491cd2044c08a86cf10c517ce0388e6703da1b4c01983bb0883110443d84468883421c8978880869301c473381ed056e03e40bf85f3031217bc36b83491cfa3ff437a8836869303e40388e6703da17cc0c486d300fa17bc37786d71cde0eec8338e830066130c35d834911023a1c42f86cb10fa110473546ef8a8614f474185f11cf91b5e03e82b70dae01c473381ed00c21b4c83e88091cea0a947948e028daf00cc28f86d70daa130a36bc51f1d0e14b492f8e7c8be7210c4048a76840f210c843823f030f0eec1444071806601c474385f3147a061c0388e87067639bc19c8e71047e1b4c1038e370515081e0c380711d0e0cec7378063021a39a473b83391ce2100c11f83351ce6382410380d100f61b4c07c803310b6421c83f884120fa0b240c485290dea1b5a2f9c18700e23a1c19d8e6f067239c411f83351ce6382473b80d1021a39a4088810f0da6343435d85071cf617cc430828a80e3061c0388e7306620ccc7388e6f0dde216c43386bb20c9219e377885b030e01c473983331cde0cc4738823f13b2061c06888638066130a377c10d1cd2061c0388e731cee0cc47388403066639bc11f820701a21b4c07c803320fe210416481890dea1bdc36bc5ef09ea39f2038c6d71cf601c4737818701a200cc14c84c28daf380c02f810d1cd239dc704820700f61b4c298882510ea1b5c2258fcc8daf38241a88e84876b1bbc74240719c121b4c00e803100e2149c2988e171cfe39ec35d84c51cf2380c74287652356218c406887511660d3c37682e70d3639d41f9828080e33824701820700c60434734807b0da641f40c380d1006601c46ca8e7a80e3130c35d8070840f043473481e91ced061e73b86d71cde018c0868e6900f6043c36980f9006207a40c3889d121241741da851f0a8a151c2a088271cf63a0c73e889f0be24c2c2348403040e138a1dac90920ba061c44e810d1cd21b5c7378111021e00c468683b50d76141c73d85f3077a39c22f9c1e90da603e4019823f0806367c83281890a52216c2f78e7d20fe13d437a82c8877b1d4c44c43b58056009419280d3121241740c3889d021a39a40f486d71cde044408780f9006600c44608e97076a39f470e88991fce39c42f78eb6876b00cc0c38e97113a043473481e90dae39bc08781110056009419280d31182242443e905d01f200c46868867113239c43f4840323621e8c0c483bd076a19d42f9486780c6343437a87e90f461c244334e97830e22740868e6900f61b4c0f486d71cde018c019810f022200ac012832501a62304413889f1212417407c80311d063a5c73e85f12616100c73888990dea138c2348a3c9d2f39a470e8e9389ea38be30c860c9c3b018c37a870b10cf219c73848c191823a0c2978a3d9dde39ea460cd0d1dde39ec2918e7f118214a473e48c18ad62302484c1871016043473481e900f61b4c36b8e6f00c6227405a802b004a0c9428f8e9701a523063af88ab8e0e1fa43d1489d804a00ac19280d50c76034c29d8e7e830f043473481e90dae39bc08786d301f200940158031064a3a1c48480d50c76034c73f85370a7214d473d8e831cfa1b1c2f88a3d0b723a040c388c1113a4e4c86582078dea226473841878c7639fc29c8e830a6a39f42f880ad20ba22ac0c38637040e059c7354a3da51a3d0c86049099d0e28f40868e6900f61b4c0f486d71cde018c70b8825116a387474189090d823a12484c6d327261bd44844e1d9c2e00cc8a48e7b0dae39bc3638063021a39a403d86d303d241f4404907b1f0e380a70bc5310a5a3a6251ec7c1147924260868e6903d21b5c737810f0da600c44844a3d8d763a1c0868e6903d21b5c7378111021e1b4c0188d0d0f461a3c484c8991ce2367c012802b064a149ca4b8e7e91330b9498982de8daf387436b488d8d7e3a1236bc111021e00c468682a1111a39ec367c6cf0dae1e8a446cd0d0222043c01882a10d9a3a1c35d810d1cd21b4c25789091c06223482681eb1d0614fc29c8e7d1cfe38bc51e488d8a6203e4018863b1cfe14d429c8e7d1d063a1423485f1096e385c4468e711082226498584e308023a4a826cd0d0d9a380c74385310d7601ec1df49099c0600ac012832501a603546868111021e00c415086cd1d0e14c435d810d1cd201ec36983bf0056009419280d303d6077c7418e6b24ea4a0c51e46d392123c9c3694e2f9cf60a8415186bb1cda38bc701503180663be2712c1571fe24392369ce251ce51b3636686d2a04b4c4c805841a9c9b0cb474383250a7639327fcc7eb0f2e1c3a7eac1ef03ca399c7e6ce571cd53efe0f68e769d5b0cb42e286c71d593b9e29385310a5a39fc73d8e7d010e2332222ce6b03c20ecc06a80b71ce60c9407b8e751cee3b9c225844510f620241528f289f231aec36a88c71cf53e26290854e9eff0cd48464f5380fa0ba44374eed9dda19ca0aac3bb02aa5d7a319d04911010c961928e7f0c7618cc2928e831efe380a319c3251cfe18cc31dc0e31c0518ce701863b0c6624267a98e6e8c7718ec00189089f0f43b400484b6864b0c947014f3187764eea78dd0bd1ced0c9674286331cde0c9406f8e6b03ea07cc7338e691cee0eec79890ad1fde001c4058072864b3c6c3198e6f03ba0c9473d86c32e72))) (q (ReplayFast.packedGroup 6 0xa32004c2071d06002419b8e7106763a1c03e86d3066639cc70480711cce018473b81ed104e227c1df88bd1096034419282891cd6112c0f68ea10c910efe05a8e69000e39ec2f78609219639f2144c009066e39c403e86d3066639cc70480711cce018473b81ed104e227c19d8e8701a2081c74180b51cd2001c73d82890b7e3a0433186d71fb639f42f790ca851300241998e731c1201c47338e7703da0cdc738807d0511002670180071cf601c473383bf040e3a0c1a486d301f200c42f98fbf00111b5e29f97928be7081c74180b51cd20c9403f80031cfa43b429f8609101e1924453864b0a9d002603088cb104e42fc1d9889500120a8435d88c6877f081c7418349016a39a40038e7b00e2399c03086d3004a00ac1928e7f21fa14e473581e11c060efc2df8e810cc219243048e7d00fe22f425dc80514ed0efe0038e7b0da620821a4c02500560c9406a863b01a614e473f42898da603e44474207840e39bc0038e7b004a00ac1928349077e035431d8e091cfe39cc7bf83331d0e223414443bf9cee0efc0038e7b01f201c473383491f4220f444a906d040e39bc0f785c5016a39a408980610da600c48418e51001e39c425d83370d760a843e183d2877f0d240038e7b01f201c47338fa1107a22541038e6f03de171436982a71ce612d4704800f21050d261038e6f00e2399c0f780071cf6171436983b31e4e39cc73a8e09054a380c736803f21da203c2f990bf112a1aec9a94207869239cc0038e7b077e3a1c36386d700e2399c39e82068daf001c73d80711cce03e41988e711cee0eec36b8fa0877f0d2473980711cce07bc0038e7b0b8a1b4c07c8335113a223c172c0b51cd200cc018807d00fe39c41728e7c86a31c2cbaa43499c12081e0388e6703de001c73d85c50da638dc10342e58a821c2c172819d09e9081e8dc9045097502d610383511d0e02d473780711cce079c03d80071cf61b4c07c802500560c9419a889d0692034c07a8e7f0a463dcc465434986a23a1c0388e6703ce01ec0038e7b00c21b4c28f85410a8e209c73e8e83112a11a42e284b4840f01c473380b51cde3dcc7398e77040e382405a8e6f0692001c73d80711cce009401583250a3e148c06992751c06232473542079c120d4474380b51cde01c473381e7000e39ec36980f90066034419c8e771ce20eec20182070692062429485ef1cfa1d6427a4351816a39bc0388e67077e39cc7048f7306a10efe1df80d1000e39ec05a8e6f0d8e01c473381e701f20c941988e711cee08fc759840307763ab42df908906a23a0c740885b0c76210473f918103110efe0038e7b016a39bc36380711cce0efc39ecf7305110efe0038e7b0a6202d473780711cce079c03d80610da6209482491091e2a380a1a8c0071cf614c40388e6703ce1b4c03d80b51cde1b1c8344289800e39ec0388e6701f20094015832501aa18ec0698e7f0a7214d474190771cf902d60038e7b00e2399c07c8025005600c41928289016a035431d8e091cfe39cc19990e31efe43fc15085351d0e3a0c1d98e7d1d0a1afc83b40b585120d440388e6703ce01ec0038e7b0da602d47438e851c061afc1df40b580f601c473381e70da601841448351016a3fbc07c803106760a841d9815086a3001c73d80711cce00940158031064a147c298852f0a463a1c7418e7f06762fcc87f82a101a61114701434980e2399c03d81e701f21b4c465428982fe001c73d80711cce0094015832505120cec44e83490a3e148c0698e7f24ea29dc07a8e6b100a39cc419905907663ce21a4c071000e05fc144833b113a1aec0388e6703ce01ec0038e7b0da60efc7014289adb62adc36c879d022d001e0388e6700c21b4c68682890d76001c41b8e6f0daa3a1c74283491cd201ec0f38351104a22d47938e7308831d9439e4351851220dc7378299004a00ac19280d50c76034c29b8e7e8693044c08a86ce800f380c00380ad2189001e00380711cce0d2473f84411ee639ba1a4c51f00e2001c2648e850dde39cc1a48e4b02e90d264068875015a147c1448007004a0c9441b8e6f0daa44dc7438e771ce20d442198348906f001c0388f748ddf01c4733802b064a1bba144c0330512130a377c0f51cee438c1dd8e6e8be71b4c7d58e7100fa42fa144c0711cce1b4c07c851f0a8614f429b8e831cfa39fc0f7807f0c76223c29b8e7f0c7601c473380610a3e150c74181ef0da614f473e807f117a20142dd8e81098e39e484b8e02800f001c2a18e8300e2399c28f81ef0a6e39fc31d80f90da614f473e807f1195001e3778fef1016380c0038e6f051239cc70490c48883149c2f94289864a11041998ee70be5001e70186ef1fde202c41d90490da60a240038e73015a1102003c6d3000e43b2144d1a9000f001c14446ef9cee01c473380f903da0542220c0711cce03e4220833506660cc47438e6f1cee39c474286c11102412441d918a8daf20e4440444180e2399c36980f9004a00ac19280d301aa03c47018e6b03c205444658fef0006202c8764349869239cc22086cb9e4e39ba2f9d0311d0d11060388e6703da01f403086d3077617cc28f85430a8a02d47418e8710fa4c221a4c0711cce07b403086d300660d2473783bb0882147c2a18545251e3a0c36b8e8686930d247348115022601c473381ed00c200c468686cf0d96) (q (ReplayFast.packedGroup 6 0x3a12147ce0300f639a4001828d1cce07b405680d5000e0c94225918f2186069c402819f10f21004221400b9cee0a3c0058e6e841b198c36b400b841a002c00183b3051a399c0f680ad01aa380c94a90ec841b0ecc1468e6703da02b406a8e0300be22f483e8805109641b4106832d11ce39e2106c28d1cce07b405680d51c06017c00383251cfe49d407a8e6b1ce6416422585171cd23994106432d851a399c0f68e03015a035405c80b7000e343473a83c9079a0a7c736803f217d0a7e1208e40851f0a347338e7703da02b406a90bb1c0509262e985d5186502b605682491cde0c7c7018e09051a0a3c73b428d800e0c94722815c8493092419d8e87015a0a3473f87670a4e0cdc738807d1cee0c6c06180691c12380c0038325065a39b41208e231cf60d2474182e50d760a7c0ae8e6703da3b2a1a4ce0300be001c0f88f6b117a00e44508444865b01f402f803f05d208ec8768805101a219443a82c721520c4c1a684370e6222f2146c249066e39c419d8e87015a38247018e850eca295c736918306261bdc4398e7d101213dc8d58e78849301a419282491cfe41c473e832d051a39ea196c2491cfe01a4192853706590a361248e7f00d20c941468e830a720cb654280d2851b092473f80691d0a02b470183250046034c29d8e870d7e0c8c7ea90ce849301a4056833f1c060c94742802301a60a341da8e7b117e3a1c12485470a820a847418e7d07663f5471f85c51c4a43940028895101e38a2146ce031d0a02b40038325065a39ec36a85430a7a3a1c7418e7d053605741468348865b1aec70180ad1c1222fc743854109710c4e18e8e20851b07bc73340ad815a39ca103c72b1fe902b674286cb015a008c19286c10d863a1c73d8335062502b61038e0300d239bc03380ad1cee0cac14742078d96170c7438023064a081c40e80d31ce20a3483290570975081e19680231c060c94068851f040e1fdc73d88cd0a8614f473f8e831cfa3f5453542079c06081c05645c38046380c19280b5066a39fc069863b0a8a150473d84b99cfa435c44a880f14ed111601b84772e5639f21dfc523224d092619f8e870a8239f42a38e8308d201fc032863b0a3e0a0c12082491cda39c418e8e351ea6209483e876910da41ec16384b5096e1be42e186c8876b39cc29e8e7d0a863a0c2a28e871faa380c1a4c05f00fe0c8c28f8ea885cb3c9c2a18e73098611bc73c804108ee39f442387691d090a3e73381ed14cd0a2634486b6840f037c7e640ad80463824739863b1cfe0c9414688cd1cf6037c7358e67015a16fc74081711ce902b673380231c1239cc31d8e7f064a0a344668e7b015a02a405582071d0643fc0348e6f0d863a2c44984b6840f399c0118e091ce618ec73f8325051a233473d80ad0512081c25c80690d8639ba144c891112a3fbc407828927090a3670180df1cd6395c7338e091ce60ccc7378e7707760cd474386c1066239c48329057100a217c7f780a902a20a260028072840f0c9406a863b1cfe008c7048e731efe3a1c46680d31cf614d492b84691cf904567428023098a39e4701806b064a39bc72681151d0e02d473982b32356201482b8e77040e39acbb28e7121d20eec0b28e66840f3824003832503c64634533415783ca4a2208ac1151cfa01ac7378e4d1c06131473c8e85004614dc2a583250a5a055c06980d524ea0ed474d8e6a82af3a1473786c10a5a380c0208e77051239c41988e73056638248d583b5100a07b482b8e67051a0ecc502411580d639bc7268e03098a39e40208e85022a3a1c3608157040e39cc1988e710513419482b880500e5081e7428e6f0d82380c19f8e0923561d941578805101a095482b887520ca0bd41a7411588ee01ac7428023064a525c7018e85098a39e4192802300d602d473991ab100a415c19c8e7120ca1aec77740b39c0602b42628e79008243b44058851016202cc742802309923a0403583250a6614ac7438e7d016a39cc08a8a571cde0acc73b8a6702ca39ac327844b0425055e1928e85004601aca4b411588ee01ac05a8ef9055d02d607a8f7e8013380c0048e77015a02c40348071a17639ba004ca85064a002419a90fe801339ac7018e7300e2147c19280d3001239bc2228e031e7201c619d8e6f0013232473b40079a1a00cc0038e7b016a39a408981150012147c298852f0a523a1c7418e7d0c1222ac27a40098012081c74183490511002617280091cde001c73d80711cce1b4c0ab83bf1d0e1b1c1478e7682af034417280091cde001c73d80711cce03e4054863b1c1239fc73986ef066a0cc40ab8e871ce220ec3638632877f0b940048e6f00e2399c36980f9067239dc73881ed077643ca172c0091cde081c74180071cf601c473383250b7e3a04144863b1c120d2473f8e7301a219843778335066219247438e710d8e220437083be851301c47338fbf1cee001c73d80711cce002473783bb051217cc74382e51c6e1b4c00490691cdd17ce0048e6f000e39ec36986c720d2001c73d80091cde1b1c39682071d0602d4734803300fa01fc4758e711cfa14fc30484f50e1a1b8a144c0091cde081c74180b51cd2001c73d803301a20a2403e807f1ce239f419c860909ea3a1c38686c70dc623aa144c0091cde01c473380610da641f484382891d0e0ce48748e708513001c73d86d30d8e) (ReplayFast.packedGroup 6 0x185c8ea488f8372223a73fc71b22c539f603c8e88834b07e40d24e7b871e5a7273cc6212d9139de07091ac9ceb109cb534e738c3e592a738c6192b9929e63238a78812f025ca204997932e0aca31dc6090c7539be02a90289cdb0364be44e6b83ce5d42734c423085e3e0a733c6091fcd051619c870b23a104ce0a281332769399630f87270ac2395e24f85129757174480145c3a646170c5d54e558caa17d42a584d912c11cd61a187350ed9393619f94949c971c9423d4e45abca2e56395930c8c0f1e843cc87ef0c0e4f8a5c1c3e314d5170e2e18b95205e2e0a1b1c41d06c538fe39090f09c1319148b94ba9813203da5cec4d7226213525bac5872949231e21488c68b87170c5d583ff16ea170c3ec8baa96eb170c3dd8baa96ab1cec8a585ac950304ec0be494f852e0a6c3af494b8f864d6c1c594768b87252c5aa8b830f62170c3e6494b97061ec45aa8ba92dfe1f343758b9d1c12190c4a5894f17061ec47dd8a810f9e2dd42e696fa9c6f0464b134e3585365092712c5e928d9388e39591c89c431e9c99c4e098bd2382270ec0e120bd3826704866b0a962d545d4940d17561fc445d872d0b861daa70bc7f11176466c22d4e099c1250345d54e098c3a2dd4a238b8296ab2d544a5894f1b3e08741178a750fe1299630e8a649c071ea491c4d9f8c3e541a5aac56d16aa1ddc5aa894b129e190ca854b5596aa1f84b314b558c861f844a5894f0cc62d543a887e90be52d563318721173a233c97b881716a93656394842706ba50020d8c12103611fce32387f29a1b034c32287570fe71fcc3f08ff88fe7182c3cc87f2861f0c6418784212ea93236213951a9913127c9a14c338c4616aa5fcc2db04a52fce1bb839e847f08fc9bd4ba385461de2542c1a90cad29de38e930c94d7232c3f74a05845a2812144c71b0511299e20e845694c71cb43b38ed30fe5295e90386a6947b0d243ce97329423045436d4a0f8c4a076c0e884232d9528161b4845e80df148c03749d983c2083a4c0c58709de5e0c2d8432d8d120d24393828925ba090c02882ff065924263e086410eb61faa465c45908ae5bb43f6452d80d65a7a006c52d0019232628e861909ea1452463c3e5254923063a18816917f0fc48d248a98a5e193c2dc84b51152175a45dc7c10fdd12363518073267a123245ad063210a599a455c0fd1055227e02a805103b122768ce90e4818302dc060823484ff0fcc30e81410b5a1e842c4858b04fd22661c192592a9d224e08381a0911f041c0f981a0911b0cd4198926291031c5427f831690ff1c749a7487d806a0b741718339275521ee277915e90db1a5c1a4486787e65a2a431c71f05a6108418b4861aec21f9a42fc7231f81216e3a187ec908f2fe4a9d91d9240a5742420c15b07160f4a3a2c7470e8920ee2159697075d20de2559396904f10948e544a78d0e129a412c38307be04f41d6482181da0aca371c6e30fad1fde21781d48e1b01540bc46f78d661f8c8b846ef9f263de42018f2e8dc71ec437786f70e921b8c3868c888f7f10ac137976688e3147428c847109e91cf630e86728e1b187c3864739a6d6104a386c72d25621d6c3ae87b10e1a190c5078a1101a61f442e697968e1b559c33546f78f621ebc64646ef8f621ebc37786e30e923232377c7b10f5e323437587b128f2322a371c29d19651b8604380690676536a36bc0870a7e4a02056c0ad1d6a3a8c1748eb08da71f8c22b46cb8ac23f6231dc1fb2c2918ce21491f28be724c4bda80d28b872e8c3748ba8853f01a414f451f86ee0974b5682bd244a06b41cf45178c3212ee3d58980897312746ac44458e521ada220c3751dc24f2a1e6c71b05b648148b143c9890659ca1dac71f05a61c521a4c4ef22cd0cb605380bd01de401c16f4325806e3ecc24b976885cb1c7439595e4851f03bc053428d83e6527c8d281072ac5061e395968c822b1e7c3cb83d0816714940f888bc816310a422d40ad815a3dc41768f46815b0bbc1758f4480e30cd43b98370801f039c8b7400d88ca49b2004c0532d55001e36980ad0172001c0048e5524e90026003800f015a03dc735800d1cf6045474a8e03001e39cc05680d52186203443a80091ce24f0c73b4009901a21d440288bb001e39cc0048007001a39ec05680d51f563ef435d8e871d0a1d941a782e720161bd439c400f800e02c41468e67015a035470180f51cfe003c7be8e6e8013001c058828d1cce02b406a8e03076600248288e6e80130ecc0068e7b01620a3473380ad01aa380c0078e7f24ea41d443a8e8500e23a1c00480b31d0501c6056800f1cfe03d473992751cd61d9478d400f801a39ec70185250a4e3a0c74386d505c900361468e67015a148c298852f1cfe49d474380091d05002e1c287be800f0a3473380ad01aa380c73b81ed00e23d3405680d51c060a347338e7703da01c4005828d1cce39dc0f68e0300be02b406a800d117a20140078e79030e00e401f8e6d048202b405e80b9016e380c00382a10d7600dcb55846f1cfa433c73d4187851a399c73b81ed1c06017c05680d5001a417a007ce0300820a3a006ce77051a399c001800d001e39b4147880520ae061c52b8e6e851f02b406a8a62801f0cfc12a82af015a39dc005828f1cd649d403e8e711f561aec701800f015a03548618805111622ec7c88e870882)))) (q (q (ReplayFast.packedGroup 6 0x4ec4b3857723ed1c164b5897300ba0ffc817898a8c630ffc4c544b38d3a1672180c5e302824542064c2770561017602e80c90fa625cc180902f13c10c0606380b900ce178c8a8817b027608d2064c05d06fe28242f19151023205044ac84b30282256408c9327213e26ba02ec37f048e019c02e863112b2032418085e9292205ea180c24706fe18c402e89590192019c1808139292205ca180c37f12e6091c318805d12b203249aa844e81931eac0348067079e262c21989af234a3fb420f93c727a6046409c817f11e60324a0d89728193032406380b9004a21848cc83010fe21c148e846318c6225cc3e9c5e900d65912318c9c50baa017431893250f5a483a318c229126d017603383970fa604644dd814f02f2173402e95bf00d2019c1ea837311a501760338069079e091c1bf87d31376019c08c897302e605e42e681ff0cae28b44b186310c5e048c02e898a91a729141cd405d91a601742278453087238724e2d155241d26ee08c89b58bd245424b1c06b00ce386c2e28e588fa70e5c2c9837f12c626d495d897300ce1f4a4dac24706fe258c1cb859300ce0094516817b02f22ebc0ff891d034e0894b5c8e5b1d7655b485847d38fa605ea4b1c5cd23ca28b42f4924912e524060a3842d2ed21e841d547d3844a2eba123c24713aa24044e587d3019202e403489b5056609541b8827327ca2712480c24713aa1f4c06480b900d601a4033884905660dc4b5889c506fe276ca4c951312c5091e4da82551202272c4da806900d61b743a089d10fa6091c15982770ee62714a9b84d0848f24044e589b52e1201a403586dd0fa60acc3b9836109aa134412385cd2d9a3ed44b149b58fa63bd2480d70912021b9c4e2806b286924063e9890100d601a47cf49918c3a294a480c0690fa60acc1b08901136a258c39693270e86264450089d0936b5c243e9806b00d20acc3b9963109a91f4e1f9918d12e645c44dd89d5265e272c035814f0fa6276c3d784d327de2714251920f136946368b889bb13aa2d262b68b48a2e345c42f48972a2e354cc8b85183894639fa4ddd1712ae6272c3e091832aca26ea8c1c06b00d21bac98e89c4a30321fc3ce91f0a2e30ffc4ed516f8e3e47fc3ca87e6a2cb161c7dc51638f461044ba6515b883a56b4535513d8bc644f28aac7b10f6625aa502c3f9140945460338178a27b050491d87a122794516387871506725d32240c4d9090144de26c8fa8a25f120c35551278e4e4dca884c6250b6544163e1885b2bc92c86af88b210ba22c52880d3990c4e1f8c28e4edd99920af46114e9d9d3a06b40d58edc9d3b001c0d48e9c9f1b1d8c3b48f8ca1ff505418850f7810650c2047c1ab011d43ce3ee866aa1e31c9c9ab4e8f80f201fc74750e98e7240ea873c7252241438e2ee861d0b652ade25f8ab6a1c304bc2d750dd8f46433e2c7858d006d432e6018c57086630c2864c72b0d9543060219164a17719cc0fb866aa16f3c3c48786b69c4b093424e85611c4a16248a484cea15b1744a3d508d8fc64944ab487eca1131f0c1659757102d42167db8cd9195e173c64350838e3e1a5c1688710a0ff43b489d803d000d41e621082d32201267e215899e8e731ce420d50778b1e045a767c0e91d9d41d604293d6a0e301ec86e506d8b7639aa835d0072bd247c2834c7a922a9419e20e8412a0bf04ac0e84fa38e321de27cfcf9f2da23d8a7c5cfa30eca3e2a82ecb43168e1b9459e505583ea0572828c7ed2dda1fba7f8cff11cd5413601e9666a09301f418e907c91973aa483590e487b74b8c1ed88caa08b1dfc28c80ed08893ef616293b70bce16b27d0c79b0f3e1b6a222c5192746144a182c42f15b211143da87b915e62aec14d83e905620c141594445885e2b647d08acd0aee10ac5548421157e0ddc2228aef248e1e347de8af2888b10bc56c8fa1159a15dc2158aa908422afc1bb878d085610bc554849f08422afc33a97ab088940c616886972da540a63e192aca033161c2ef94a3277d3fe60af86729fab17747e6c49d09ad3efeb7b879d24013ef62178421157e109c56087e30cea19e457b977d0ea61c449b28aba9f4310bc2158aa908422afc7c8d09f1f0f04647c1c5e309713dfe396887e9efb0b4434b82529eeb427c55f4f7383063ce2238c7e50fc611c27b8c1fb0345193e2bc818324f6167c32790329ed74b1c5dd4e138112384a7a9c49f1cfd3d363a991a6861f09cc1b095d50ef248ac9e592230a120c3a7a3c0330042052a5d7c019004a3d1a371c6e30f992d2603584d495572d245558121175d3d1e0a581789e8b098c13880369e87037c9bf4f39886644e20aac1ed02a93ca63cf838f2bf53c9e277937c9e3708249504f1586560c9c7a74f0199b2502457c4ee79f560a8419d8f669dc32bb45cf8c7b29663382769c17f23f920e689c84071cd620e48324ed18f3e1e6c3d09291282a5d5436d4ecb8ea6498a097c12f027e00da75bd5ad203139b60ef8e6c9c4b187c7124e4594ee391275ac1df27913ace27597c29d6301f4bbb463d8c2a18f2756c52721ed023e0f4808e9d5314a49a44ea38c961b8a28bc72b0a2d3a8636a8ed080e303d40384e9b8c46588a74cc3f32f893a5e1f191c4848f091cb9f4e95af4e5ec2745c5e92f353a262dc93189d0f06a483c4e858e323c02741c069226d39d63928e749d03) (q (ReplayFast.packedGroup 6 0x9b2069c01901a52dd600c8fba806f006401b4b4980323eca07bc09b01ed2b561c283f3247912ee39584ba951f21549638a8784aa046453fc73f29ce493a537c6691349294e1f4894a948b0064b364a2d9c4629dcb3d4a278e86254443f4a1f824240b250cd1850c1d272e3e189ca94271e6c42d4a0fabb24be2504c5d51f61280e70f84831ca9280638b878f06c21cfc95c824313f627febaa87ec93f71c5c3c7885a93f310bc052968303b21364ac049598e861c8ca6f895893e705fc15b91d293c3187c2b3872315d619cc7ef80eb223611140108fe693b7006479685670e461d0c3bd886b0c86190487c49d584ba295a4e8c71d1e99272e00c8b82938b477c93d47d78cf2568c3c6872d0fad26ee3969226936b190c3f749af8e56029418b4995af161db24c5d1e30f99261631492f890730df421987b32e0e511c41c83c492f3519c3e6859b23c50b0639682c092e703b40eb496b884a0f6a4b3c6771c19258e118836b06cd256638c87430e1e25463cb885a92830d840ce43db80321f0c1ed49378aee4c6a499c7c115a9247e210916e876b0b4caa383b4920f5ad407683708693006438d840d2f821a24282834906591036211932886930d2425682db081a4372482c63f255a23863cc91f090c3108c90a4669803219a2424c12d0cd9172e3a985ca8cdb0064b3445058c32446222ac01904ca572434a90dc873f18ec38743018eb21fb20cec7191e79053e3f7878f0f321074ad0819d0336185430588610e46504a098c7432e4d032e3f6879710fd032631f866c80d71c7c3f340698ea64bc2033c0190102245401b8fb30053125c61940278032050c0984019805200641fd837f003100962318488803300a40348067004a00641fc82b1004e09dc06585cd01922414014835d123e0fe403482b1004e09dc4ac8255067e0bc415b806b02320e7c5f98375135e4bf44c5406b80520fe403482b1004e09dc0338173136a07fc4b9814f1df5009e064890500520dac547835d07f201a4158825500d600640138a6f0502109422a85cd0602238450485770b3e04649f283ab109229fa22ac01900520fe403482b1120a0d7401382810f56019c22a8a12819324140148067120e03243d583f102f61156014806b09aa134c282845481930324482802900d20064013835d07f20a0415840c9920e03240148067004a00641fc80cb9426454411180cb02950326014806907e2032213dc27b0e525a62492c3f1084a492a483c5cd00523cfcadf4905805201a4a0e48f38e4641a246cc3f1234a05b4b7447d3a4525792318c7271cad17b61c2906688f71e849df43f78c2e4862143c2552795091e211935c818f10cc746405d88665afc7d6402980ba0fa401440b9885e0c42046c72f0b8500a60468255050e18c402e83f3018e00a43188287011a091c02e83ff07e6095403585e309a6120c05c885512b102e642a895124f22502014c01900ba0fcc04680270c620a1c1238281055209540358029004a439c392814f265e3cf434c80c70f52178c23d84d3017216a42d295592d0d091e02e83f304aa031c065c06b0bd9031e42a8932811b0a1c318805d00d2019c0128019011a031c12380cb07e60abc9c687292846128c1fb814b214e3ed22f6c5e31e11032e12380c7050e18c402e83ff0bda280c4f98a090dd6032a2f6c05d07e60ffc03385e302ea04642f692cd11e517b608c806b09a616a42d285ed12a254c454745eda58e2564375894087ef019c0128019141217b41fb814b02e9091e0ff824700d2523c15740cba59a2822063c08d050e18c43e980c714121ecc02e802500320fcc0a58a3b0171031e482805d07e6178c035936309aa15b4038814f0fd9023606580c700d6236447e808d0bc62dd44fd86490f324d8c48284d500e21faa046c8d9011a24161b09362811b23643e982871412091c47e93610c62017404683f3029e4cbc4fc89052bca4f2c9f789f2920b091c4ca885b1f5a0af44ff48d991b24d84143805d120a0ffc504490580ce178c09d817503fe114c12348d9850e18c446c96190f66280c3e686eb0dd227ccb5889f891b301749c6936291a7178c50789fa811b019c48385e30276023239fc42f11b10a1e318873f0f66234c14388fd27392366052872b06311cfe02e87d311b20cfc318806907e61cfc4ac48d9848e53fc02e83f3050e1f4c46986311c4e25cc46c85cd1f6a234c1438e2700ba0fcc0a786310fa625cc46c885b265e256453f88e128322a1a46cc06b00ce05d426981190906513c479428780ba0fcc46c85770c621ee4469805d07fe24140a7893702de05c41438a8f12b2249453f895906ea493c4948a871ea629bc70393e4850f18c446c88d3120a0a1a49bc05d07fe164cb5c857700d648cc269492580d601a47b4931d150e593c537490580ba0ffc03385e9044a05d408c944711e74b1c4ac48d991b24e2402e48e18bda28b246cc6310f66289c47088d9143d238631887b31de123663e087cd0dd64c7c50c48d38c62234c470805d07e650e449b48d391a6473c31840a9815243b2469c6310fa623cc02e83f328722562382d04f1cd502e606380b900d6019c48281748c631c142f4805d00d618c446c896b0fa6262c5a4898509a65594375897907e6128c492944512cd1f4e1ff805c8c6325ac02e86310e0a17a4033822502ea) (ReplayFast.packedGroup 6 0x17a47d08c7f0c3a09fc5d28a8115e24064615838b0f86478e971909d0c820a5c2d450198dce1bac6539019197e15f45074a81844a2a027d0c3df0dce1bac2b78ca70aee174404b85e90b3a3b862418e258ac2135a508c9092dfe16a22b7c56f012e4984011890924b915be04b923b012e5bfc2b7409787be1b9c3758097194e40bc66849e7a5c6151c40b45a58a8e0cd40694307ae76134204bc3070f8a008c14d957907d25a1415d82b114223aec7a280971f9e0dc405d80f51c4a1ea42f189e709ae16947374e2587be1bac7128c99172e51146394e2587be1bac7128c6128962e12712c3df0dd61f1c8428228896715dc2594abd972e234e8178b84860f0f7c37583070f8a0a6c1f49685004655e41588ebb154e0954a9a908b15790c1e3e2829b07d25a14011957905623d1415d8a111f420c1c1b88fcf0176389409d88d29c4b0f7c3e2829b2af21f1c375908507d25a1401182b11e8a3aec1148b2729fa2e121efc7c723c6497c650924b15da0f7c2f487c31c4a31ec2e894451dc25e841c1926d08ea49ca936c3e9243220940118e3524da00da939c47909a538961ef91e31c4949b60969178826b04d401b525f87be1ba48f18c9d24be38962f48e24a4c30d5c1b3525fa88e31da8f1c3df00462424b7f925d23c50da61f1836908b949764e587e50b51478e1ef96ff249615ba2d4c5e911aa2dd48f1456f8bd21f14011829b2af20fa4b4282bb05623d141b88fcf1d7615bc0be84d70ce616a478748998f8a0a6c1f496850f56209444c5259892604ba508c7c5066a2842925d24b07be496465083df044a0fa42f4817d023204eca288c7aa4b31ba464e86e9044a0fa42f4817d023204eca288c76a4970f7c91dc02324735bfc5b250758c52171a5b2c6210bd241d446a8b7487bf2d941ef8ccb0dd2331c9f08b9105360fa4a9a82b12f56308a5b2cb6523aa2d941148ca0a45f1d74915c75b01a544061678fb096cb0f7c9f08b6507be3e86214802313952d96374920f16ca0f7a66dd02f16fd2d961f4829b05620aecabc921b0f8a008cb42909d2d123d143ca838d1f4239bc9ee972900e21d747cf910087bf0f7c5b28cdb199548461f194d699b71ba4a9a8cc696cb0f7c5b2953519b61ebc3e791d58ba632824a5c7c323aa252a8f7d18521b92d96374920f07d2535c1ef4ad18b1a47ba1efc3df15a22b821efcb6507be332c3748cc687bf0f7c5b2c29b0f8a55e45b28c2324222e441c183dd1c6a0f525b2cb6524530f7490ac7c529252d9604b921507d20a6c15d82b1067e0954a8c908b16c9025e1f18096a43713043ad94869c6b008c412921a812f55e414d87c500464b8c40b89cb2dfe38d41e885470fc61f940fe8f3d012e034a90dd21902b200da90cc29304ca0ac2412c27510492b468178ad0a42b40bc60a5211a1160954af743df87be1ba4907d02f19390f7e8178ca084d310ac1c1960507be09a41d4520d8fc216aa319c3f90c653aae1fc8eaaa4131d0490851218e4644821b3c23106cd481e2b392058c3e19ca8ffc42f014a189c0eb51bf8e463f2a4fcc0a5237d02c611580b08977187c25d41a58c4e27e20bbc621044a07540d28176a3fb4a441715025871607f40fd902507b147dea3a83d8a3e715f498d51eb8c921fba1cfc7430e32216c435879b0f2e0e7c20a501d86de4072528c7a914a11f4e72587a90c4a1f4a46ac64311a909fe2ef827e93c3278442f47d388461f4a8f4c483023256228f3d7570fd9478ebcb80d2a25f44bc2d951d98c5222ea8eac4552a95473e104865b0ed2114a8e5c35306be034a7e8c0bd1fa138ce00c87ec842f089c10b8fdb00320654719508d8f8642328dfc625243e16b42c5968ea07726d481d51b98852272a8dbc7ef2b561fb28d8c62b0cb1469e27792b49c9b39349a6519d89de2742809c295262d39e67d589af885e26ba192d601070e0e240a3886704ea0c92686c14725c92ebe809821901a603bc8d148d98c4a39e409d85df044a4424284867287f70fec8c6470d86de2ebc53a96508bdb565c3f743db91b2398c20e838507b617b49e383f11ff6495453396e9234a0be438682430662086c116812d111e00dc16f84f31a1943ee1b490faa3334f7c0d083932b25053e31f814ea0eb18845224019803241d287bc01921ed437600c90dca19f0064867515b8032456a870c01921c139be00c8e6ea0a300648284f4580323d12097c019025d3ca600c8f289a1b0064686518d8032586a099c019026529ae00c8a6aa1f3006487c427f803209fa1e6c019079920ee00c883a8daf006436b50138032404a8c2c0192769226600c88988be700642f9474580321d12004c0190011390600c8e40a2e30064b8640b5803202d2192c0190649273e00c89cea2df00648ec50b5803242d28aac0192f6543ee00c90faa2a30064bb750fd80325d92853c0192b8d41be00c9208a09f0064837501780325cc27f1c0192e4929d600c8a749f770064b7648478032211a7d9c0192e313ec600c95a89f3f0064a444f6980325aaa79fc0192d2d3cf600c96929e1300649804ef58032525a75dc0192b913a3600c95a69cb70064ad74e59803247a2713c0192409207600c881c9c3b0064941435580320d5270dc019236d086600c82189c1b00648df4e07803243f25d7c019202d2e0e00c8fe284d30064134426d8032))) (q (ReplayFast.packedGroup 6 0x15f4b27531d8ba2514c5c28bdd2c9e32aa5f4cc7b0ba23282559cbe917962d44a258ab2a39f2e5c2ea8b76977f025c98e86eb0f9e1ecc5f48bbf239e2aca98ecc39012e1f3c3d992e516ae2fb498dd44b15714c6661c809725964c343758584a61b30e404b930b8f9e4c263d887b317b9483e98386eb241e331a983cca70ba63342981c17d020a05ea980c0230f3257845a452fd873a427c97dc3751771404e1679012a5cb025c5e886eb17954b2e7db86eb25751b7636e94110db61314b3a50199692178c80c41178f3a1e7c3cb8117259307f43f752c18f661ebc5f852818baa54ba5eac5d117a9066e0cd90ff0c1e1e84bbc50ff8336184272bd0ff055d09ee215827a832f1084019801d214e396c165819701a530e661c8e569d03191c7404e57a502233c96087210ac6189c24f83071cad4b161c9819708354b0694088c98e42578c46452bd8b1e191c0cc861291931c842b1893d093e322488f90810d162322940d17f119e4af495d86e719274a046498c6ea57b233c04b928f0f9d4aeea4e951c962f2f2c63c8b1726da30da947c7af251d45fe467854495c32b846368be928722e425f5d52116e524065f585d517991b4e1fc836b056a0acc9d4833b0da5051e0a3842d12020eac25284931e7d050e0a1827504ca009a0a1c42d22fe0ec40a18f3e804f10b40138f3f07554ad61f981410bc605f40bc81f504694ace1c2841f1fda4744209500d82824032958c41d214d4abe5a7902f16994a9e5f4902f17ad4a961fc82b4a52b158c39185150a3a18647fe84d0a523158c24e910b245a1332156c9a704de0d847d583f305594a3e3d887b317b10c3e392830ea51b1e9c38b52839f6a2fea93ac0971f6a2fc261fcc7f187e3342768c42b1da109b62c5826ca4e70df4981525d8e5641a20a7c41d0f8223940a787ef0fda46660fd919890cf09dc4335231a05e2f72906c7a70e4e3f0281dd2ad207545c613b90f0954b048455294369da31eac1378ad507e6269c76883a8a20b3ed45fa4c25a30a1b6a4e4c16d02de116204bc09700462724344871b279639fcbbd953b0f8630941c783e92209309638d86890f4e30928b0cfe70fd544862178e209cf71ec43d78b8099b7381c22e49c9812e272413c83e90f86008c66d84991e7a44146034cdb8e4e0fa43e180230d621e7c882916e9393025c4e48e7b0f86336caf751099dde45243f5510582b20f4a870c4992ab91ace39386b2a0eb0564b6a49c9902e1d3c66783e90f86008cb5d89c90f3e37ac0694e7b8046025c4ce86870f861e9c14d83e91cf6301c98e846f2ab94016028805503b53f2e7cf81da9df702948b04edd8b5219043f74e3f86da38fa686c7c307b2336e14b91e693731c9c4dc4ccf8ea2205a652c4a30c3a177435ac0230d6a32942d54a3b8e4e28ec5644cc98bba4b3c35a8ca58b12162c60346f78946178c892868b0b124012194c82507d2008c13b83290dee04b48b74c938ba23252627c7e3108d30fea258af0984b301c8b88e4108e60e2c8a24c0784f2099c01b44cd9ffa133235ac6b50d721e749064b3f8d161a3409a4b37825e5bd259ac4a32b1d2ba625185e315d12c961f2815b82b60f3a57dcc070ba6302a124c249187e174461a4ae9adb2008c358879d0d1a4382564c4a924625bda4dcc0230d72126472c48f18a7e11123e9c36b244517e605f80cf046915be3e189b4812f15bc04b87c31262008c971864321f244822b6c61d027608942ef88d9221219cc211850903b515162b685e909aa135c89885430a8a55522b7c56f012e230447889b90bf218946868e4b0fa62b246638cc91722308c33e83770f5e532c3c6839d0b9a15d4b1b4ac98dce2e4c59b92c3184917e64dc85f90ade26e43738c6f288e32524dcc8f1012e23042b78ac91a1a1f4c4dc8ae9205e327a574d20f0cfa336c3d7902f182a441c2ba94a49373392c37389b9194a170c59f85d329f926e633c89b895932ba4564927495d32b242b78c77288e3272571c59d18b92b2604b856f118223c437392811c221c8c567872d1f964414564822919492b26b0e8afb29fa08a45924a4f8ac6442c24e830693733844885872d25f523c64dc809711e2173493948f191e2532c2b78229193926e647887c3012e15bc5278cc715c231b43d788c1199219f4649949d288a15dc5c883dd0f7e2cd44dc8edd0dfa1cb435f90750fd5293e52787af11e252343e74a4f91e249743e1856f0f8e313c574973d1df523c62b786e715922b8c4788c6f1872025a478c6e70ade025c4608ccf149e2e4c1ee87bf166e26e44788c249593025c5648c398bc649ca564cc390ade1b9c940928315924a1ea238ad2a5071f0c77dc2091df54a062e985d518b930e692e856f0dce30e42ea8229188549e61b093a6a4eb5234a6552738ac63f32936c6150fcd498620e960ea4bf10a4a91525d87ca025c011836b22a149660af83ce8da71b4c3bc473d8bbe08c439e524b8fca5d0a74fc7a90b0e1e8a2b8c7e30efd12be2578e9e8abf157c2b880d297533e7c0698355175105261678310826b052409a50e78c463e867d090198b5a49642d54fa18c4616245a4812f095616ca349c6931f4104ce312879d026616b27d0c79d0d2204bc2d64c2b8e4644840768fde95035c042d6456f919e025a1efc36121cd025e1ef86eb0ade1b9c04b802307d2) (q (ReplayFast.packedGroup 6 0x438cb7a8483094a124c1299300907312541cc809718720a745ee80971072511c5e84839827638b214ec4950732586461c84950a5a0a7441c8bd51f6920e661c88392f4914b62f48561193112562f48097092a04e41128621085a075492a9178892b24942f48c39012e008c13f83f3092a158426b84d5173a128429680d1017e48f41b8899691af511cbd18be890af008c37cc2770df20fcc1d683a9025a313a424d23117d920e661c9447094d1be63cf83870712389caff44a799421b9c6534495873212541cc84a70df212be2f486eb012e30e41f989250d7612bc9728c370f6620e458b8c0d2dfe4aca41cc3f304de2b541588857181912be37583f3012e12bc98f85d1188220e460a841f070a2b5420a8b2324aa4e0c413c1ff02f512be257963a8df330e425385e9053a0e6449286f88f930fcc20f884923491be61f98c3900461be45f4882725ca320c61d88d716364db43e48c0e91af0fcc1378ad50562303c42bc2832e0d209e1f986bb1872025c01185d117ba32ac622883918321f268d28fed025a095475d8eeb097e58e237ccc39012e1be466a84afa8a2400c08c848302f2134c0a684ae8df33ed45ee44a787324c6424ac68700460fcc25395ff2e46125479f469398723edc986468384ea04f44134399873230e43498aa52f2a329434186e916e6511c5c04693a8f20e6455288d70d061bac3498fd516e11a4eb2d848317562dfa341caa511ae3f541cc8c3916ee30e45c285d1159518f651d86e92ee10e66561863c84a7177430e8693053a1ea45ff8bf50cf23bac12a825d16120e641ce92fd06e61a0c59b86cf059e094a341d01316910e6608c839920125bd231ec683154a235c04b863d0dd21bac37c8c772b9e2f343e785cd10aa1354b2d825508de3bbc8a4866b0fd61f8491046f98dd22a9446b965b250e120ca62463d954a30e414e86830df218f4a1c8af515e20dd4a7687ce8c7b1be446b8aa50d0630e46418c7f06ea17a4494857518c22e742be863d18d11be646b8aa52cb6120c04b8c3917a2531455c46858eba1b6a341d4790d05129e13c84a68d072fac3758eab0d064fd45634683812e2fac3758eab263e0dd43e48aa50bd250e44f88c7913ea316c9638119023e046c42a93270f8230dc9568c650afa1e343428683002e215c1309383068e06bc0d482f30df217ea755c6eb012e3aaca59943c9d5730e466acfb525c933461188e7297d730e4552829d0f9e2f5698e8bb98f824ab2552caa51587235c5614aa5954a1ba404b8bd517722d4c3d98beb0f9d331e94e8b5097ab2a9437586e911ae1f1c5dc8bd50f661f3c2e6973d1933127c26b4bd597722a94374809712024d525dcd479260d2e6e5cd8bd517912e6e2ea933295af4b2c7da4aa591ae2b5c98d84a315492bb666586e719a12b5e46b8cd515871274552c5e309ad235e2b088d694772bc43738aec91af2a9461c88d714762e9456b86e915862e6a56bcc39154a331c561c4a3158528ee46b8aa515ae1f245dc8a3b0dd21bac04b8eab17e12ee656b85cd154a2ee4564c72715912ee661c8ad711ae476256bc8d7154a2b5c37b86eb0dd249d256bc8d7012e30e4a6592829587178c5618ae891af30e4a3c88d715ae32643758b7f0ba62e4256bd35311af30e4a3c8aa5012e235c56b86eb1d564a9a56bceab2669235ea3c932f11ad2b0e3f086b495672b0c1e348d79872025ca3987c1154a2acc25188d72add2ace2a58ad718724c8404b8fb5220a2c245ff83f90a3e456c5dc4aa5987215845528ab326ba2fac37491ce95672a942b0854b18722acc5d28acb0dd22e6c5c98655093e557431487970fdd2b2e61c80972bd52a962b080970f8e4d649ae8acb0dd21bacb9e893d04aa2a92565cc39012e2b2c4b89310a6bb158461c947925954d662b08ab326ab025c9aa86e90dd63ed4552897117e14d5661c809725062b2c7da86e704aa24f45fa4ab38ac230e4a3c87c10fde18a42a5809715663ed432a9634a6a7025cadd4aaf955a1744557534fac064ce45b74b4b969e17545a55349aa5e31c2999c5d317894c6e61c809726364ccc5ab531b9872025c98d933d9f6e3ed2572c09717ea1b9c5fd4aa590aa2ad45e6890115492b2e99e8acb15ca4a7455c533d90aa2fb45e885d515494ce62ea94f6a6672ddc94e8b96a6372fb498d8bd09d573ed42e68eaaa64f08c49d24eabaa8212e2663cba5173d2b5e6638ad71c57109c1ae8eaa998f2b5c66395390a1238aa663d33315ae4ce437486eb267a174c9938cc6a67b4c9c64e5339a6662b5c61c932723b14cd65f685d317b94cce986932f8dd6025c7da92a6a64f1f042138023264b0fe4535531198724b2a61fcc3f17494c1e61c92cb19aa1bac04b8ab2a41f14e429d87ea95673ed45594cd598724b2c9864ad78ac22b5a5dfc0230f821fbc32196ff16e92b5e7058bbf15ae1bac04b8c39260e173425c811926221ba49078cd52a022e42983d5bb1f0e4d6256bcc390a96025c984932115ae476698386e723a933562a585d323b2310256bd1d515ae32665cb85d317092b5e2e68ad717da335464c92c72c9e04642be921f19652b5e2a585d3188a2b5c8ecc20923b219628ead1d519954c8661c80970f9e1ecc5e08bed0cb62ae25dfc5611c1630e49658bbea63f53a45e5531d9872025c5f4931d25ca31845bb8c8318d2) (ReplayFast.packedGroup 6 0x13ccba14683819a02ec1b844e5819a0b747839458884b0dc43a643dba1420f6a1f8d2ab27ca338a1f7d52b0b3d0f9e3ab87f087b70fc44928683084a0f9c24a8a0507b60fbc664826f14d61e6c3e083ab1c5a03442724e2d88ae0d5c7594cc9884a0fbc6648ffa89cb033c2728e2c9d67034c650845903ee1fc21edc3e7084a0fbc34183db092a1a54535879b1ff6115c93f8e5889033bac823848309013aaeacf900b05653a6e67392ab19c138b62488e2c851b0e14209841505b24954146817a94bf285c5068a5f0b9e28c2747c0d316ea130426a4e61a4b2117272cc4ed22cd38b677a8e2d0a29395638c877e9c9b5bfc91587ec87e3088c1f84e2da102424a713c6230a35387e78890bf01ae3ae2360ce1f0d821b0c7cc4e1f9eb21afc7b24cd586720b72388c7110e26021c33443f187e2109422c43d582c60f52664c79b14d50be617c95de9957037c1094ca78e4e41a2652c2bd1639328619a875e8f7b1ef49d64c9989463322620cc41186d264624e8991049a12e47e184cc8be7187c2b787c31e5a333c2f94c418ba23102621cc650ba2322a4c8c49d13210cc639f89af06623dda5e2c7af0f62310a5a6d2e90f950e666528398955f1e9c394842f2d211b3ebc08a94895f0cec3f64399873204cc64c87cc873304cc41c84af07321f3436787d0873359341cc46cf8f621e1455795b728562f12257c3990bbe18743678141095e16ca367c83902660e642ef861d0f9a1ec45a6946702321b3a1cccca1053a0e64650c83919413296099947918334a3c3e64399907204cc1cc8c192b321f3260cc5d31f0630645a64ca197360e6264cc685251d2f2e95f8bca992f2e6c3e84ac98bbe2b22136ce39028209b2367c6cf0b6519c63148670819318540644c9389461adc3ce85ae834b3b2470f81190349320e0428081062d0ae6392808501020ae418a4ba98abe2ea2266c5610c3e39cc335903d0c7e133428a4c7987e6484a63bc79f07120e1c71386b698c31e6c4ff4c4fa8ae3b4ca0d4c458afa445261dc4212b8a30ec09746f9a1f21dea13dc27707e61be415a827b016e030c1b844cfae76133a59fc6790d4a561c3c6426d89522cfc57a826d272d30ee1c882cf1311052601a83611e8a1c942108148985730ac5c14c398c563952129c7b104a5306608c9466982b3f9c17d4c0fa69a3da40c34bff9c9a1cfa5f6c27712792fae19982a097bb157c3bf4bdb81ce21324c8c561259e46d470a899097b312a4bb54b3fa40238e459f937497af4a3c3e54bd587ca4542563c0d7158d1f261c287c8832f00ac0cb4bcd8e4640725dfc3dd243128b63138a2c975703748604b738a7e3bfa108c0e7042101be06f806e966f2c5c72c4b358f364ab2430c61b10c10ed621083b4964718647594a3b817e28ea58bc68b21c12c2603d8e8e95eb162474d410382065cd2576c06321452ba602f934695af398c7d9448d807e1232565c0cd2df12b1e023916a958b010444e43cd810a0f324c0c61913012b0e0728e60801f07940074aa58c325e0a108c1e504212916ad6970a947703148aa49f5ab5a429a4f8c9af2ce25a0a41bcac50baa5352342c1330d0a1efc1f9842b04de3b44395899f027a391c24a8837056a12fc248833f292a1342257c483026612ba342d1710d0924961f984252a351a16467868490af1e842c585891d760eb2342d2290d0a20de98482528d2321243e49601006a008434884150f4643747dc41358f423a6c09a414789b6051a09ac387026a20dc79f4685a4521a12424d779117512561f98f3f092920e609992cc8faf17341cc46cf890612ba342c1330f9a1e0c3c287b10f662c045ed87d717ad12be3e687810f621ecc3528bd6873304cc3e8425382661f32124cf8d1f1508a614a82b0834b120c0d24133812e094c3748249045204cc5e6944717b104cea3c8132845304cc59a8ae90d0a0e62099c24904a61bac04b813317ae4c7c1144133895e092412980970dd61ba45f8802304fe04cc1cc44af812e094c37592a7049309242579619073112be124829d82823e0a099c0230bba04cc30e8bbf0f820a74b7e8a44849330e47da8249259612bc1cc824904a61ba437580230d9e48e463b46cf9f6a12bc1cc824904a6174491d86e90dd63272257c249187212bc56b46b58d2212fc248858d2eb91a4e1f9817c895f1a4c12484af04a51a4e12482530dd21bac63b825304921ba43758fb50ba23272124c2490d264b6c3f084a30d69092629686932d62215c55295e51f6a2c843678afb26924db43ff82488d9f511c2ea85cd2bca2c8499c8c9718264b1c9b681192f5a0922349c52d10ae2a9434984a30c4a1ad6b1886b48d27094c374852d19263ed2342c5e302821f84905466d8f821a1214ec5dd0c42008c5df875d1489094e61c809704a621243678693053a1ecc1298c390cda52942ba8abd06ea3ed48ea878d0d3e0e6a367c693053a094c61c802307e6051c56b4693853a2cd4336c25318724cf214ec253012e0e643d5829d0d26178c0a0913d07e64ad48bc817d017603c4079873b02ba0acc26a83890d9d0a761cc8253012e0fcc14e85e3028244f495a817d017a03c44cb429d853a30e41298aed253a5e9224acfe3006219b214ec0230df20e62129cc39012e0a741298bd1288e2f72129c097187212541cc829d10722b945ab80230276)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b9a8aed0a7225e193c0c18f3917dd44be64892491969429e6318c6b2d7a31d2266cc1118364924613442595c60a741f9811904fe0f6c2f48425099a120c81c4ae384fe09ec1ed90ad04aa41d42c5965318a1162e2c58ae3214d41d657c8c312196300c8ae8cc495c74f9483a8ae2a14f162c853924515dd42b61f98beaa14f162c922907598522fdc7b98cbc84f70f6c13d50399dde428280fd64119ad3fb678387ec9fd70cfca5c4fe190b627da7ecc01f014d3f0e1f78c8118fa4f946434fa7a35e2e7274dcbfd27ca300a1f8c3f11d35284e6518c7d249233322c5cc2d15e633047b98bfc884b1514096813d07b6162c3f187e52012284c38887590eae109401685a8942702147d5866914253da66288c2915de2fdc65e915d185210cc5fb4bed97da3142793cfc319bd2fb65fb8cdf18524db459e45f98bf22fb2768cca91902173c6694a139fb20aaa33ac99f142619d41d64eb38e2a1c3c3ac927c9c3309dc1d68e1907613a7e05d80bf23d539062cf8da997a6321458e936d1821244e31f92770f421e6c4894c418d523bac33b8ce297db3f6c3f744af895e0a825dfc6630fdd2b8e57986e515dd293e2198b0c948b315c62890a718a527f65a292eb167927de7e387ec9347193c62649518e861dec27e870e922740eca64483b834607ec3f7427f84fe1efc137842b07321c7c72389130ea620ec1d4899f275604f479f483b84fe1efc1cc89130ea6420c34787c10e3e391c215826f0f564eacbc282a70632028c41d810b006d244e13f87bf085609bc1f9858b9da20ea20c7c647031d09fe5f6827e88eb11d49c5427f84fe233c2c548e9977e00da342c7230ac641122c5c27f149e09fc2c583f30d0a15142e683db27c220942b184d7177e2e7424885f926063faa342c58b04fe2efc2b187230d0a0e0c3d587c32bc65834268848309221a643d18575012e1f2c97787b115c521f604380b710d7158c22247c58cd221f401b468584fe23042c546758e861c643bb8a270b67159c2ad85b312a23a122d9d27d019a1924435458b84fe11ce1cc82838e86384213fc3f30f5609fc1c182830f8a11ca267c0970f9911ce13f83f30506494c26785cd012e0e0c412901f028240ac1d687e30fca095413285b30b5a11cc2c588571fd63da406185cd0b5a1e7404287150ebe487c3cc85750fd618a433a89a311d24be451c46758b9a44ba141c27f05065df4342428384fe1f0c1c183f3050611e68f384558f860a5c1e84283850639241f98fed04ea469413284cf0f5609fc1c1841f0f864d6c4a696e1020e0a7c522847918810a0e1ed83f304fe133c41287c708aa0a0c1328913025a09543e1809707061eac6d4802f13fa16443d186750d4e2fa44fb90ad143936a63e18f8d1c8231062e684d2922709543e185cd012e0e0c3d5902b0fc63a7c6d48085010e1c4438a872d0cea1a9c6208be92bea244a141c82507060f6c3d592032ece04b43f187c305061b263348da90f4600d47f04283812e021404380b701861c4438a83710e5a19d4155828313fa1ebc36449fd93fa17445114da98cd200dc4618eb288ab20943e185cd07061eac8148a5f1b5211540968e9f82b205e26d4c82507060f6c3d592032ece04b43f1866921ba0a4c15589071fb203d479347c58f8a1a1434787a3028240ac42b87e32071327695b8e9f07ee40547204c5b8c4612742d84aa58f86494c1c192b70b0e13bc55284a70759310e3d887af19392cd633b86c892973fb420f8e4907061eac4a548d7851e144a267c27f012e1f42253c4ef04ca3ae441283830f5641d422a427fa3aa0e643d5827f085a455223dc4cf0a2509fe1cc91d507e6129c23d827f02821f8c04280871b525bd2253c39923aa24cc8b585cd0f561c7448291550c3e129c6218561201219ac222862909b217d47d3857918b5129e1cc893322d64a3c3e686eb11ae129a064cb3501924ab41d68799231253227c5c42d0c4e0e047c551d5a3aa24cc1cc51d5853a473a5f8cbf50dd22fc28e7d28f0f9e4aec8fc8fb6947b3ce451e8fac95f72bec2e885d5182524063d787b3120145ae3e787af0f662fc43d787b328d22fea849c7c10ea6424a8aac71d1f8145469668b9aa27b0a94bc24a3d856e05fc51e5105882a430444950e18e46158c24e971ca1830334b2150a798aa590458750a380ae013c50250a1990a2c746088bd326da30f2849c68f24c63f1436d503d98a20d1c59e4e058c464462272c7ab075a1e843cd879f070e38148a284e909ca43e41558fab2d8a0a8280ed29f018205ca2d8d6e50b61404e13b96bb0f3e0eb25f5ced107591a862b1911f0d420db484080a7003e2faa804c5e90fca5e627fdc20908a13f66b5a83709fab5a549e245b190ae16c27e1cc29057a2cf27d9d54d06e203d428e4f9982ba05ca7c6c4791fd65832212cf07084a0cec1554ca5990a329460849958dca26525e5d2cd17951e1e2d187870b393e2e0a18f778d2a21f643e8e589e0f0cd41b847418e82538277fd7a5190d11ee2ef847a924b0ad449282b09ddf54ac2d0447b828211ea769c27525093b461c38beb856a2fac1584ec9a5562a2a75cc71d1d67459c66a870e9c5b248c15e89b29993306cb638b28940b15844cbc71d1fb1184e30686130fc213e4a608e92924b0ccc1b84683819a1a0c4cb447b88f60eaa3a6c0330c2e) (ReplayFast.packedGroup 6 0xfcc42b80c9133e002c3e087ab07560eb43d187e30fca09d48c28e9f1076045c3f786490a7223c2064c0c907e6485400540c9851a0324489960081930a34216861f00161f041f9923f027205dc1c480c8855b0df486f428d801612ec13f83db22e20fcc5dc9093051a2c3c5608bc3180a312c9398c54851b233c849907517da0a341568e730ac208bcb2d83c912490ab62f58af71ee6330a146cb0d068e114c13bc1ff1ce509be1b88944821b09fc1ed800b07e609dc9ab956f0fc6120c1d88119207103265df903b03a903162f083ec80170fd406283852c020314005841f2ece09d41ee87bf070a1f0c9ad894b021a0f4a005c0c9055a031420f87ab01921c8c3f386192c660e14724826f0016441401a87c880171c8c1c2841f1c924694005826505524304bce8bdc84df031420f87ab01921c8c4ac87e6819303141c29601018a2b5414680c9018a0e1420f827f07b609bc1928a4507e60eac1d4811904aa10540bf8a1322d6506c66c93e519a50c9614680c5070a107c724861f07e61f241d58035220a18fc568428d818a2b54062841f0f5614140628385083e0fcc1d482550756046413f80c904de3f0c2e6828c853b1b94afa426fa0420312064d609018b031474c80c527c2031409c827f018a46fc13783db0192189c21695a5053a0fcc1d583b102861e841b98255064a13ac8d9817f17da0ca433793e517fa3ce4522432998622d1c865929319cd0c96850952b17da29141948e9b086633241f88c410f721a7214ec2770e4e31dc1d7426f818a3a6406283f31f15032606284db064903161f980c90e460314137842b247a269c1b0879b0f3e0e1c4ff89510631031e39187431dae157c37c40c5818e0fcc06283830f86032439187ab053a18645918e090fce0e9c096813d067a21f487c803705260aaa14ec3f3019203143e180c711820e0c3d5812d027a0a741328f8d223e158c15183d509a90cf63e18dea853b1f0c1c187ab2ece1f9414e40c787e603141c187c301921eac815920320261f941328275018e1c8c5138b230d3221f486e40c7818a0fcc901902b0fca03243e183830f56031c14ece112c221a12136d4ab1186146a063c723084903161ed80c907e609fc06280c7144e186413681191c22158c35090a10e9e543c5ce426d818e2c8c30c829d01920fcc1ed911f1c220d641b6874f203a2fac0698ebb0333191c0cc9680818f031c08c829d04fe03141ed89a2818f0a741ed80c907e619d488f8e110ac61d3c80e8beb04ca09d4840929508e212447f140c581921c8c1f987ab0c4609b40a08af50b62031451392b7026a0eb41328ebb2d663274063856b0ab613dc740855f14ea43e45d1833c818f4adc3bb874f0fd23bf40cc90f90efd03161f980c90e46188c0a085b10956120c136829d04fe0f6c24a80c5051e1144041898f11ee26cc4ef80c1018d114613f8135075a09546208451185103161f980c90282125447984a70102031423844a787e603240a084950e4623cc09a83ad0eee1d3c23890810efd125639184e5084b1d0c2d98776853b1514064c3f30f560324215872b1f820a72194cc2d1776304461086770f6e423a14ec3db0e56391c4cf811908561efc13f829d1da6125459189a284f718ac66640c9819209fc13d9029065204640a0842508eb28c45068a5f205910960968b23104a23a2194c0c904f640a459186190f860e0c1f9827f205631e43f18329084a5b8c5068a5f272a5b92212d20304ca0e0c63c88250f56437475d84a720290ca690182650f860e0c3d58aa5193909ee1f980c9070611543e1827f04f604640968141065211d412a866f1f86109422884b327ca4212212c61f084911d613f827b028203243e1812d0652046441283f3070611543d597670fc611d42668451096645ac853912f07de193c52f908516761b2480f44cdaece1f943f1827f028204641c184550f8613342418eef141a3b72266c3db1f660ad223ac7e5023226cc76e84cc865309fc412838307b61eac13b8727065211d4344916f1516248c54189df2bee2a4a23ac4750d6d09ee13f83f301920e0c22a87c307b640ac9018c790fca095413d866f084a114425993e5195e3c0466c8cc5210a51c2259caf319523304b5e8cd288a32bbc65e8ca32d7a3332212c42508a249140118edc88a32a0c76e442594e63b7213dc3f320561f8c62d40c9819209542128b2304f609fc1ed8451025a050475d92d5096511460648255084a09fc13d83db08a2162c259c4b318a2314c9f28c56896719bc2ac8683143233946578c03210a49143da837d096528669f28af317fa2d0c66984331ff51a0e5fb8a3d17d919be6168c2927ca30c22acc5591821162e806842488a3032413a8265084a4b5486794c924aa17a48bc40c9a15a046414e842504f609fc1ed80c9142645ac2288c47189a492461e4451899a15642288caf24923362228c45119a61b942c54451841249245948bdf086611422c5ccd316762fbcafb8a3d19ad15665e98a3d1b51032608c83f3053a2c8c30c827f07b6032431f89050b9a05b43378a451c821a0c2ac8575246e3a4c50c442584fe09ec1ed8ae3023241d48ae842504aa162a8aecb0f158231445e18c53180a312c1be818327ca4aa40da442595c6046413f829d07b610944d1c4cd22d6429c8ae89a3225d45ae5668ad92492)) (q (ReplayFast.packedGroup 6 0xeb414183f0875b0e645ab8b53075a4aba341c39905062a9a1c0c4ef0c321c7480392dd2dca152c077876b0e5a46043f987130c8a0e021f8cb6916ba28f41f88f38885b4b34341978107321a6436792df04aa1d14216870c8e8b10841698863014616244fa470daf021d2457f46cf87322a542e5939f15691a663a686990d061c343a283990e3a1d24a33812115562f1c0c187cd23a61b3cae7474d87321c742778f4d18311d16a33898b28d204642cd84830b9a3564556470d8e8a2ae4a15874917a11b3e15b978e8d430dcc8ee4699919e30621d1c7cd074656da212c2db13e9022e005808b02661094213909919a2497449986e70dd630fa212c08b02661c7466886990f52188c97a84248d331a6c375813305061a6449991d90d41109609982832126109234cc1330d360a0c38e86eb09de3edc7a686988d431b9c3758ba5197e2bc4a318c7e884b1b9c3758bfb0dce1bac3498ba48117002c04543a38f621ecc1d18b0081171a0c3a492cd084a022c367842d12d21f4496f827f0b9a095435046cf956252845564425884a022e715808b19a21c343679781259a2c14a258afe8d9f1b3c3d991fb15364ecc54b408b81161d343d4872b295d1d3604586830e9a1f343d98c968e9b187c3958ff528ce1f443e687b104291b26241898a8117022c31186c90d051d2631186c887470974ad9408b81161c34668978116425e041d1470d99a21096966870c874751a458d83a3153d022e04589630e9a1094bc0874915391d3621285c28e932c64a258b388117022c467827e8e1b2d2c3e8408b8c3e159c85285cd011656d42f5408b8116159c3a48e55043e1c323a4cd9f0ace187c3a18e55179e19045e6835b01a50ed627783b48e8b0ddc97d4741900e01ca33ac3910ce91be62b78329102d1b263e8898b23d2519a180c3011db91ad63758abc8d430fe43e082b520a23f5445d469d8cee589234cc6eb1f6a2b9234ac09717e11a4ea728b408d231c64904468f8dde26aa342cc430f991a0eadb87cc8ceb1a5c5fc466f8b0e1d320a4c02d0291193e1278c608c4b1a3c76545f98f5238122f0c79d16e5162634a8e588053162401442178a8e085a2e4c40f2f21040e03081028b6756947e545b1885e27e22c5c00b2255019e027806686931e9c1a44559871a3ca2282c3f92e2113a65e587d089cb020c043860e89b710a499444cd88464942259c7b10f5e288a255c7c30716205c68691e702b20ce439c44a78aee441a24acf47121e449222fc22308bd12060a5817c88eb0f8c64644598c4a497a085c10b216d06f6b74915b037a52ea228c625254510b6090946688571d0c7b34425883a0e7a1fac3f9046217a49e284590fca23521d1c1211699086e10d822d07450fce20e871b0d125ba49c0845a87e3060c5c643ed88420b4c44043dd83f6034a1edc21d045e1d121eac17d20aa05e21e4d1f726250ec616a92b0875f4f2c09943ad8e321d021d5c55f0ae10ea630c9152874f3bd426a43a3af820ca21c4c4e901a50e1e194871287030b640694359984e30442e78c1a86531d643ab80d2864b0af4146c9470df909fe3e889010f9909d658e8b290b9e2cea137cb2926da311a136c5dd132109965ba8672825b04b45e94229a91631f2096c12d17bd05de0c18ad28287050c5ef87b517f9050e3db87b9195104f6a3e8c70827332b466b85cf190904d66668aef04123142096c5cf17dd045e3a1871922be1c3c3cb8fe0821b2b9c56685cf15b1032673f81328017002c3e080c9070a107c72487ab0d21032600587bd07e6002c13f87c1022e0e0c14d95132e462094b4280c90e9255e471a977d0562309412a8ec914e5032608b8383019209fc086812d07e6002c14d87c12d0a20943d58139023204d4132847523dd04d62c1800a825b002c2c392b71131045e1f98117085a043430d838102861ad40054117822e043406483f304fe04b4215923d133e0e1c1c481191da611d45918036825b002c4678117019209fc00587c1021a04d408c812d027a11d48c2817716463cfa0bbc10d07e6002c3d590dd04ca08a209ac3db0192002c08683f3203a2c8c09a83891d7605da09ac10d07b604d413f80c907e6386400587c117da407430c8b2307560eb43f1826504ea3aec867826d0fde09bc92a861109b2251c823426f8c3205cc83b930522b2399c28c426d968a339c62a8af72aea335a0bbc2b1124a0ad414c80bb1f9e3e620a3d2ab0eca5aba08bd00d021b09fc06483f300161f04086838305360cf4b42811702ee051c08c8475113255e42c84177a5e6486c3244147821a0fcc09cd20300160a6c3e0968507b655e42e48eba821b09fc1f9800b07b6233c086842d1d32580449988672d160dcc12a8bed0652189c0bb83810285043608b83db01920fcc13f810d133e04644d1410d87b609fc06481170016233c1f98135021a3da44d1811920ea04e40a38ed3076209540bb901d1e7d05de3cf87a1156e124425f872d09a212042a58b452ae231520a3c13901920f6c00588cf0f820fcc1d18e9f124904e613f811701920f6c0058135021a268c08c90a11ed21f041f987ab07560eb43f187e504aa09d474f85f9014e1a4c2e68787090609b209ac9330015045e1f9814707e605044cf83db00160324467827f022e020c04080b7018623dc4ef80c104dd045e0a081350282) (q (ReplayFast.packedGroup 6 0x1e4c7fa42e1974e0b8466e966f06b70f848458c2c85c7109c12a835d22450b861b4811587c230b467194811d2e0b8c66e8b43057a0b8454183e31ef62a744f387c323ce253c22a8115095a5572171c97f16850b865a98ce505c21e641f2872307c2505464683cf16865adc7e382e32d66398422b845d20861dec00f911b02ce159c2d68ed11e910b865a98ce507c25054170835b07c6115cb448c8d0fbe47f2170cb5319ca0f8423a82e08c9f5054667864f13ce4b8c4ff89f707b207f4121970f1c3639d25a9c761102e1f0c19c91e6969b002c5d34b4ba94607525a4cabb02422f4a05cc72501712d064cf8ba0967349bc01a8ef893f3037c85990c691ff1d8c2a843698e365f0437783e3102e27e410d83688ddf0f8c1f091c512c2002c041802d010a006c04080232f820a043778f4b11fd286650c8afc87c310741c583e113952c9e73f8712952710a43d38a92964b3ebc3e643ed8e521a241f68288953b0f8c54e4ad787f23de2502c72106d65cdc911953b2f3a067416f8ad6906f108492845e1921215bc2eed6ff01a5071e2ee861d0f5212741268561240a09b425c9119140a1e8433590bb214646d40e3843101d60c2c1818b490bc21b847be412f825e487a086c83702191de693f8778954f019403f852920f92a56a3385c293e30204bcf490580b2128c3894747812e4b7a112c9050c421d1c21192a30e260894802490584862a5438c89052f3a0b72482ca952bfa108c12180850c4e24142af89f1031a227c3894a95abca5aca4f8d2a31cd20672482c7230486476c3be474784860b7493f96b30e8e3e8a389c24300160a02204d2eb2556120c12a89f086930d245138c02869310241a4848317ee13bc38e8f4d28ba2ff21a4c76108120d2455d8bf709de1c74b418b0b15ea3d349f28bfc8813102455d870f893e1c2638784ef2d062a9a204c1a7093e0cb21a4c90517de002c1a48b5917be15d42c3944d17a50d260d38c030e26120c8f884ef0e3a3d345fe8a950fd20d248a38b2486931c4c241973323e207ec384834908121e8ca2e87a717ed0d26389848306922c9254ac71d09de3d345fe8c030e26120c54a8b25a8ba2fda389d73323e207ec0bf84ef0e3a263c738900725ba03bc069800b0eb22d6438982b705b2474c5dd4b23a13e2eea4a8c95123612c8608c85b2960b2c145e94b1987f2490a582c5cf17bd2656397899495eb097457a49a38ed6268c37d4affaa220bc257ac00b16b12bc6571965927612b8e29090cc91bf20cc44585c50a5e237c9c24ad5808243b447380df1e6d13e627c967c8b5f2d242d748238a8e208a568c031003a0a0255ecf590a5e3d8255cce2d15151a3674e8f0d1d3a3a44766426b8e521a3413586b6895715bc81484aa956f1e9438b4ab5a2ca224cb7a4ab19e8e4492556c483155709541444aa78e4e1a241448aa589de3aca54fc5cf0c56280a23cc7c308f12a6eaa48a9a953b333c1b592e319b6488a501c57914052a6e58b812f224d2a5e3d88b7e93f3279c97189f91fb607f4b6b845c88f30e2c23c4a958d1221fa549c627222512b624c84ad1e792a0617f9194948b1cac0528627249e120c8eb4a3d95ee04846424a23990204845794a19963a048455049ab83062e3a1b4c81713560da419449f993ce192497149ab8c8e4b8a131c38d04c5269e12e97889347152c26c910c933f2eb43728ba6924b0a6c5928817124a48ba4c8ce1b0629262e5cc93f916f125363e1894c92d34c5c2d54963871647720a4c149006d098e131903091af188c46b8e2692c3279c2b78959a1f60d9a147c4ef200e4b7475c801f051d25460d490aa92970974353494580aa0a02492c22d06d115ce2b9872301363f7a338c5610c3e1c742898a0509b202242fa8671036d1dd63ba8518922f0214040831492270b3cbb9490185365a14abc8f450b0523ce19e80d291e3020c04280812eea0c5a474c7a11501230e01d933691031884112910287470e8c2b18880885b1e643ce842c91771c74276849112c122663fe90c491030e641d188678e3a476a183c30712c1215e31380a128851fce31380a1287d0e8e1d185610746022c11287f30b9a4812412c281048644ca3f9c3a30fa21bacb3247bf89da00da1d1c69b0116002c1d196192596002c1d186eb261516c6857913a87470e6404587d10b9a0e8c05287bf22a204ec2d847bf85ce41e443182a90f7d1f263d4871d0b0e469c27791e12e6647c40c9866910fe1fa48a2470f8e3a189c21194dd0e1d1efe72e88c51d7904f6940813c8d4f4bb435347bd8b0e1d6a095c191025607523adc6452de51d3604582230e1a022a3a4c6450eb64bc216dd3ab24c60b6c01b4137826e58b2387c4ef2ced0e2638e92630e1e57f41c4470d8852587a367c22b0852385c48b46b586ba02c2349c35d08bf10a41fc845e8d07427c71b9090884b10947d8442d9fc23a121f8c71d06525ee2045c00b01160e641f88683085a534c3a2442d8d060fc41cc842d011611cc37580230e3a1a4cbc782db29ca2a7c593944516361a6631185e31f411a4e37386eb0d251a0e1cc842d011611cc011871d174a5e3c3e082d90d6a187c76e408b81160fc4216839908e624cc37587c70d3618f4963811902423e0c77f43f1885a1a6c3758399050624cc57243ad893a5972045c42d0dce1bac04583990d06) (ReplayFast.packedGroup 6 0x3d72084c1091eae02dc05f80bd1c3a3d4405d8e1b1d4a38ec89d8807102600ec001879b0f42035405e80b71b2223149b8809105ce0bac48f8f41034e3d3c78c824500b2162c16e81ad1d1a126c1c28f471dc5042605b80bf017a38747a880bb1c363a9471d80030f361e844318f5d01aa36444f98f1927d223140d682e705de3b8c7a0810900aa39bc2c584610d364d024f9c0bb017a02fc70d8ea5016e38747a88e3b118a247e001879f0f361e8405e8d9105ce0bac8b18f4e8a0f431c71d40038c0a02dc05f8003017a141c79a8e1d1ea238ec4318f5d2276231440782e705de0bac4538f411e9e43548e88f650e162a0c2908f5a8a0f38ec01d85071ebe000c4318f5d0ca6599c403880f1026229c4318f5d01aa02ec9bc80910a9e3b8c290891e932f23a4771482191263c62283c8211d4a218c7ae85071eb2148c00180bf017a02dc71d89511e6a38745418f5092a33a9471d803b10c63d7429180d513ea205444d88a50a9e192c7fb85ef01aa02ec9bc80911d522542410c0eb1c763cd486380eb1e6a03b47a8880d10ea208447fd0bd1ea920860768f5110c627cc7ae45078a0e18164108ea48a0f364405f80031ec6131c4318f5d01aa38ec51185151eca141c3f4960c8a2b149c47f450790c602240018d910a0e14543028e15132e3fda541c8631eba03547b1913b0ed249a2001c00310c63d747b086511e6a03c41594a7d93ea38ea511c9f5114927ce3b48f6280073d844f9800293eb202489d49f390c63d742928553114a20244d18f5101da1f563ea8ea493470c847aa455390c63d7406a854e8007218c7ae8f610a4a268c75280ed01d63d442a98e3b1e6a218c7ae80d500be22944508809001e000c87649a390c63d747b0852501aa01e44d18ef300c207bc45e911c9347218c7ae8f610a4a035405f80bd016e268c79a8edf1c763d4401d90ed101e229c2a9c5531ec5273e71d803b10c63d7429293f0934701e44318f5d1ec214944d1800f00be38ea4d1c8631eba035488e49519dc6247e7ad88e9834e06ac78c81072721236e462937105ce0bac7a081451e9d218e07a82b28fe7078c7aa47d5a27638ea39fcd3d0fcd1aa63d28e448b5b157c9be45898faa31ba248c0972f0107664f981d888f3065448f446d854642721f3c4330fe50eae12a83ae873f2c5c6038b3686b743e41d543458c3e268a1a0cc1b18c652145c342e3a8662eb213bcf3d290506161cc8c55180210cc617418183c622f208ac20908a63faca2f406b830a2bcc0358c81030204540058ba714464fec24190c9011209dc0db411580162e9c0358185144604546298af319a6082464081810b5a30b496381b117fa08f60bf931480d71ea42d68c2d030210840058ba72a7a330411e861d1c0601ac7108ca919c633742be86792c5642345fe423d822a314c0c28af319a654f4660823d0b9a52b4654423d99a654f466081810b5a30b411e817f05c508f6014862308424c4c4748e5a83032d0c0c28af3030232040058ba71446542466e85ad185a08f49fd92c7284e120c5fe825507d2575423c423d830a2bcc5a181811902002c5d38a232a1233749fd8aad284d0606541835b022a314c5a1823d068e0d141a0800b174e06145798a7d11d659bc1cd83a10f120464354848307ee32a466090e319a63ea44a890ab0a420604869423d80162e9c5a1811518a60614579823d2a32334a11ec6230b5a30b454185df193223548738cdd00620e44af688db0b0e0adc39c41858b5a30b411e811518a606146728b43068e0e7c66e842300162e9cb3788db056e53aa11ec39f19ba16b46168a83047a0f9c671867909061aa412a84a1092244044d743e7814a08f42d68c2d08460b4c2c4886300b227d211ec00b174e16b4616968309b20f9c671874512c608f21f3c11500162e9c1cf8cdd0b5a30b462991bd056e13345478bfc873f16b4ac18c2c847b095442a8bfc830b16b4616818508460e7c2d68c2d047a595c0c284231506579439283e70f1e0d84acd89cf017e2ea21f3c1850b5a3914616423d830a16b461687951c8906165a68a87198216b46168423195215f4aed873f150e3304654857d022a314c31085ad185a108c0d38a7d11d62a0c5fe814308760dd411e84132cae11b454e82d9073a061408c862907ce2eba54ec5ad2cf630b2236c5ad185a0b4c8908ce32c9e337211ec73f022a314c5fe843b02862a1c6608ca90afa16b40d38a7d11d61e6c3f78629030b0dd49cd839d0bea11b41cd85f7047a01240c24a878b5a30b4b30961693ff1ca4b48473f822a314c47e8ce51dd22d0c227844d03fe0cfc92795850e7d12b6256844e8b5b16b4579800b174e0ddca15839d1f0e3202463c7ef0fda18a4396865908961dba05cd08b04aa1134186833f056e02e23f9d4a32922493a2d6c5ad022a314c0058ba706ee422c543839c8b5b002c5d385ad19ba59bc84545ad80162e9c4b8908a895b07fc341447585960c5208ad40f02290b863958ef50fe6303a08ac2e1150604541adca9b19b90b8e8558ca885c32d3464082e119a2288c6548ed1205904565a1800b174e0454a728bfc85c32d0c5a6811517fa2a4ca728cdc822b231c00583e1185a2bcc23a8cc103060b845d3811506b60f841718c2c88eb0b845d3811507c230b423a973302fe422c171d1d3056e0b8a23ac6190e3a)))) (q (q (ReplayFast.packedGroup 6 0x132c7af8f1900ae142475281eb035616e40868f61268a3f5202bc00502be3cd42628f591eb638ec2658f5f034e003c7b0853903fa3f54324861b2d121842007c5b90342418a002c0eb001e001426a40138a8e034a002cf5d070a3d5c009800f1ebe194c79a80051ec207dc001854301a65bfc89840139eba067c0af8ef3002614847ad808700120aca009c0051ec2067c0fb83851eae003c7af8003002616fc7ac846f0a8645247b180230bb9004e0cf80051ec2015c7ac801303ce3c6408381b9111e4f9c2f788cb1eb5015e0028f6103ee0e147ab80571eba000c23785431ec638ec01180e301a60c6c9458f19020e06e48c49405076200da009c00f1ebe3d747f98013100a38a471d4013911620cc25a801302a5067e7ae8f3501ce00147b083851eae003c71d858b1d4a44ec0cf817b101e07f445388e90b4f3e247ad458b81ce154e27f8f5b0a42450a0cfc0e722d900160078f5f1eba067c0d38e3b000a154c79a4005800a057c779455383ca4502002c19f034e3d74292800f1ebe19340f785bb1c76154c419858b02a63cd400288b4833f3d74292800f1ebe19340cf8f3502be3bcc2c585531c75162e2dd81ef106622bc83686351e3217bc447455381c643aa0cfc00f104e0e147ab8025020a067a28ac0e71131141e473880f114e433227dce3b1012239a249c80b090f239c71d43858906135c007cf5d0b9a05b40b18f351c763bcc1c28f59098e3d5c7b188e7100a203444b8875090e3d841228f19001e3d443b488fe890f239c40788a70ca2149486642458a8618ec0fd8f5b048a1922007c8e7100e214c4028833004601047ac81e100be039c6c8807b020239ac82c87b9090e003c45e85270a423d947ad86d108ee124c3fc8237006e01549d78f408927119c2e3448791ce2014419905900823d5400184391e2a5d2c0d381ab1d4a0bf4ab0438582da3cd40b18ef303c238ec02f8f5d01ce148c03785c51ec20e1478c807b0822205483e89a31ea2121c75281ab24e1121e71d805f02da3cd40b18ef303c23d74073806f0b8a3d841c28f1900f6148c208907d0562431c402883320b20cfc0f09081034e3b944fc4411a22e38ea1c2cf631c7618ec0fd8f5b222e008c00188a5154e0c6c06985470a2a3d921c1c809212d084628484f71d4a07ac7ad41a1a0b643920cfc00b121d00962f18fcd033e06847ac84c51eae30cc85c8e3b00821e643d0879d0b26084479a9667004a201c27d88531eb60b76232848884233f743f741a1833e3d7c2c981a11e6a12747ab90b908c622a47b085570c9207740fd81fd079e3c6477981010b7e054c41a883d10a622b424383a30bb106860cf8f5f0342142427b8ea51eb6057c71d8ef30b7e07ae5b3913a83433d7c7ab90b91fba223c0af8f611e323bcc2dd8ff11d11067e0b6819f1e6900962ab86230b2636440209667100e214c01284891eb21194b068f5b0dba52c4385978e833f164c2d38e3b1eae037c02084c921da3d6440388530049042619c8f4e81e33c547b640eb80463d8a05bc1671de5002629385251eca3eec7b040038c0a00247b080031e6a218c7ae86510a4a03542a788a3102602dc048803b1c7502de0758ee300063cd405b80bb034e06ac41040eb90c63d740048f6100063cd4328852501aa010c0d7881b0121000e0048f61000602fc05d80bd1c3603c47528f5101d63b8c0848843033e0b9c175891f1e9e3c640f5824f05ba06b407e912c833f042440a80bb017a02fc70d8ea51c7600ec06a8092821302ec05e80bf1c3629f475240eb816e00247b0888f1e3207ac05d80bd017e386c75280791c7600ec0788f5110c63d740048f610a4a268c70f40b78012000c3d085ef1c5e02dc0d388631eba00247b08525000602ec089819f1eaa10440f88f4f02123a9407680eb1c763d4479a8eb10ca2112c4288caa8213000c05b81a7022602ec0cf84111e9e01f47aa8f1500123d840f88e3b10c63d740048f610a4a00ec78840b790c63d740048f61016e3a940848f351c7606843268f5f0422059c77983852e9e0e0c78c438593ea210a1c1c0f11ea238ec48f90b0842300247b081f11ea9068605b8ea50012273c7b0410980123d840f288631eba194406a820f00123d840f288631eba1944292884b115e18da05bc8631eba00247b080d501da03ac71d8f511e6a017c3288f5508ba112c1908211109602cc8c889c28013218c7ae81091e6a1fcc0048f571c762b540208807102602dc9f5806d1d4a03b47a8844b1ea902de30280091eae218c0848e3b15aa201444b80b71e6a000c7ae80bb03560e0c78c8f5b02260684122c5ef276102de0d388631eba38ec9f48604801338ec0848f3510c63d7405d80b71de607840048f5f0ca6141c405880f10a2229c9f682451eb618141c1c1af132d09164318f5d0a42154a087ceb51e3100260848f35016e3bcc0f0805f0006218c7ae80d5098e3d64291895101da3d44863880920923d3c127810f00fe01ec7ad8f1902260022087cf5502123cd42638f5912a203b47a888631eba148c02f8ac3100a141a05bc05f02123cd400188631eba035405d810f02ba3d541c680b71dc605f401e84c721da3d64402852312a203b40048f511eb601fc56140b7800602ec087815d07063d540848f35016e015c0b18f3d1ebe09140d38493121d09160f188632282) (q (ReplayFast.packedGroup 6 0x14602882b08357052c75281ab108620240dc814b1d4a38ec47384fd1eb906ae0d585ef0802003477180151e3203f40c481e91ea906ae20080151e32052c7528f5f001a3b8c00184ff1eae012c2cd81f31e6a1b5c0d58ffd09fa3d647ae8f951112203c24341f381fa06a44169110835700540a58ea5010e13b40d5879f1d1a223402882aa83570b6420d401582963a94001817b1ec218240fd8015034e4f9c0d1801d0066044c05391dd1ccd00560d58f5d1ebe052c752817b1ec214fc30484ff1eae0034771859b009607ec001808701a607cc77980fb226a20a44188865111622249328f5914f6122400a82691ee206ec79a865317b509a637a831b08020b641648f4e83e705ec7b0814b1d4a5a947eb41d3865229ba0dcc4ff1ead05ee26c81ab1eba38ec071817a8357052c27e8ea483033cd40bcc00d1dc606bc012414b89b206047b08e3b001a052c78c8025034e3f5c0bc414b801a3b8c0d6814a830338ec06b817b9eb63d7c0bd8f5d0c9a38ec292800d1dc600f4443410f801a3b8c0fa81f9021e3cd20bdcf5f1c76158429a800d1dc600f400184fd1d4a43b40b68805034e06bc0d6887910663cd478c93b921ee5014779831b0892465c7aa840103e2110a0afc4c51eb1053612c93e482970034771804302d9042638d91da820b00348268ee280cf039487a404f801a3b8c0fe81f703f63bcc79a8f1903522762023c8e70ffa2b8a007d73b2f0a29ea006c003000a00340dc800f1eae06047ac804f1de604140338f5d021238ec1c180471d4a149429080812ac224547b08f5b02be11dc1348fd4821318747fc40678ac20012027c005035638ec02781811eb2003c7ab8d91008e149c3688f64809f053402781b902f5013e0078f570372003400280031b22013c7b081f70cca197c7ae8e3b0706011c75285272ac23d9425d830b003224744b48066809f013c78c81b91ebe001432585bb20da20f47f788ad1016175c2c98e3b001a0014001913b1d4a558425d8914809f01840078f5703723d7c1d88f610b7607bc2378e3b009e3d742928046809f00348c4800f0372223c85c8e3b000a08c420085ef03e606047ac80031b2214dc87b831b009e052c20f81d31d4a44ec06b8805251213e47ad404f86360014325804f00aa3a947a080792276035c402962f10ca14cc92d81091ec911be0dc814d02f50ec60a681b9001a07ec9f388931eb617bc0bd800f1eae001432586651eba2bc471d43858082599a0c0c005030206ae2b08f5c8303003c7ab8523008e38ea007c1b91ebe00143258003001e3d6403281ab1eba14247528079070a3d6c2948e3b2276035c0f58805101616e42df88511ec23bcc29c866503fa3cd47368f190106034c18d81811ea90e160d584f71eb906ae0078f59070a229440481ab1eb613fc3ea4385801e3d6429180050c96433471d41ab83723d7c002864b20f6202487285bf1de638ec0af913b1e6a162c752400f9c76003c2628f5c801f06ac752800f070744ec40788a710162144403881301ae0034002864b0a9e149429385211ec23d947ad93e7010e236c78c8f511cda002479a41ab8a123d7471d80e311320e0a007c0050c96003c752850903563d721c1c5091eba001432580e3033d06ae71d80e30aa5003e0828ef3020e3c640f3807b00c200ac0dc8f5f000636442628e3b1eba035c89d800f100a06ac4198f3520da3d840fb85430da2034c7b2831b22ad08466c8830a839f038c2a78411114906e62f48004808f00143258506801b06e47ab80471d4a071479a81bf1e32077c00281a70c9638ec06f800c8373011c75285091c76011c75281c51e6a06fc78c81df000a192c0d38f5d01ce44fa0cfc4ff0b4d011e0d380259c76003e01d816c801b083c1c1884e800b00140078f57001a00940d384fd1d4a011c71d816da276035c8b44057a69e262a012c00d000a13f471d8ea5004a00c400e8033020e3c64158800b2276201c40980d7001e3d5c02388c501220b9c0d582811e6a51e40b69124804b0094158800b1e1d003602b800d02c63d7a006c00d1d4a009402b819f000a0034752850d0a1636440e7419f820a002c48a400d9ec6008c02b800f0b9a134c71d8f571eb611940028ac72276035c40288c52682225c173869b0d463d0402a815f0e263cd47a781ab05d6003478c8f511eca07e419a88cc80af3bcc7ad800f1eae3d8c0cf8f5f00ae013c02a8ea51c763d04351933e833f01840cf41a18a72010401180610006037c0f0974b212e201441f88bd06363d54069843503f649ac78c419f800a13247ac8529001e3d5c71d80411ec6119403f8153100a222c44b97450d761b047aa816d1e6a2b0c7a8919b0dea138202bcf6300463bcc0078005004a173402b85bb1ec2067c0bd8e0700165bfc558419f9c7617340078f57034e2b1c75281c502f5015e2e68ef3001e3d5c0028025000638ec26980410a6e015c0a98805106639ac78c940b02f607cc8c490172809054e0398e3a80af003c7ab8041034e2b1c75281c5037e3cd478c87052ccd003e00284cb098a003c02b40eb8a123a9202bce3b1eb23d7c77985bf0421003e00284f7000a057c79a84c51eb238ec2658f5f1eb6015c0fc80eb034e06fc0078ea51ec244ec29c88050c92225c2f78ea881d7465c4a6925480af3d6c012800502be3cd42628f591c76) (ReplayFast.packedGroup 6 0x3b8c5d58f192e923aa2015cf59004e3d7c2dc8f61001e3cd40048f5b0a52192c3328f5d039e38ea013c00f1e6a059c012401d801e3cd40128167001e3cd40068027003a0f541118050804f003c79a82231eb23d7c2dc8f61009e003c79a802503ea002400680510e76057492a963f006200ac01980f9004e02ac30d861081573d7c2dc8f610b6a16f471d800d1dc600f40048f5b08d201940078f3500fe3f747e98f5d00ae038c876880511161fd4ba280618d020de43c64051ad1238ec0068ee3007a069c028816d1d4901460078f351eb23d7c2dc8f61001206ec0e686111fba1352027c00f22ee3cd2012cef31eb200247ad800d1dc638ec01e804f004a4392027c04f1c763bcc7ac85c50b7e3d847af800f1e6a198c0fb800d1dc600f40048f5b1eb211a429480511eba038c8768805101e222c44b88a72e8a3aa427080610aa101467ac800f1e6a00247ad8fdd0bde14247548ea513ea226a027c00d1dc638ec01e8ef301f600247ad8f590a52003c79a8f5700a2013c7b085bf1ebe198c0548f5d1fba17bc754889b101201ca054c00f1e6a07dc0048f5b0a52239c0718805101e468444b88a71daa4ec4b9580618e5e17bcb038f64809f012c8a68025912222547f7880f01525aa2007c00f009e3d5a007c0091eb6003c0128f5d0ca2011c71d404f804a05e4752800f1eba19440738411114a067a012c0091eb601fc0278f57001e14ac0f280251c7602ac18d800d1dc6013c7ab804b00123d6c007852b00c243b440280dd1eb2468446f8ef3134602dc7b18f51004602d436040dd801a3b8c00184c90a6e3d7c7b193b900463bcc06980b780123d6c0fc9703021d01867f7880b0209013e02780611e32020c05b81f91c7600247ad800f0a5607940068ee30006017c01e80df21da2014405888b112e055c428831b041e034c29d85371eca3d6423490e52e8a18ac39b84e2816f003c0068ee31de638ec01e80df21da201446f815e80c3003c0048f5b001a3b8c2f88eb51c75013e0068ee3035e03aa007c0091eb6013c29485211eb23d7400784c51ead003e00780091eb63d7c0068ee31c7600f4b33880710a6166c16e404f816e3d947aa81e3001e3d7c7b080091eb601fc0068ee3000638ec01e80df2cce01844058f1510a200640bc804f03f63a943298f191eba06a445585091ead018602f8060816f3d5419781e300123d6c03f800d1dc638ec02f803d20c1018681f9666804b38ec02f80df207e0e12007cf61004a00247ad800f1eb211a42948065001a3b8c00184cb1eba38ec7b180e7007a43b420888051086222c41984b70d823d540f18e511e9e00640fd81fd1e323bcc07e81a922225d2c7d68150804b00247ad800f1eb214a4032807f001a3b8c0018f57004a14e471d8f6301be425c01188050fe622f418d80d303f607f478c8ef303520682012c00f09a1005601180030ed21d8c7a885a51ec9003e0048f5b00fe003477184c71eae012c23284c91eba039c2908e3b1ec6011c47393410c96201440786a3107e225c4538f4109c2091476786f51e323d4417c80fd03be444485f8ae9057e3d3a004c00f1d4a00240c0400f89fa3d740048f35001e3d84328852501ce0182007c0151eb2002479a800d1dc6003cb9d8f191c763ad42f797851ff900560048f3509fa3d740068ee3004a3d5c00a8f1900f603f40ef81a9016e0374001831b1eaa0cbc78a83211eca3d4438582fd1fb20b7a06ec00d1dc6002479a80151e3206a40ef80fd00f613f47ae8501004a3d5c9a681d5084602dc7aa832f1e2a3d943858fc6816f148c231806501ce012c45e907d21a6414c414888320f60494245814d077d005628185011b2200540e087e6802b005400180b70c124f9c7b8801d032e029a05bc4fd1eba148c0048f3501ce3d8432880618a9e145471d401589fa3d7429180091e6a039c0068ee30a7e139c7b0801503ca1944107854f034e06a44508f1911be51d47794015804a3d5c27d884e8013018475284fd004a3d5c00a808700063d7471d805f01c6239c402883f01ba02dc7ac853d08ee059c779800901a61b5c87b81dd1ec23c6494b8f550a4a41c41978f15087a3d9438581890bde13d2004c087002a3d7405b8f590a7a059c77980251eae38ec4738809019a3d7471d80e300be000c7aa81ed0566002440e8e511e9d02de00a80b70a46005406e80251eae38ec473880510662024071805f00064e147b086630c761b5c78c831b00f6079c83e40dd801a3b8c07d80b680c300340128ee300c23c640d68e3b1eae012c0b64061804a3d5c00a800d1dc6059c77980fb041a3d8403080dd1eb22af402840dd89920052030c01502ce3bcc1068f6103de003477180fb00c201e40128f570096000c7ae80dd029614947ac853d21ee0c6c81f81528297148c028d3850b8a20f444a914c804b00540068ee309fe3a942638f5909ee3d7401280dd035e06b479a8f191c7641fc40281671de6237c1068f60802b00540bd8f60802b052c752800d1dc63d7c27f8f570b36012c27e85030356005478c80fd00a23d040dc9135106222247b186a3091d06e60068ee31e823d7c7ab859b1ab23d8c35c8fd30d4631f460681330306401c632405182963a940288501042101460068ee31ebe052c75284ff1eae13f47ae80151e3203f40018051014e069c89a882f0925))) (q (ReplayFast.packedGroup 6 0x6b63e687b116f906ae1c5959323264d6a0d2c25d2af506863d3933a833f251c4bf419b83362ed40d08fb5033d06860d085cd034a4bdc61341a5833620e45da41a1834206948c18c22834b067c0cd83a283432bec0cfd323184d066e0cd9345184d066e04b95651825065e5ff8a7f0906046490e4189957e2b0457c8aa915ee2bbc4d38aa083032c2c5278b0e82f7035c933907e82f3158431f86150bd219aa046c08d175903de0698ef501ed03c60788b0a82db027460a415fa36a3b6a0aec61f1c45055e70981b282a71ae4358868b180d05361d28f0e82971874a54414987160f22087c643199e3832082c10f0ace5bac30f8bcf1b3e3cb40828721185504e65a48b58824b1f94209841707265d82087c567043a08bca968f2d14e9042634586b6820b159c08440fd85b210c2075c6670cbe2baa051c7190ef23d9a047cf931e5e3cec7bc8f85011e3af204ec0a310f60272073c7e70f2a104a04ec0a3013a1c8c30c80e701d65e7453c80fd10fa157a07ec723208903ae0ca80eb2d8103c657a8bf681cf186439180a301e20bec30480e701d71f7c3ca841881cf186439180f105f6139c04387e70e46191cbce835a81471c8c30c80a309de03ac07340f18f564cb2075c40f0c121f9c3d582fa81cf1c8c04e80a309de505c16a8251049e13ac042861901ce385439186470abe1ddc3f484150fbe1e8a073c61305f61e4c99640a38e46252430c809d0e46028c206886b0e46028c30c87e701da15ac2b840a3810a1c8c30c87930fbe1e543c790ff0146039c9be40a38f26186487f878f0f2a1f7c04280a301cf566c2af40a38f2659dc04e86190e464344222409d8e46186421080a301ce066c951851705720d8407583190622027416580190abe1dea075c0e70e46186421087e72546145c15c819b01d60b2c17f85ac81d71e544c440e78146108439186190c121f9c3ca93128147039c30c94bf09ca182c3c9858d01d6028c0a440eb8c3210840cd872326fa1dd423a855e81cf0ed400582fa81cb08cc10f96ff1212034a06ec7a72bca06f438d92f4816f0d245f340ab98061b945fb40a984e60fb2030c709065901465c28051288e2dda029c0c90f99014602887970f860e8caaf8b9e80a3234c5cb862312aa0c04136404f87161ce2023ccd1257501162bc81a4805b189c21780a503b226ba00dc02d010a006c04382810e3e1c52019c03500420a02015d7951681009e07082c7007e436a00ac13d0271003e991800b16de009c5e48015162a00ac01985cb18de003c63694d307d9003e0138c750e9a003a019c02b0dea31d40138bc900162dbc00a8c0b008a30d49668433211600cc227844d18da03947d686eb04b241ca022cc0b00162dbc0138bc918ea1d346368033a59a0eac845402b98ea009c41c8bc8804f31d404b87cd0f623162012c3650e4a109c4f392e30f86333c460970f03ee193c4c84015808a00540198c75012e1f343d7977d18dd00565e48045002a30d4012802718ea1d3463693cb0016095442a8b6e804f01140158c73002a30d42c4800b0dca009c5b740259792002c5b7804f008e302c0128044809f4b3463a4047802a30d44f783fa808b00cc63a8133008a4b345e4404598e200cc63a802b18e604cc00a8c3513de1f343c0878512d6205c5b7872d07361bf4174876c8067005481b8c348057005461a802b11821d0c81b973718ea1d34636402b802a30d4173903718ea00ac60592610e9a2814636402b80162dbc63882bd0802005461a82e7026647ec63697371f8e2b5a00ad32300162dbc00a8c7507322f24a728027888231b200ad34518ea025c0058b6f2f0231b400a8c710f86216c63987cd2bea1ebc396958b18dd0096845825504ba4f2c636401d868e0af437a81330eda0bc43e687310e661e149c182f30816011442c401598b21bd49a2825318e9003e0078c73002a1b9c9918c74802b295c12a825d162a49e4392842106c231c41609704801f30d49f78c75001e4d145e4400f8dca295c12f825904ba0954a2e867713d227b41ba87b727364b1c23380ff0ff621a40078c0b086644e4226844f078a0d2c0d4884c801f1cd458a8401215256e463891dd274e1e7c19f95771349003630d8478801344a489d40039c760034771803d000600947ab84c51eba038c876880f114e00247ad85211ec600747af800f1e6a153c2a8864d1ec207dc00a4025801a3b8c71d803d0e820034771801d1ebe166c71d80091eb6119401e8853091100760068ee31c7600f4001800f1e6a00247ad807f0992131c7ae8f631eae038c473804708ca4d04402880f0d46225c4538f411daa4ec476786f50bde3d4417c8fff1ec23d5431680f0800738ec0068ee3007a000c0048f5b1a263d62001c00f1e6a00940fa8f5900120034001801d004e3d7c2dc8f61005608d40198f5d1fba487c7e98a5f009e05644a689cb2d12492a027c00f1e6a07d4004873b24aa46ca019cf59004e3d7c012800f1e6a38ec0068ee3007a07d42da85bd00123d6c234852900ca01fc07181cf21da173c40288071116412cba2803302ba03e43fa8061025100ce7ac80271ebe00940078f35003a00ac71d800d1dc600f407190ed100a201c40988970b723d840548f57000607d411a8d9102b200cc752850f00a614447fa8fe88067003c79a802503ea3d640048f5b001a) (q (ReplayFast.packedGroup 6 0x954005892f00fe01f40da89c704ba46f448189d324f2070a0dac00b125e0034a258bd9136d00660d3800d01160e640f289c6801b4c8c1e4801913ba003447a807b00f206d48e1811914ba453c50591c1075500360e0800d12420b1400c89dd00f201f44e68a91020a29c491283aa801b07041ae8363001a0e54544436383820d8a1cac1c1034e0c1416291cd14e21e9c4ff436386c6291a1aec1c106ba26c21b1c1c1077d0b160e08a5d07aa0704162898d06ba091c4d8435d8382002c9ec895a858b07041d581c1058a24840e0807f00fa0d7454491bd251a29c21aec1c127b226c41ba967f001a29c452385cb11d61edc4fd8a91248e51741ce85750af2120c08c976914150b160e0807b00fa0d8c17395e503822154a728255279629c20e0c0192c921aa40e041c393264f6449741c1a81a070c0e094f3156e1eec3d2807b00fa0b1480d8f2107d60d741ca43eb80fa01ec7908e7d00161c0c42d870722ea241c7828f1d0896264c8e9892e872b002c396807b00fa39f403b83950c8e140c8ba809b1e0a034c91786e1066a23acb9d8f171e3a3c8c22586c50dfa274a1cad611072a3f9a1aec3eb1e3d0b163dd89f70e16406a0e1c1c10c7650320e0cab7058a1eec00587a500f601fc03e901b03823c9479989f719aa3f24808885b048645d44838f131e163cac2258903125e0974a2489c683832adc162800b0f4a07040e186ff0fcd0b163dd87a500fe01e403e8eaf161227dca06901b058a3f24808914483cf0b4c20b40b1801624ba00cc01912ee0eac1cb86ff016210740f340b18162006403d807f0fce49b430e8a472376282a058c7db0f521f7c50580b111ea006403d807f00f247048dd895b148e1eac93640b1803202c419f807900fa0d7417989208793291c1dfc07b00fe17ec2be8a2e80330efc00c83c907ab291c03f8fa9145d0f26005807707fa0f2449d918d27b2266a1e4d2410bca01ec03f91bb1f52278a1dfc01900f601fc5198a150afa17ea1d8c07f00f23afc75343ab8016256a1b1d1d313610066005903712b600640f3d3d913610066005841d0c0e0eac47a81952cee3b648f6818f082e1fb400c81e70e160d8a1d5c95b00f601e437f976d2382282a1d2c9c102f2270a17dc2fb070a5e0217dc2fb070b025c1d142fb8fa20e0400582fb0ba62a8c005934f0d92563a1c0c3a3001612440d642fb834e022c04b9781070a095400582fb0f990a3e1c0828e870b069c3a3808a8457186410340dd81ba08acb7442c9859206b21c1d4cf03590d264d58b5e857f1f3415f88552f290cbe04387be865b06ac3f6431ba1163042185c9132bc90b5669a87e6802707dc009406380c65d1a09ec17707f204f40bb82312dd20aac09e817714ca08c42e69695027a05dc118845d0b9a04f4155817705aa18cc5328fbd0e7a14e42a58133067e5adc87d836b0ee21a3a16ac2ab027a05dc213872b1c0505de09e83990b9a17cc185800b027a0aac1cc82530c3a173409981770102021c49c840511a2289451489992116007412a890b1f7e4654aa18a1c82ef04f415583990f861fbc314817904a604cc3e687830f5e3a8c2fb82d50956305c46c817686170e6409e82ab04a604cc4df87cd178a0b562f0822f845e15a4ba042ab84a6002c17e813d02660e6418582ab143a1f3416a8c4285570aac49c87cd1cf60b5630f8a10855715bc3e692ab25d6519c3d782550b360b544f28c5d07d2242414d91cb05550c2e17e8133193e317c4bc85c285bb04cc16e42fd8a5a04f617e813d2576002c3e38057026625c4592413d87320bf409e800b0f8e015c09992ab25d6094c3e6946704aa1ebc2cd899d18b90bf61cc82f9801604cc7c18119152a3e0c08c800b02660be495582550f9a519c17dc99d1cf50be617c8f830232002c09987cd28ce2a5a17cc00b0b9a04cc7df82550f9a2c94a3c8e7a85bb2c942e142d9801607e216acb6d2f022c42164d09f03350b0620e845705f25bc483342bf95ca1bac34a42698e962bba128ceff2f525eba127c6eb00d509260bc82830ae5091653a87ec846b42440d4909e84671cbc494945d208e1dac2bb857d1031087e226908b067e0954b8d831080cf078c033412b884604aa10ece391535085e30c87bc842318643ad420d885e23c20a1d28f028507e60288bac83e746647b841e78456085a0ecc3e51f3907363d9885504aa07320e7c25502324dd20e6c3af0f99028e05193ca835b06b40df8b97213206e20dfc1bf037206b4213893f139506fe0dc81bf172207345cc96b103b107360dc81bf172206b41ae8d9504e65c520dfc1ad0e9a07320d6d323037e06b45cc41bf96c6073c5c981b90e3e07cc0cd978f056e079c5cc8fad037e2d3a0f3c1cf03ce2e4a0f9c1cf1726172c0dc41e78ea6406a0efc1cf119e2e4a0e7c1cf03724c8c5cc86e9026625045cb41cfa6464e7c5cc41b9837207369918b988373073c0dc81cd17261ebc0ef81e58d1232220efcef1172d06e609981cd0371073e0e68b930f5e073a0ecd5731725073e84a8b90839b233c0e68b91039e2d3c3d991f9172d073ebbe81ac839b233c5cb86870f8e1f040d6871b2f1e1d4c9de81cd075e032436d84c5098e24141518057049107360e692cd169d07360d687532b1506b609981ac837f025c0d641bd8b0e0fdc96e8981037e5cca0dcd39f1725) (ReplayFast.packedGroup 6 0x1cac07f8409014a29fc31386a301ba04649fd8c6a81ff1f0456f80ff18d65214a1c8c2117ce0a6c0a440ff8e56178c136849d1c4e356465a8303022903762f1849d005252aa064d323074a013c65e82551986312c0648c2101ba2f9c4ce806b0dca4b4c39792d10ed61db424184d90a960cfc0af40dd86ee0e7408c843325423ce40ff823502fe2b7c18287f70fc2087a064c00d2646330c1d2804f197a096412f867918960b9c200842124a22f9c1ba92c70192037437d91bd0e6642a44349087261e03fc3c183c3078e10ec08140ff8cf203fa06eccc3258e0dd40278cbd04b2097c33c82e701ba03feb158c9081bb00340358a430f0603fc23587fb10d203744dd961c81bb08fc85483270785032637292d30e5e4b44494876b0b322062027c00d1986290c173869b2d6201acadc82b7009e3084968842124a22f9c1ba8855258e24a4024823b04c203fc235917c809f1ca41bb908b073a0954946811915be521463585e3192500761d2932301ba00740278c4b0192044414e922702490a7659983471ece0adc9e5825505e1044662581111ea604960358cc30cfa04945248761192232643da9529273612ac5f3411198961f043a9875d024a04448e882df1ca65642092cb33196a5794aba8ade82231d743e08a490fde190c0928edc81934c8c5998c4b003a0e9465e9553102e2ccc396829d2a6a01aa027c0dd003a0e9402792e1053e1cb40648c490222025cafa4111a5c20e645f08753259a1ba465b40c9927a04441cc8753019104463e1838b2dc204442669475083504463d3901106721e8c8e8811107990a7e40b92e104f22f8496686e9244e32da13ccf53073103260e683dc809f037400e83a501922cb449e827904aa1e9c486885516061f0c1c596e107d24274420815908aa0a7c17e804e81931bac3e687b1163d007699183a5003a03245998cbd1842312c12e834710aa5abc9f28be719865df4035401da6460e9406482c125c2312451b8c1d07924e7c65b9093003a32e2160cb2d05820e8c9f7977d165d0b061298b1e819324f412a80c91666308462583472d5e3d4c66140dd874a4c8c1d883d505820fe406e42c1927a1074ad896ef1ea60fe416043ddaae62f8a1eac7ff07a9032649e825501922c921eac3b107aa308456f83dd06ee2f64a158c6a87bb292412a826704f22fcc08c812118d6178c25185ae87ab0ec449e825507aa032624f80c887ab1d8442a83d50f86279c40b83e306d220ec4fb8f931ef2253c797885d00050f56845885517650ec61d88cbd07920efc51c8925273e32da1dfc3bf079304cc3748933196d0efe9668be087630ec43a6955087630f8c3e1915b07622ccc9618c2087631bac96f978104aa160c1d5d3ef165d0e960059323171e0eac1d243afa73e2e2a1d5c00b0dd61ba45c4947917150e96991800b171e0e943d88b7a874b002c99187cd171d0e5675187cc822b046408a43638aee48cc9a142ed86c60bb41778da086c735dc1758d7883eb07d487e42fd964e4742162c7f10e3647d42ff87e6850f04cc17e87ca8387191470e41b5adfe1d2406940a38fde17b420e977880ff14e41ee407d883a272a03dc179199901e6350942a80ef2ab49fd4051a8561e2ca1b4019823200b2006c00d050e003402880770f661f3437488eb28f20064028800d00ee1ecc3e686e911d61bac03c83630b96244200cc019242e014203bc05100f20d8c00c807712f602a490b88fa80ef0e8c0064051801a01444c3807b12f64fbc03b407b80a2261c006810512ea40bc4b6405186c60a0c006807b11d64fbc1b1800b14d21104028407b801a01e41b188cf0016172c028891b29ca07345344079801a01e41b1807b13521d0c46780a311d64fbc4d0407b801a01e44af87b3074901e603e80191f5a002c9ec8926803306d400c4077919e23aa00cc395001a006403b8a690e9a002c4a9807b00fa474c1f089a880ef25c4005839500f2254c00c807700f601f48e989a9083a272c42a898680f3006400687d32e6e01e403f8133012e032434884f7098a1424475972f076101fe00c97370fa614ec390953b1c160b1403f807d162e070c27a94171f0101e6006807f00f20ebcaea84f70a123b021cac3ab001a0b1403d807f0f061ecc1df83c900160e5449d43c98016249a1dfc00d0f621ecc4b693d9001a1ebc475801924221e0c162807b00fe266c1cad2e30c5217f2162c00d00320b143a68395143640bc1fa8a4c872b00641ca800b0f4e1bfc30c92f4872b0b14005807b00fa0e54493892b06fa102a1cac1b5058a00341ca87b307564f644d443ab801a0e963e681330dd224cc475439580f601f48e9895e858b0034143c097050e5df43e687af11d50a1e04b82c4838704c400c41b5aa1a0062058d46f02d900660068019012e1f343d889bc803302c44b2800d003207344e34019801a25943d9801923f2275a00cc07b00fe006446e81b50c9604144e3800b125e070c4b294e51206392c4db91bb0749070e46081b5020a271c8e689d2836b00340da8363050e271c1d182fb1206002c4b181c2836b06d41b1c00d06bb04cc162c13d0fa106d600681b5138e23041d141b5816200344e1801911ba01ec03e91d31326108c2288a09136d0066005892f036a003400c81c1812e2c920dac00b125e06d44e18105138e09741ef8902836b))))) (q (q (q (ReplayFast.packedGroup 6 0x7364b88198834304f45eb412f82f204bc00581a105564d3c9e582552116073457d41a183421e9c0ec81330c32081c12441d982f204bc0ec821b126609fa124c68927962a940e6c7a7083a07341f9421b9c1606843d3821b083a4bd4472860125ce1fc4a24960a843707640d0821b26ae2f5a10dc1d904aa06620d0c3f90e3604cc09e8f9c83330a1c00587810f5a1ec43d982dd17620c94580412f97b204bc30b87a7083a4bd435783f7139242e2097c35d17b2086c73f866f17b24adc133812f0f4e185c5ec86af25ea1ab424d81a1256e0fe41338c0703321f5c49983691d663b9c27890fb0565086e2c387a709b61abc4a141eb8f6a129a0efc07f03f62e0a0e6c21b058907260a981c9017a30f20e4d34502a7054c0e48bbd001607345b041c9986e0e8c0a9d323187904560f2802f0732002c082821d00d604545e98b59180219f40a18bdf0aee40b488381392bca2eea08ac7210392045424193430f2e070435c8255001607940178399020a54eca0b885503be170c5b5895d170e054c2bb892906fa2d7caf292c5155243e4a5b865a8393087400581e5005e0e640858b79163a3214b5d83750cfa24a43cb83252a5202746084115843a07940178399020a09240f585a3280e0454af282530392400c6564253a0062ca2124c00b03ca00bc1cc96c30b3907ae39087971c79072633e9003064a306a08ac37515b24fdc51e40b183f6106a017d345199e1f0c0f287212bc607241f4953b1c7e02c47558259005e0204043802322123e6c72e8f791f2e3af40f58253157102c671f87212bc6333c0f2800b01621014124811484b315644794249908e4af406942258ee61fb20e0c74f241e1dda092c0cd01a21d4477b40bd812e133c3e887b10f5e04f400580bd12662e0205ec0970fa204f4bbe8225099e025c3e8813d0f5e1ec43c284b30df202f40928c5d16ca50ac5694125812e1f440e084cf188617340924225899e025c3e881c10f5e1ec41128c43192a175437b8c5c844b025c51a8b248383070426787b1012e1f4409e800b0f5e5df45c041c1812e1f4409e977d012e1f4426787af0f621e143c0839d0b9a046435284830b36356462e41259f7e09540e0410b80162de41398255020a042c56682250856579418d410b834e0492031c7a7021500360068062839f0034aee40b3801a02ca0e3c00d1e21040e006810282ef0034576415f801a414a095c00d217d03fe00688bc802f003400b40c9801a1fea052c00d10dd014e0069040809f013c7a98ca2809f32bc594938303fe0d1c0d2825d15b2422c1d082f71836046404484232346108c6578b29068e28c4af28627270607fc09581370cd20b6c212872d0ede152c45d401d803a013c02993231989014e1418723003a013c99180530bc64a42029c8cf0a8a233c0058b8f196a31ac64895290b9e1674a1b848315be158c183404f80a654340274053809e014c20e80a50e9a32ec0058b8d152648346538add1966512c63440a580a6107452089ca80a7002c5c68a4100a6334465980a515ba512c63485e31f060f948738029027e0a4c13b40a5948246e2029c00b171a1d345f28cbb15262b740648cb300a60292064d44b10aa4b1c0e78c6880a7307c00597ab1719013e027800b00a603240bb80ff119e0eba07fc17701fe233c342800b07461c8c2b1862313e2071c17d88cf20d243840bb815f06120eaa0afce5505f21f4207fc17702be0924bc08acf162603fc54c424998ca03fc56d415f940211cc0bb824902be528458982fb18c9092666787c30e46158c31389f10ade4b8c498824901a5057e65883811655032665d83a3012e032463487d10ba2323a07fd44b0dc503260058b8d1f22307a029c0530e4e04943138c890ac618c4af1828308fd013e0648e0b0192013c65d80ff0745013e141804f07310326005815f01920a0c1cc87c3047f101440b92e30e9e409411dd0f9223d05de1418132819332ec1c280c882bf057c029d479197e1ebc24f805282bf1e9cb1981259ea6232208ac7c30e42041446092e32bc6409432440c9971a2cc4bc08cba809f108492882cb080a0e2c392881725c61d3cbbc835517b9007600e8e0b009d02963d393cb0d661e7c3cb868b1cca58448b0404f803a013c05280c90dd60e52088c0bd017e3c22064cea3099e0efa052c0a5196240bc64540a5814a0e9437583a30192044408a896328ce3e1ca358c08822b05dca3440ff8842494416582cf262a0e2cad680ff14a5044637586e281931bac37183a50dd64b7c12a9469074617342ea909f02324fbc25c899d18cd029670580a51d2e0efa052ce970e99013e00e940f264600741d2804f019209543a28c2106ee0e7406482551896292408a82d1014a1f941828111024231ac2529018814b312c06482550e8a308408c8115056e049438f8319014a2b7c0908f8318d50496524833f06be3eb45f386f9196a54640168ade822b1d146109421197a1c7c524978f00d65174241811122460c5c19f835f022a32d437c94d117cd0456a8c80a515bd044608c87e5060a0484ac68c6a8193422c08882d31841013e991801d074a03240274111a1162154610883717cd03feb2b80dd83220b82027c04f197a4f94035908b18422154a9a8be681934c8c66183a5009e32f462580c9056e56e403582b7198619e412a870109b2) (q (ReplayFast.packedGroup 6 0x332a108c1cb017a0e8c27441f38f8e1754128827e83cb02f41cc81c3811a216a0ddc61b038625ca02dc1bb111e016a0e6c0bd04f1072e05e808d073210fc085c61f0601005e340867f270e005a07ec08b03990236085804f011a1e5c3c7800b0c3e10fc8aa85610bd223548048881049a03f2085c10b009d04f665786e519450236046804e82171f0c1fa408d99a21f0c1cc813d009e05e43dd95290f8201ac00587ad0f1e042c3b081cb16b22e845b5808d005657d457e861f0e56472414341cb873201ac14e81cb27362fda0e5c39900d60a74a3286e5073217ac5e1872f2bea517458584830689042e3dd87c30732013c085878f0c3e08cc0e5872b23923f041828121258e2c8a0e5c10b009e05e43dd87c3073254a409e878f046607942b381cb090622040f941cb809e1e3c42f87230ace3cb430f86cb0422072c6cf8bcf0c8208ea108c04f0f1e05e4108423382f2002c0fc83df11fa08462f489e083e754944f041e599c2300ca728b46827b14b4027410b83e6013c0bc800b0f761f0c3e087ad021601aca948b7917a6519463e410b8f860e643d687cd009e1f043dd89db04a103f619480d324c60b3407e404f809e04f48e3404f8f761e5c133804f053e0794108810b04661eec3cb826f12de328a137c7bb0f825064035423392de337a085c21102160794027829f04ce1eec3e0806b0f5a08cca148cac84671eec3e0806b0dca19dc1ba87ad28ca59042bb8b292856102456c421182161d8413381e506ea013c14f87bb0f8201ac3cb8c63190a25bc63e825127ca097c119410b83ca013c13387bb0f2e1e3c108800f190e042c04e83a918fa304413792c3163909be3dd878f04560c1478d81c884231eec108826f19b1084602782670f321864b7182110f7604f41378c9b0aee167c090827315cd09be133804f0f321864b71829f042204f43dd826f195a339c2bb859f147a09ce0c7823a84df099c0f2804f0f761f04035813d0f1e1e641ba89290aee32bc04e8c1b04e61c5cb96826e84e7186456c950d0242313c62341e5809e17bc13387bb027a1f0c5e980b70f761f04035867d0f862f7c2bb87ad03ca3b648838bba8217042cb5d4249853a1e32027c7bb2a52099c3e0806b0f86013c0f9829d04e609241474273aa5244545ef42498f761f04035804f03e60a74133813d0f8609cc5e98be70c5609241f7837717762f4c5a482e5140509263dd87c100d6013c0f9829d2a52092214ec6770cfa337a139c2670f7654a41ba82498f5a1e32027c7970e3a48d402787bb2a52099c3e0806b0f860a0c6018caf2ab63382027c7bb2a52099c3e0806b0f861eb43cb804f17a60dd4124924718f9092638e9234809f1d843dd952904ce1f0403587c30f5a09245ef94651946013ca1c8ad8809f1eec9468a93009e311a124c71d0f7654a413387c100d604f43e187ad04e6092465e8ccd0c5650dc5018aee84e719dc801801d090609cc147862b286e519455d94fb2d050a3eb158bee84e709ccb148b3a84e71b9438e94370d3a2a7c55042678f761f04035813d00161e5c0d68b8716f209cc0fc829d174200ac801848304ce2bf4b2085c30e3a0a3c14f8a9f171d0a7e3cb879910fe1fa48f8428f80162aa413b828f171d09de315927b150a40b2133c7bb0f8201ac0058b8717421f0c5ac87ad04ce1cac210899504ee170a14ec7bb00162de45c38577027a1e5c496859c84e71eec0058b79170e04f43cb827306c62e82139c00b0f762b3c3e0813d0f861eb4141806b16f22e1c2bb8b5904e60a1e4b38b5e84e72e1c0d695e51552543404e8b6b295a2e3a133cb5f06fa15dc9234259995a28f492440b7816e30020f2cbdf143e2aea09ec7bb03ca099c09e825904ea1f04035908503e608a4372800b00ae1f0c096837504e607240078c6327ca095412f8233002a1c7c13b835929a210cc811830484ef1e6c8ee42738f76079409e81f304521f04035908528ba1eec09e81f30452002c02b87c3025a0dd43e0806b0f5a165492342678f7604f412c940f04e909663dd81e5210a04f40f982290016015c3e0962900d507ce3cb896e827b1eec00580570f8604f41d18b9b08824aea0f2c7c303e604f41d181e5257507ce3dd800b00ae1f0c0f98b0506ea1eb412c822905060054b2792c70736165c12a825d18c62c742db8361156509663cb8c8883e71eec3cb81f3191233320f9c00f0f76326c2bb87c317de1f04035800b28b6015a0edc2d70e2106867ba8aa8833330a412e8b5e8197130c2684047808e382c05e80470e4e096406581330342538c0cc40cb84b2011c54981db0f4e032c20e87ef11ca07cc3f642599ea6011a129d3030901093606783f083b7011c0ed82498e361e5c91a41db827a471a0ebc1d725fe076a113c429044e403c04d92ff273108b695d87ce825f56543f74047817a032c1fa83f9008e178c1268799236e3f543f740478e9a011c097421b91ca299c8ad96e906ae1e6cb7794bd20cd073696087cc825f1d342c240cb82f2032c01192b7142e1f42065c21b025e032c099813d017a1d340e640cb87f2191432390fb08ba08b419480ca84371fbc470835c83b34b0415f416787f2059cb7796e8839b4f543e5416787f243ec533412f825e1e9c30c82070e4e127ca86947925ea01840e683e50f86205c8f3833b079e059c4f38ca108b9) (ReplayFast.packedGroup 6 0x373419b859b04a231ec64382bb0b66022a01cc0030566035429d87a70f221f6c3d58241067600e49ee82ff09fa1c5407a875e80730cec12080030fba1e9c3ef87a50f521f6c3d580ed02020a040a28945007236c467d8d1d1b460b54175817b034e04f60228a188203000c3ca87df0fb6245c18a93c106a2212477a40f58d76000c6d88cfb1b8e37240208e7681db120c3ee938e81ab000c3ee87a70fbe1f6c3d582b30daa090406a8d1d1b6233ec6e791ab1d2a201c26488131b9a166c16a894505ce461a06ac2410f4e1eac9ee8ea10f221f6c17f80d189fa1c52067d24f155102fe6e285091a390026020803f1afd000e00480030046373a004c003010a1f6c3c880870e2a1f7c3ca95c5004602043d282a7055236746848daf1a4e320c55c8839001102d695d822880b706a46b040038f1e000c05f87a9008a016a04fc7910fb6533202dc0030f1e016c2a0853f0fd5016e04f85cd00061e9c3d2805b147614e42a384d1160e120c03580b51d2a03442bb813c816b38046f486c702fa367202dc09f0b9a000c02d80cf0fba1e4c30580b509a2120c2a487db2bc61e9403587a92a52007406a810101a24b4a06acdff01a3167474a40b58f1e02d204fc003019e1e3c04f80d109aa02d605a87ea81a31e3c05fc4c1097a442204fc539235d016e06780bf01a215742f48e8f1f4e43ca001c0030bd241bc74581cd0fba016c1a985a880b71e3c7f6400596d600145e140038f5201140014005a9ca2c3a001c78f20a2000c8e590f9039a1f743d387950fbe1e943ed87ab0fda0cd400283e907a20f4ca7a846d1b9e03d40b1802b1d2a41746bd82d5216a09743aa4005800643e48e581cd0f1e1fb478380ed01aa1fbc32485ef016a0cd482887a70f4a1eac3ca87df000a0a9c02d816902c249545ce90b5082a5e140c48d111c861a3469686530705016e00191cb0f4a073487c87ab0f1e41443f680b50fde19242f78f0701aa001415380ed066a1ea419f805b023242d44be8139089a4ffc86288071026027c9bf8d3f26f2343a04fcd6526f2345a02dc0032396073487c878f20a21fb405a87ef0c9217bc78380d5000a0a9c02d8d2b1a5e33ac037d37f1a6d016e00191cb0f4a073487c87ab0f4e1e3c82887ed016a1fbc32485ef1e0e035400282a701da0cd439687a90fba1e543ef87db02de2e7426a9785097e146426c8e67082a06ec0d08383068249245099047013d00163d487a70f4a370c6b48dcf19f6372c02d8d4902e64dfc08c800514260a8c59c8d7b1b8e1a7c078806f0b820eda02dc7dd0fbe1f6c92a914b1aba3ad416a40038f2a000c1f4833c8007073400182a70552016a080c7a70f4a09ec65140738f52011202dc7a70f52016c3c787950fbe1e943d490510fde07f4bbc81fb0c8e54a4080807319e635046b18f431ae901ce0398ced19de23e467a4073807e01cc4029057038e355c6a1832b04724eec8bd828b02a2353c35d86a3226235320e3c03f00e6201482b8f311aca36746ad80df21b2054434f83b682a31e9c3d28c2908663142080c7a70f4a33f46ed8d6b1a96357c6c98d7d01be431c01f8239100e203486c880111660ee41e08a3f04c2314477486f280071e3c82881dd039a1e3c3ca87df0f4a1ea40e980450fde1fb40fe977903f633ec6b48dcb1b8635246ae80df218e4dfc0808805000620cc1518b3902a235ec6e3803f0a46071c21e84391809074e6e78cfb1ad2370c06f90c7100a20cc9f981fd03f63f540b98d491aba173426484cb02324dfc7358dc71b8a000c2e08463054635ec2cf848c839b0fe43c787df14d5072eb2f83a082fb0a9c6e740f5866605f41b880bf01ea2e720bec2a7260605f40e682a3039639e20e6c7a90f5612520e5c36103960ccc3ee87a70f1e1e543d287a9054e0a6c15183d31b9e08340b180971b9a01ac13290850dca08a20e5c78f0f2a0a9c6f54191846a4a8207ec46502bd03de971856f0f860cb2016c377073a422c08c82550059036e33e83248143036c177834c80e301c404fc04526463212038c00b0b860114991825919ad01161ae80451ea601c40e5808d001602f442d809f01162b8204fc7c7013e03f431e944b04a1027e0458cc716e101c6a3c835d2efa01c2022c1cb017a0e8c0e6809f008a43c204fc0bd0732072c0f28f53239d011e042808722cd011602280470846400405e809f0016189c44f9583050101c60e5805b87460732023c047008a02f40e584a1032a0e64038842300b604da038c0a10c4e1c740c68191032a020c211805910ae401428d95c1209e0ca4afe83890f3e43a2023c0450322020c05e83a303ca0e640058669008e095416d875314ee1e9c0ec4047808e072c05e83a303ca011404f839903a6020c0c88669031a108c3e382db0eb21d5c3a98329013629dc038867501ee3f3c15393991b9e04640f991e504a103de7cf80f680e3026c38e832f05424b6403882ae83a71e9c53b409f8732108c0f382d308461c7c04f831704e241e41af808303a5027e21180810132027c0f381d3832206340e94045839602f41d18045039b4f541164045808a02f43878398808b073494681cd03ca02f41d1823304221f3c3d992e5008a2f82119c1cb017a0e8c95d41f38f8e5cf412886e90baa332a0e6c7c70396079405e839907460734108909325821f3c0f9973d0dd2))) (q (ReplayFast.packedGroup 6 0x2fa029c013000e000c3d287a91a1236fc6c48ddb1bf6038401f84c521da202c406885110ea158452f92a5055e014c14c97171ae6381c03f40bf8a5e04aa050c6f5004d004e3c780130fdd01fe0018d091b7e36246ed8dff1c02038401f832103e214cc09540658b624dc202dc00301c2035c68d405580060aba009c7910f1e1f6c0098085010e030c38a91e6802718a40038003002600246f08d091b7e36246ed80e106420154703866521da20144038809112e204c42993711a4e13f46f884650912016c2648de9154e2b1475481e9204d016e00187dd0fbe1f6c6fd859b0e7e07147e8816b08ad01560018dbf1a12001c6c480e1002600246b990ed101a21d415780031b7e376c22583210f2a1f7c9e1910f014236bc1738d27066e3f14077807f0829014e07087a70f4a1ea43d581e30896443c8c782130392069c2ea8135007309745b5401b9b0e341c6eb8de71ae2038419081e321da04ac40685310a5221d46fe8def27864f046d64009801233fc0268cf28027001c0018d091b7e3624070803f21da14244038d2710264dc2008cd09007e000c6df83211ae6078c008852909ee37c2008cd09000636fc070812a800f000c3d387910f1e1e943ed87ab0072001c02c84c509ee0a9436f807300d60044009801b104a1c5417382cd00aa37a46f88d091b7e3674032852901c20c7c3f78ddb1c0e35cc0f1844b00a5015617f853b09063a543d587a70f4a00ac3ee87df298a4fec59082688027001c2628039054a1e943c787910dbe01cc03580110a761e543ef875f2b36004c02a86c30082375202ac00700720a943c78791098a1b7c3d2801300e601ac00887950fbe14ec3af959b1b2601061fc83e901bd004e01c8007054a1e3c3c884c50dbe1e94039806b002214ec3af87df0672120c00187a70fb636fc6d785091a4e0c5417589fc802323bc48c40078f52011401c83e900aa004c00380110f4e1e443c787a50f56016c264816902e21b7c0158e9500d60484055804127fd016e01c83e907f2004c003811900221f743d387950fbe1e943d487db00b609440a98bd30866304442480e701da105202dc01109a614dc01c83e900aa004c0038119004609543d387a50f56016c05f806b0156215401540ed8f1e1fb487e967881571e9c3d280aa81bf1e9c3d290cb0dca05445fb40bf8f221e3c36d80678fba1e3c3ef875d0fde16cc7cf80ef00fe075202dc05b07d209543d287a90f5604e442a8aa880b70fa41fc80230fba1e443c787df0f4a1ea43ed87ab034e04844be81390eaa267c21986db16be1cb4073913d0eba16a4b23807080ab0a9401c401380720a940038039002633f40b2816900060fa492a8db31ba6375c6b58d5f01c206a445540139b26352c0038011004600e400187a70f1e1e543d287ab07b236cc67e8dd31ede20144199057002600ac74a859b1bae13240b8805502861f3c035401382321e443c786bb0dbe1b6c83284c91b4a375c0ba8339277203cc0098dd880ab1b0c35e8d011bba35b42cc91151495010600180411a8e359c7a18d8e808303847b7880b10a2019c69f937f1ac9001e00880070f4a1e9c3d5942f0055001e01c8003054a001c0b0816b008233e46a38d671b1e037c9bf8db2808300e40b184c9054a001c0b581610d7601046838cf119ea33b4001878f0f2a1f7c3d287a907b233f422d8983077605540e485d11785010601c801102c6132425f82a5000e05ac0b080550f221e3c36d86bb00461e540708f6f100a202c406905710a221d4020805b017e090c19c8037020e0ef205fc0e11b1a35149bf8da480b70b9c18e906501da0d32020c0e102d6058402a87a70f4a1ea43d58ad107d20a040a68237034e19ec6cc8d431aca27643258057016a0e8c963812c800f1e443c786db0d76000c3ee87a70fb61eac6758d331a7234bc8d5831f100a415c832828b1a6208dc00393dd028a146a003c2e705fe23140034033882630a2008c0390fba1f7c3ed8d0900221cfc0018dbf02c2355c15280be802305ec68480031b7e03845158041099237ec01c82550f4e1eac2cd90ed100a201c82b904b00b600cc15291251b3a1aec18f80d50516004442a812880b705ec6848a2b0082000c6df80e1099237ec876880710a6166c01c805b224a1184244405b8fbe000c3ed8917099237ec10a8a2b0b3604646848dbf01c2010435d84bf01f220ac02d8d5702ea16ec0798dff03ee06d47ee405b800636fc080816524aa016c6b940f98fbe000c3ed891701f23d120bdc0390fba1f7c3ed8d0909a605bc39f817b02d2355a0bdc17b054a36720bdc0031b7e0384b508805106603ec8c58dda82c71e443c795f8820305943d483b307ca0f2c06a81c901db364c2258d64817f3674070937f1bb500e601c80030f4e1f7c3ed87ab19f6371402c80ed0482373cb9484c51b8e132c05f86bb0d7e374429d833b0ebe040427f93c1062904066e682e719f6000c6d880e10f221ea43ed87ab1b921c5417f8d1d007622742df8d49216207d40d38252817f371426280bf1b8d03d64078f6e817f000c6d880e11b8a13dc05f92991b9103b600182b281ab0c7c72791a881171e3c25740398072000c3ee87a70fbe1e943d487db0f5636c467d8dd1064601041598dcf04821d948d59337100a0b9c44593dd128a24d468e82d51b8e0bac29b84c91b46) (q (ReplayFast.packedGroup 6 0x2400380030f4e1e943d580131b7637d4015807300360044013825d05d233846d583471f560f8c62840278006001c00480131bea006c15287df0fb600fc02083108037001c6e580138006001c00997630012006c01c803300821e9c3d287ab00fe014c015807300d6009c1f488550155009e03987ab0f4e1e94015805f000638c412e880919c21da46d083e9000601cc3d287a70f5600ac12e8ce10ed21d8c6e0833b00d602043ee878f01560fe476e8027199a3ba42a6843b1ca1014e0018dbf1b120ba46d7403380720024019804187d23eaa019c00300121f7c3ed801b062200fc0098d89000e5d8c861880510ca00ca01fc7a70f4a01cc82e403380061e3c6df8d891b5e0b1c01986f51c020cec8f340398036000c15a40278f4e1e943d5803918a1006e0098009000e000c152801b1b620a946e782410ed200fc173802705fe370c68e8321118500fe3d387dd0fb61eacb9493dd0a39009e1528dcf0ed21e9403987ab0f4e00ac12a87a50fbe49448458c3080370904004808a8027004c1528cfa8027002468480730f4a1e9c0018cf9000e34143b48ce1151a1eac01580e90fbe1f6c15a8cf30186597c12e8319062213fc7d58d030796148467e8ced064207b40524009801234240018007004e004c00486bb0fbe1f6c6fa803f1c021b546f484d11b9e0a9400d4027802600240038041004e1b546fa8e01007f00cc6c482a51b9d00ce01f87a50f561d9c0fc83230f4e1ea499b825d008a3382013c003000e0104bb182950026002435d87a70f5637d46f48b0709a2148c3969729233e362401f91a9100a201c44588012e8a37c427f80331b5e02b4013904704c101060048d0880370c646c484ff007e46a46f890ef21ad004e00480031b7d0026009800300120a946d840138026000c0048cf9000e36ec35d8d791c62203414d88b30035004e001800919f2001c6dd80e30d761f7c3ed87631b821b546db84d100260a946bc8e31007e201c8d688131b7213fc68d8319006601fc04940338e16402a009c0031b62002635d80070012004c3b287691bee1b540038de509a2000cbb18011007e430c8d688071bda204c27f93711a49004e35d80090536004c00dc6f107461bb2009c8b901e900466c282a51b9500260038d050ed21aec3d48009008a341c0038d050ed2000c3d387df0f4a1f6c3d586f119c222dc4458cfb054a33cc061965f098e0c6468084ff2e8a340a004c023000e1f743d287a90b9a1354260908521763a2c14c80d2800f000c3d387a50f52001c00880530036002467c8d0701860abc00997171a161d945f48ce08027001c001801100a6006c269800919f2030c15785370f4e1e940398ce10eca0104685400980a6004400d8007000600246de8db5000635e435187a70f4a1ea40324009800e000c1578013000e006c00480e1002243b440688b300a61e9c3d287a900665c5c02d87651b16378c35180658ac202d202dc6bb0de21bb414d83a28067004c003801b001200443d387a50f5600ac74a807300661d941918ce1266e097402d403380e6014c00d84d3000e000c019806d0f4a1e9c67080030f221f7c3ed87ab06222d1cb2f807f1b16034475040338022001c3d287a71d2a1eac0158013003600ec019805baad635fa01dc6e5049d00ce00880070f4a1e9c74a87ab0056004c029801b09a600cc01d805b1bc6369c0508ea080b7166c84f403b800601b2019c007000601b43d387950fbe1e943d480450065004e003801b0012038400890ed101a22cc43a805309a6361c6ef86a3007637bc009805b00ca1d946fe8ea127821bd40138dac80cb1e9c3d28ce10626025c7d58dac80b71aecb8b86ed0eca37f201dc00700a6361c008801b1bbe1a8c00480e121da201c42984650915006e02980110046001c00184c50026019c01d8d871a0e36f46f3803f09ee37bc73b93f30d76381c00d403b80ca035c0038011098a004c03380530046000c3d387a50f5215842ab8509074e016c0ee803b1b6e35e401f91ad210a1b9405a403b80b6037c6c08d150a5200ec09583211af9037e01f91a9100a201c44b881326e2348473b852908d21aec35f84e11e0634a2032c0d7000e000c27b85091b0636e40328d2281af035c27b8d0280cf1e443c7833b0db2019a06bc4c51a0211a42948557000e33cc0018cf9002600442848ce926e22054408907b112e495cba284e11a161aec37a833b0ebd030e67986a319fd014e02993f2817f1ee4594407f80060bb468d8d1505d23462036d6cf1f55019e14882970115014e029878f0fd9014e29c84c9002601040088e5f00061f7c01180130676381c22d86610a7218a42e680070a961e543ed82b502de019c02983190622395c07788491d05014e3d587a50f521e9c3ca87df008a397c80584130312195466b819b03722cec28f8ccc80830cec008800700061e9c3c887950fbe1e943d487db0ebe0ad4b6780451f5601ac18884130e2a417402084fd05da347a009c00700a9004668480130022001c00182b502e2000c6df8ddb007e17343ee87df0f4a1ea43ed87ab08b635cc0f1844b02de01b439f81a70fa225f2009c0071b1100460038d891a12014c6f4803f0026014c35d80030f221e3c05f8dbf1bb61b7c58380e10642004419d90ed00fe03cc4028dff11161b5cba28df0817f014c269407f83e2) (ReplayFast.packedGroup 6 0x252c0788b4506ea2cfa023ccdf17422bbc61488e3167901060d68aa916be5af45c34003aa7a586424e8f83027e000c46b84d90c46178c2d58575003a17d424e86230bc616ac3cc91de80070004311849d2dca1a647c181190282586401e953d007e09ac7fa800300822aa45b58b5f16b20d2479c4041807a3e0c0a081190c461274b72869904d600fc0018f911ed5000e1d18003176e427c5a8403dac3200a6005953d093a188c2f18f830b5600a43cc879d0f4230ec02380a300aa010401e956129561f8cacd841323a20dc480582ae80ab54f4311849d0bc616ac3d0879900523e0c61d8575027e007438e88d709b2477c2fa404784da011c003403f8c46127401f96e507d2178c87385ab05265a22020c16d221500fe7c181190e3a002c06280bd0e4e00fc5d08cdf073a427c3c4908d185100fe05e871d018a3e0c08c800b0e561c8c01f804100aa0e7484f825d0f122d148468b0c80ab002c57e85c30cf21f0c846819f16bd01063f1800b07422bf42e1895d0cf2272c8468b6b2d363e9201fc1cb03f100f624e856509ad00e630c801c8033006484f40339c1e01aa013c3e90f8615bc2ef822f21ce1fbc1c6864108aa034a004c0012ab2217c4f0920707b6002200dc4211312105c1b9817f02ae0e6a009c00102b90046046915a801b1f0c460823e80131a5c018801f21060b6c21840078bbe439c34b8031003e187c38e88d5045e0fc419481db01a5000e96683b30732000c0119785052a1a640224003808a12742f18029224900060018563000100160228c628007000400197b68003000c0038009001a000402f97630072006c8628805106622bc00281ff02d605c40b280110686009c01980131aa201046aa401380065d8c00993b9007a34ea009c0131b3500f60f785bb0c7100ce6f98d531bf214940f780fe804f001c0048001003600140b88165001a00e40088347004e0fa4001976300e607dc019809f0c9200f46cc8d5326fe375a01ec7a903fe1e9413a812d25420ed41ac4033800e0024000803900360fa4002816b02ca00f40068171004e01cc3d487a70f4a1eac01987671b2e37cc6a88215016a005402b812d0b6e0f04b274033800e0024000801b000a05ac0b2800d007200441a38027000601cc01e84dd03ee1ea43c8878f0fbe1e943ed87ab007e208c3368f9f1c3600cc50c80712c8e0c5201fc007003600140b88fa6804f006c002816502d6000400480070f5200f40228026807b000cbb18d2f00de34aa013c00d0072001c0048001003600140ff817102ca004432580270ed2000cbb190c5101622146fd85db000e220400d8033001a00e40048001000a07fc0b28011004e1da42cd800900063e3c355402780065d8c6cb8d5100274dfc2274011803600140b8816b07f2001c3d287a90f5607240098d3b1be6009c008897d11023132009c01b07f2000c01c800d00121da47c787a70f4a1eac0398c5114ae2daa002c00300120abc0398007001a00e400d805507d20fe401f87a5000a095400987a70f5200f45094053aa0631f201ec3470f521e943d583a115fa2de40d693f904121e1ca3f8aa880271e943d5807316d6526c5e1400580360fe4003803f07d200e4000800d00121ea4009804500aa095401e87a500065d8c3d3800505ce014c02d805910aa2fda02dc1190f4a1eac0d68209019d01669f28a570ed2365c42a80d480ab5eec6b74053a18a203443a87a50f521eac0e48b6b069a0484057831f13f23592002c7a50f56014c00282550f4a1eac1a395e715f9014e3d387a5207900fe3ee91028073000c00482b307d200e401f40418166113a01fc7a50f4e300c1d18bf48073000c0048f8f0f4a1eac42a81f88037000c00482b28003000401c801a8003000400384d6807305c467d401b8036001c0048cf519e2000400182b309ae0fa41fc816919da33f44c183bb1781006e006800700363412000c0071a0a0034000801b8ed23422000c7df00061f6c00d80071a0a0034074801319d2016401c800919ea0c7c1a78871102621dc453803f062a4f3c0498ead0a4200046858d030d764f0201fc7a50f5607e43d48b1b168e0254a25855480731e9c17382eb0e2633da00dcd090036001c68284ff1a061484006800919ea0c7c3b493ce803713fc00980590f4e1f6c3d582e7104a004c12a8483000e341400687a70f4a34243b4813319ce3bac670401380120152006c00d000e000c67c80091b1e000c6dd97631b6205bc0b0816b1b7a351c6b3937f03c2113403a400d800634cc0038dbb19f200246c79763218a202c44288050f4a1ea43d5801300e6006c171813900722b346d883f912fa00fc2a690230876003201fc0030f52003c2ed803e8073001c0018cf90012363c01c87a900261eac3d2813900065d8c862880b10a21f746d883f912fa11349bf843b1a8e114c0b48165041e19cc09081ac807f17a46de40398f4a1eac3d48007000633e40048d8f2ec6009c6de8db102d20fe46a3897d26fe1132019c7a70f4a1ea43aa8c7c803701cc0098007000636ec67c80091b1e5d8c440845f0f4a069c862880b10a2006c6268bef089a10ec10784528037000c6d881a7007a4314403904b0036351c9bf80fb024e009c6de81711ace1134ba540278b9e085200dc00302d205946de86531acd004e00183e91b6100462e882148013)))) (q (q (ReplayFast.packedGroup 6 0xe2c3e19313018a05247dc806523cd00a601f800b0b86005457b8c01005250e4642405184b23212014c033002a00a2025c03f06ea53c40044033807e00cc66b803f02f20074656857d007e005457b8179003a30bc0c192f90c523ce49718c00806700cc01f801515ee082461792a1180100ce01f801515ee192c0388209007e32b4617801515ee4b8c31486570b9a48b4b73801c802b00fc00585c3012a30bc1bb805318aa012c00a8051001253c45008b44802b012c0198053012a061402d830f043a233c00a811480b700fc025805318aa002c2e18095185e0ddc00494f101722d12025c03f00b62d140298c550016170c04a8c2f06ee012c1cd818504ba0144004405b807e002c2e18095005a30ba029c03f012a30bc00585c31526016c0294033807e019c0198a9318a900ce01f8067020a339c0198b45012a30bc1a380512dbe3002033c03f012a30bc00585c30066014e5a292c3001100ce01f8179003a188400585c3012a30bc1bb8a8b0d6a10bc0198aaf18aa002425681850bc232b48f9806a80a3019c00e805300a1019e01f800b0b861f0c1238c2f06ee4a345a2802f073609543f78645102e00fc1f48ce70f861cb44a795f52d0a26e2028c5ef251a00fc61787c300a200bc1f487c3102e1fbc097894f02b61922028c03f0016170c0bc8aaf020a00745a28ce7068e3ba484f8119270601440ff817f080655fc0e84053848e0074211935b02fe1f0c028c03f0fde22c4656404b807e30bc6738ee9089e2d140ff842f043e1f8434140478e4e126408440458b0e007201fc003008900ce05d8110804f0d0c52d401392125bfc2b781790c42178410c8b75013611c40eb400980665934019861f14e6002c5d08aef001231f4046812128564b1c1b991e317ed00260198179003a328c2be800918522bbc0bc801d030600fc6288f39141e2fda004c03302f2187c2ef88d5156a29cc8738aef00162e8401f8c5100260e440048b3d19c20d1c0138bf708364b1c22982b7035e0bca019c047000602d40198aef00162e840288c7c808f00fc0058ba118a229cc023804b00e601f42118a8f17ee0c2c266935b2bfa063406e404b80162e8457780990052011e00e8ccd185202b4614800b174200b466680bd050630a4666800b1742337c001808d005a2cf40298325119e0a74035403f80162e84539804b00ce01bc614804715de027c2148627014a3c9c111803f199a014c8e9813b2c4d00fe3138429014a00fc2b686cf011a1904321909b044e034a023c06f1852025c068807b003a01bc66681a700ce002c5398007008d0346033804b017b000c029406f80de019e05e8a73084e002c5d0925d18fa272c033943a817b02f47158ccc817b02f4614801d00b602b657796bd1945025e0058ba1290a31f2025c1311d8e0dac04b80ad1e4e30a459e800b174229cc0358bd517ee328c3da8cdf0cfa07ac622910725361c0463e801d0aea05fc26c804b0c2102b60378097812e0d94056801326561864a9f808d236d02b61b2819d00162e84614809719be328c467806b0cfa012c0f58c7c8097328c30b861d003a333431580ad1946012c2589351000602d2025cca30f6a29b40018c7d016a284c80185810096073c1bc80d0815b328c3da857d0491026663e8121142500ce01980991852027c62880ad08664b8c5fb403380660264614800b005a2e82019c03300f629cc51387c900a500ce03d809918522cf404f8c5114e6337c79380d519c2014c2c3894323c23eb424b8bf700663cf4a7a40d58c8e1914539823a815b002c5d080991852027c628861b06ee1134845844f03fe101c34182e9085e2cf204cca73084605e403e824717ee06540058ba12c2e105c3d095fd23da063c32280d301325504430409f8c3610a404f80ad199a1a4c0298a510b0e11642888942813f192c03d405d80ba422a029cb3d00162e840468ce118fa192c5398a6d00a62bbc313807d18520ddc84f839b04b6046408e8257013e314477493830416080c21a81ff01aa1f8c46386510a9a194c501815f003a15ec06b40d5967a192c03e8c2901aa0754ae9801c813f10a4992405398fa002c5d0812100a501f603995e480df002c5d08a7300fa2fdc20e809f00de2bbc06f85f9287231f206fc00b1742027c0378a7307f2059c00880ab842e086a04fca7300fa2fdc20e80ab02f20074651857d013e01ac14e962a813f1074055809f01ca1c3206bc76118a2002c5d0837705ce0d1c774839b0b3a5b7c12a848317ee03543f18817118e152c81a8f072d9d035630d800b17422d2c173800b08022e84539817f03265ab48e98cdf056e04dc43687c481a3002c5d040cf8c8638ca062c4211595030e9918003008a311a05fc1790039000600080f6817b000411540b3800206aa057c00109f102b60009152815700048aa40a580024462051c0012d2102860008330813f00040a7409780023b0a04ac0011459022e0008fc080ff0004103407580024512039c00114ed01be0008e4480db0004711406780022e52032c0010d99017e00085c880b7000438b40598002556202ac001049500fe00087e6807b00043d14003ab7a0eb4b0c803d2a7a007401f849d0c46178c7c181410b5604642ba80030e4e1cac38e835d008e010402a83a101e2097434f962b16510156353894b00aa02fc07840558d4e) (q (ReplayFast.packedGroup 6 0x216279801c8107191c00e40818c8a0072036c58d003901862c7801c80bf007c8f34055803e3432027d17f095500d601a861900d900d600e800301a2108404581ad01ce015c315827700a619542a59137030d00ae02a803503f206b402f801d009e039c02b80d12006120c030900720d600ac2a5879d1efe1daa02fc06b006a017c7a9802a80bf00d402f8f530011017e00180350e3a4b4c24180d10af206b407380571872010202ac03505ce424a027d19d037a01ac24184a928ba002201ac1f9000200d4396872f244e01aa01ac2e702620004b0e80092c7a51e40354033a1e201aa017c13f007e06fa00dc39702120824229833f00360adc16980012b7201acb5880092c3a02345314025847a506a011c00b00a50086393849f28f211ea00fd11f003e00cc011801f00664d141b080250042002414180010016007c09884de8043007c00480210012002c017809b00fa01940a29426805f4b0c05d948501b90086010801f00660a0c000917f003a1f0c39187ed0e5a4b8c314802f12fe02ec0a18a03016900be0cd811d140601f2012c01f00661f0c112801f00661f0c46785e3173a3e9c8b940218e46007c019802100470c3c0174021806a00841b0801f006600948bf800b057210bc06080230102021404183e9011d00d600f80330f86216c4678021268a01ac03d800102920c9405540218042007c0198ccf25c6191c2af4021803e00cc3e18e090efe008401a864721f100d600f92e300650086040808726f9007e5678021003e45fc2f1804e8043158c9a588cf0e9e2e7200fd17f0ac6219caf2872303821dfc01a805506da233c00f93a3014e008406540558182414200fc5630e461dfc1b688cf0166007c3d0805507260e448bf88672bca002c02f87d9056202740b992c9048a02bc063409d8016251410e8f0e80bf158c433800b0e461dfc1b681c10eee007c1c8877d0f3e02cc9c09323018e29d43f780cd0c8e11c201ac5630efe595443388e50fde0dbc73181de803f158c433801f0efa036c2b18867003e1df40e0877f006a020404395c50fca146201ad0f901621fba00fc563003e1c8c3bf401f86da1fbc00f917f0ac6219caf280a70e4602743bb81c108e200d400f841300be396a059d17f0ac6219caf287c3080a4b8c40b812f204a02cc87c857081b71f8c20940cd819a3adc0fd92e6818f0024055810129ca03ea057c00b2646087408080fb01ea50e407c405580aa12ba019d32300660004513803300021d0c38c917f015e0dac3bb81250ab6141406340af8066000443380db0066000408b800b09ee02bc21880db0066000421689430385036e0198941000100ce0198acf02ba036c004811506ee040ca7880708207057408a800b01b6002456788cf00d619f48bf8761009604ec05680b50f6e0ddc0ad81532736422cb6f92a1050a097c1058203078a3eb4189810310e504560058acf02a9036e0ae8acf119e01ac33e86f50016087404680db02620a3206dc21d119e01ac33e800b06ee058c3db80db02c2045206dc8cf00d6023406d4163811a0c9403841618176054c2cb878c82bb2b3c00588cf00d6035404b809b06ea0574004821d022a53b403e415f86ee0dd404b415da9ca025a0adc09b06ee01c409d83c282ab034c06a805926da035a0a9c059258e01c20a8d45b00d5022e395808a829f003c0e490230051053622780d6807f00fc4f54009807e0022020c03f0081052601f829c816f00fc05b4145807e06620a1c03f04e904b601f812c828300fc0d04139807e04e209fc03f070503c601f80f0827700fc0c04137807e2d2209ac03f05c501ae01f806a826700fc1a04131807e5a6a095c03f133d04a601f965e824f00fca19411d807e0d62088c03f1949043e01f8304821300fc4be4107807e180a082c03f1fc9040601f895c81ff00fc4ab40fb807e263a07cc03f11ed03de01f8a5881eb00fc50640f3807e277a077c03f195d03b601f8bde81d700fc60d40e9807e326a073c03f170d039601f8c0481c700fc62640e1807e315a06fc03f15f1037601f8aa081af00fc5b540d5807e2d7a069c03f16b1034601f8b78818b00fc5e140bd807e2f4a05dc03f163902e601f8b46816b00fc59d40ad807e2c3a055c03f1245029601f8cd8813f00fc5f7409b807e2c3204cc03f1861025e01f8bba80fb00fc608407b807e26ca039c03f135901c601f8b0a80df00fc6014067807e2b02032c03f157d016e01f8b2880b300fc57e4053807e2aa2028c03f15b100a601f8acc802b00fc643400d807e281a000c00d007e002c2e180150002014466b400d843a0032000c03f000231545458052801b00fc00585c3001200a412e800d168900a601f800118aa2a2c014805392c20fd2014c03f0002315400a8a8b00e200340148c2f07f202ac0b340339d8e1b4a014c00b2116170a006c03f0002503c62a4001806600a41c594f5000200a40068033071642244c44001807e0034673801515ee000466b957516890036019800d0051000601f803300521f0c545856f25c604bc029810f000201641aa80eb0cba3bb2000c03f006600a402987c32caa04bc00a856f15160d6c0004053807e05e400e80290016170c0198cad0afa005457b881725c618a41c58ce700a62d140008347034a1f8c2fb800902fe106c9e882b715fd014e40b856f02f2) (ReplayFast.packedGroup 6 0x3a4aba8025028500be24185cd1c49006600580130b42120c2cf85cd258e492401780c7017e187c2b08e730cd607fc3149033036e17d404b808909b2006428d402f8026000401d800b2492120c712802f01ee0e2ca1397bd16b6009c12a804d007a02d498a898902fe0adc0d886fd0e020804398873301f900f60d2803c8077002c00980d700ce0724a16803b0016004c08481c9011a030c00580d701e615dc924962b01c6031430f804f2dfe3b7201dc00b0026035c084909f01c9009e1a5820508a5004e04a8049004e0ecc0d3800b011a004c06a80e500ba00eca7a87a106e60e6cbbe8255014100ee946800900d600ec9f28255032d0176005807d01360d1c06a8ee9270601b402ac1e307420bc417b8123064e0364048844710f2204200cc0d50e3a1cac3938001013600240a2964100d6029c1cd4013804e007c00c872b0e4e004c0048377258602ec845825500b90066005808d0092009c00f801901ae004c21780a3035a034402a825514fe046492480e680ab4a34004810127ca01ac1f489008027002c003c0070026002200cd08b04aa015400c806101750156016825500aa02b4030c25d0079015612a8049004e018412e8009102e1cb4afa89b927964d5c0ac838f00a90186013802d04aa0182038c1eb00b501861bb893d00bb00244ce805b009724dc0354049803e002c0fc8095013200b400f800b03f2422c00f800b04aa04a401ec93d0011009e04a808700c2007c01380e100de00f400483e7072e027201ec06f01c24a3402e80b8804f021c0308027039202f41f380bb1f5a539408884410011009e0308087004e00f401680ac807b018401380c50096009c0438061011a00f47a98000807b03cc01680ad2d5a383c15e817f00d600cc004872726ae0e7c12a82f50112417c0c582211c9900ce12e814712fd009e030808702be189c04f8579004e00f4019843326da24a4227806b03fe1a0c3f19517001219e4b15805a806701c415e80331f4900f6217808b007900ce12a82e71c1e00cc07840278af2018431380010e3a009c02482b723a605fc05b802d00e203c434495f2816f2fcc7d281191df601c2024d08b04aa26bc9e580f0804f000438e843310aa3eb496380271dd2012415b83d72f1e054204fc061010e027c05b8433227221547d692c7089a113c7438845058d027e0438061018201ac04f8009251a1c9c343951700e20af4af9409f80c2021c05f8679007a269c038933100b500f603081a707ce027c01e812d0aee49242ce811914890306707867d03d6016c217872b251a2654004408780c2039404b8397151e026c42a806d84aa24f40a2406180c2025400580d480c3002c06b80d3086644e40bf8fad056e01848ff92b903fe530a030c0d701a6007c0fc84331dd20162023c0c1249203aa01ec0c301da0f9c02840378d1209f401c808700da1c54023803700c2044c046803c811f422c06083a0808f1264540804680db01b40478061006d031e01f82c88163521406f40ab83fe2c62003c01f0016001a02fc7c30716535c22a805e814f0dcca7a4043803e010a03ad2c7018901a696380bc80c700e403f40318072021c289402b8ea601aa003c059080200ac66880d70802018c003800100b200ac05f80e70afa07e470780310f8201aa003c05900560404003406380b21004015808d017e041c0188cd101ad00c602c8401005602fc01886290bee17d40bf84d900c61cb403492f9249a014a034c6430202033c40b80d326da000438e838680c707e44bf95f500022744095403183f228844bf95f5000201a40954013802618a406380ae802700c4035957d00b21004015803100d61f04393920d017e040408380cb09b23d34000813113ee018c06b843100264db406940638d0e1f0439380bf08022a4c05889b500a6018c05381831d8900c602c8401005607e40638031000204c4adc4031817e041c046872708023ddc34480cb09b23ae403a80310155032e2fa80be818f01642008ac900550306032812100f902ce0838984810b002c06b406d80da0214047409d80de07e40948854808b002401d89d480874b1c0374041846225dc3ff809d0086048407c8041016601140574043801604040218041016719044ac40b18ffe0114005810112c204e405f8053030638ac94d813c813b0d9c02280f5008243ec32080ae8083190c0204045803e2994320864307f20464022861d0bbe2d5452a404587f2046440b86ef129e5a24b7a40418462010a01ac035008207fc021c7ef02960232020c01f03f200749c18058806b007402c8053035a082400f938303f1007601a80d500a61cac00e842700fe41a401c80d1011a060c4e2401d8162014c0d680d7003a18a4a2b800300ad007602180b1006a035400f81f9008200e4073872b0202007404e85750f3a11f4022806109b2021c7a280d100ae170c80192d1090601ac35b899d00120ab40694041806a0102058c03501aa014c05f8e2b0306035c073857d25f218a479c92e301a5010e01a80d502fe02c406b8043035a02fc0538f390ade034a058c72b084e01fc83485e7015f02343f74043806a035400f81f900a605fc17380ff01ae506c10481b300860534a8c8027086e0d2c401854d0cb218bc07340ab8bde1642053c5ef03450076306801c813b183c00e408f8c220072043c4ef0039))) (q (ReplayFast.packedGroup 5 0x1c405d4015802a00e416180af01020014041862907f243ec22e81ff0cae19642e6854b004100560578629011a004c00781070bee17d497c84d901ba005420187ed0e5a005c0048f5311da000200bc72d2c3a58a40158000802b0ddc1869293056e000496b91470089004e3ff8004801f007c0078095001a029400a800501de492408c88bf0269003e16c8099002a02c404c800f005a0b62007c00f0012026400581f90252422a007ca93000900366688005803e001416c800d05ce004c00f800501be0384093909f0132041404580a5283605fc98a8042801b007c009800505b20034093909f258e0264012806e801b0034004801f000a004c05c80df2a120052006c013000a007c06f8015284e004c002801f024e01dc00a4005800a0034056801b0026019c0e48019298a5424a13848315560022006c01b072e004c00281090032427c072896300e90016009800f0036006438e8005001a03741a38ee92706008c12a80168047422c42a8054801b0064011800d0e89008e0078013021e006c00c871d000a0e5c0328141011e0ddc10f8433026e09549e58009133a012c028400f80321c7400d800500260e5c09094c5213e120c1d0942b27fa0954026878b06e60dec1bc85cd004e0a2400481a5090a003c03c807300f6057c06483e9102a0cf422a80931dea517c0188671018d003e2e68e250285001600d8019000a003c12a871d0e8a02ec00bc25d14c20022007c00f000a006c00980290032215405e89632a3e02ea007c00500320cfc1a380bb274e00362e580a904aa01ac9f28008800b006c1cb8013005201f484f8005027210cc0c840058026006c014807d00460d1c05d801904c60ecc38e808d213e047c08d908b06ee03d4006801f2efa001403587b5002e041c2bf80bf006e003c0048251029e112c0bb8a631669005e3c69247002d008eb6f9519017a003c97180b3017d006e0098023010a002c00c8013006a18a4046801b035a015ca2b401b8202042a00cc00b0032034407385770036167c2d085cd1dc2015a00dc03b0026002c00c805301a20074073857700b200d4314800b2aea4e0c0d681a90bee02fa00cc001003219e400487270cfa01ac3c4881e8033004c000803b011a0064014802f007a003c0a782092aea114c05d833f14c6006c37e807d011e0adc2018156807b004c00c8029017e041c002962b017a0094507807c805f01a484f802500f9006600c878b0aee0e74009812100a10066009801902420144b158137004a023c032825503d62674035402587d2017a00cc0130b3e16842e68483003238940864019801600ec2d0859f258e006409980ed005e) (q (ReplayFast.packedGroup 2 0x14005807f0c4e0072000c001001300141fc801080030004006819b00fa004c023400186ee00041ce8013000a010401f4001802602bc31480050002018c325810725f20434055865680030234007801b002a1fb40048017003200cc15b806b0c4a000200dc013072e02ec09e924900b5006600796290cee) (ReplayFast.packedGroup 1 0x60ffc000400386fe000600180050002003c3b0800b000e002406a40058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39318 : (runProg 6 (evenMask 217) (s39318,get4 s39318 0) p39318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h95 h100 h102 h107 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z761,Z4576,Z761,Z761⟩,⟨Z1447,Z5504,Z1447,Z1447⟩,⟨Z2325,(R Z6710 u116 116),Z2325,Z2325⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3613,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z915,Z4703,Z915,Z915⟩,⟨Z1706,Z5781,Z1706,Z1706⟩,⟨(R u57 Z2522 57),Z6897,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4202,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1109,(R Z5213 u107 107),Z1109,Z1109⟩,⟨(R u102 Z1959 102),(R Z6002 u68 68),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7253 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z603,Z4354,Z603,Z603⟩,⟨(R u57 Z1254 57),(R Z5385 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2099 57),Z6374,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2939 57),(R Z7676 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3385,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z795 76),(R Z4603 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u126 Z1535 126),Z5564,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2390 126),(R Z6766 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u102 Z291 102),Z3689,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z969,Z4935,Z969,Z969⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5804 u107 107),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2570,Z6956,Z2570,Z2570⟩⟩,⟨⟨Z459,Z4247,Z459,Z459⟩,⟨(R u7 Z1137 7),(R Z5278 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),Z6074,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2809 126),(R Z7334 u95 95),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z647,Z4399,Z647,Z647⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5406,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6450,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u121 Z2963 121),(R Z7778 u95 95),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3443,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),Z4640,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1574,(R Z5619 u107 107),Z1574,Z1574⟩,⟨(R u127 Z2435 127),(R Z6813 u68 68),(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 Z324 71),Z3822,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1038,Z4989,Z1038,Z1038⟩,⟨(R u100 Z1797 100),Z5830,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2620,(R Z7025 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u76 Z482 76),Z4290,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1184,Z5304,Z1184,Z1184⟩,⟨(R u71 Z2019 71),Z6178,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2852,(R Z7491 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z686,Z4439,Z686,Z686⟩,⟨Z1361,Z5440,Z1361,Z1361⟩,⟨Z2204,Z6530,Z2204,Z2204⟩,(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3505,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z887 u20 20),Z4675,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1659,(R Z5758 u107 107),Z1659,Z1659⟩,⟨Z2485,(R (R Z6850 u68 68) u95 95),Z2485,Z2485⟩⟩,⟨⟨(R u7 Z340 7),(R Z4086 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1073,Z5036,Z1073,Z1073⟩,⟨(R Z1894 u38 38),Z5860,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2664 u116 116),Z7081,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u76 Z575 76),Z4316,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u84 Z1221 84),Z5342,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u102 (R u100 Z2067 100) 102),(R Z6286 u116 116),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨Z2878,(R Z7594 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z710 7),(R Z4554 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1424,Z5482,Z1424,Z1424⟩,⟨(R u100 Z2282 100),(R Z6622 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3353,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z774,Z4582,Z774,Z774⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5543,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2336,(R Z6717 u68 68),Z2336,Z2336⟩⟩,⟨⟨Z247,Z3641,Z247,Z247⟩,⟨(R Z938 u20 20),Z4715,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5789 u107 107),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u121 Z2538 121),Z6920,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4216,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1116,Z5219,Z1116,Z1116⟩,⟨(R u102 Z1963 102),(R (R Z6022 u68 68) u116 116),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2758,(R Z7298 u95 95),Z2758,Z2758⟩⟩,⟨⟨Z625,Z4360,Z625,Z625⟩,⟨(R u121 Z1271 121),Z5391,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),(R Z6394 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2946 57),(R Z7699 u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3412,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z799,(R Z4612 u107 107),Z799,Z799⟩,⟨(R u126 Z1542 126),Z5575,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2401,(R Z6772 u68 68),Z2401,Z2401⟩⟩,⟨⟨(R u7 Z304 7),Z3725,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1007 84),Z4950,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1755 102),(R Z5809 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6971,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z464 u12 12),Z4256,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u7 Z1145 7),(R Z5283 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),Z6098,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2816 126),(R Z7344 u95 95),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z653,Z4411,Z653,Z653⟩,⟨Z1336,Z5412,Z1336,Z1336⟩,⟨Z2180,Z6470,Z2180,Z2180⟩,(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3449,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),Z4644,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1606,Z5626,Z1606,Z1606⟩,⟨(R Z2449 u107 107),(R Z6818 u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u71 Z328 71),Z3854,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1049,Z5016,Z1049,Z1049⟩,⟨(R u100 Z1849 100),Z5839,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2635 u179 179),(R Z7059 u95 95),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨Z486,Z4296,Z486,Z486⟩,⟨Z1198,Z5313,Z1198,Z1198⟩,⟨Z2024,(R Z6194 u28 28),Z2024,Z2024⟩,⟨(R u127 Z2856 127),(R Z7527 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z691,Z4448,Z691,Z691⟩,⟨Z1369,Z5466,Z1369,Z1369⟩,⟨(R Z2212 u171 171),(R Z6546 u28 28),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3079⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3521,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z895,Z4683,Z895,Z895⟩,⟨(R u1 Z1672 1),Z5765,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2495,Z6885,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z344 7),Z4100,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1077,Z5042,Z1077,Z1077⟩,⟨(R u102 Z1900 102),(R Z5954 u68 68),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2671,Z7122,Z2671,Z2671⟩⟩,⟨⟨(R u76 Z582 76),Z4332,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u84 Z1225 84),Z5349,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u102 Z2071 102),(R Z6310 u28 28),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2897,Z7614,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z719 7),Z4561,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5488,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6646 u116 116),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z782,(R Z4592 u107 107),Z782,Z782⟩,⟨Z1490,Z5549,Z1490,Z1490⟩,⟨(R Z2346 u125 125),(R (R Z6721 u28 28) u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R Z269 u38 38),Z3647,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z944 84),Z4723,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u102 (R u100 Z1739 100) 102),(R Z5794 u107 107),(R u102 (R u100 Z1739 100) 102),(R u102 (R u100 Z1739 100) 102)⟩,⟨(R u121 Z2547 121),Z6927,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4231,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1124,(R Z5268 u107 107),Z1124,Z1124⟩,⟨(R u102 Z1969 102),Z6038,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2767 u125 125),(R Z7310 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z631,Z4370,Z631,Z631⟩,⟨(R u121 Z1279 121),Z5397,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u107 107),(R Z6410 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2951 121),(R (R Z7735 u28 28) u95 95),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3420,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z803 76),(R Z4616 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1547,Z5584,Z1547,Z1547⟩,⟨Z2408,(R Z6795 u68 68),Z2408,Z2408⟩⟩,⟨⟨(R u7 Z315 7),Z3752,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z4959,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1779,Z5817,Z1779,Z1779⟩,⟨(R Z2607 u116 116),(R Z6980 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z472,Z4264,Z472,Z472⟩,⟨(R u71 Z1158 71),Z5289,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),Z6122,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2828,(R Z7363 u95 95),Z2828,Z2828⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4415,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1340,(R Z5422 u107 107),Z1340,Z1340⟩,⟨Z2187,(R Z6494 u28 28),Z2187,Z2187⟩,(R u57 Z3021 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3472,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z856 65),Z4654,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5641,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2463,(R Z6828 u68 68),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z332 71),(R Z3938 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1056,(R Z5023 u107 107),Z1056,Z1056⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u116 116),Z5844,(R (R u100 (R Z1867 u68 68) 100) u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116)⟩,⟨Z2656,Z7067,Z2656,Z2656⟩⟩,⟨⟨(R Z514 u12 12),Z4302,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1207 u20 20),Z5321,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6214,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2860 127),(R Z7578 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z699,Z4454,Z699,Z699⟩,⟨(R Z1389 u95 95),Z5470,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2245,(R Z6566 u28 28),Z2245,Z2245⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3546,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z902 84),Z4687,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1692 65),Z5770,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2505 u128 128),Z6889,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z368 71),Z4112,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5048,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1911,(R Z5970 u68 68),Z1911,Z1911⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7178 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u76 Z591 76),Z4340,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1232,Z5376,Z1232,Z1232⟩,⟨(R u100 Z2075 100),Z6334,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7641 u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z725 7),Z4565,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u76 Z1432 76),Z5494,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2310,(R Z6666 u116 116),Z2310,Z2310⟩,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z788,(R Z4598 u107 107),Z788,Z788⟩,⟨(R Z1498 u125 125),(R Z5556 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6751 u68 68),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩⟩,⟨⟨Z287,Z3663,Z287,Z287⟩,⟨(R u84 Z950 84),Z4929,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1744 102),(R Z5799 u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2556,(R Z6937 u95 95),Z2556,Z2556⟩⟩,⟨⟨Z440,Z4240,Z440,Z440⟩,⟨Z1128,Z5273,Z1128,Z1128⟩,⟨(R u102 Z1974 102),Z6054,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u126 Z2800 126),(R Z7322 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z638,(R Z4388 u107 107),Z638,Z638⟩,⟨Z1296,Z5401,Z1296,Z1296⟩,⟨Z2145,Z6434,Z2145,Z2145⟩,⟨(R u121 Z2956 121),(R Z7753 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨Z35,Z3427,Z35,Z35⟩,⟨(R u1 Z814 1),Z4628,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1558,Z5612,Z1558,Z1558⟩,⟨(R Z2426 u63 63),(R Z6807 u68 68),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z319 71),Z3799,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1025,Z4963,Z1025,Z1025⟩,⟨(R Z1790 u36 36),Z5824,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2612 u116 116),(R Z6996 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4280 u107 107),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u71 Z1171 71),Z5294,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),Z6138,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2847 u63 63),(R Z7424 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z679,Z4432,Z679,Z679⟩,⟨Z1355,Z5428,Z1355,Z1355⟩,⟨Z2194,Z6510,Z2194,Z2194⟩,(R u57 Z3034 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z873,Z4665,Z873,Z873⟩,⟨(R (R Z1655 u95 95) u128 128),(R Z5754 u107 107),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z6841 u28 28) u68 68),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z336 7),Z4062,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1064,(R Z5027 u107 107),Z1064,Z1064⟩,⟨Z1871,Z5850,Z1871,Z1871⟩,⟨(R Z2660 u116 116),Z7075,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u76 Z522 76),Z4306,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1215 84),Z5325,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u102 Z2058 102),Z6234,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z2866 127),(R Z7590 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z703,Z4460,Z703,Z703⟩,⟨(R Z1393 u95 95),(R Z5476 u107 107),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6590 u95 95),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,(R Z3121 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3606,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z906 84),Z4699,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1700 65),Z5775,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),Z6893,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z387,Z4192,Z387,Z387⟩,⟨Z1103,Z5054,Z1103,Z1103⟩,⟨(R u102 Z1952 102),(R Z5986 u68 68),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2738,(R Z7239 u95 95),Z2738,Z2738⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4346,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u57 Z1244 57),Z5380,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),Z6358,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7650 u28 28) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4570,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5499,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6690,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3326,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z768,Z4578,Z768,Z768⟩,⟨Z1461,Z5506,Z1461,Z1461⟩,⟨Z2330,(R Z6713 u68 68),Z2330,Z2330⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3632,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z917,Z4704,Z917,Z917⟩,⟨Z1712,Z5783,Z1712,Z1712⟩,⟨(R u57 Z2524 57),Z6898,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4203,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1110,Z5214,Z1110,Z1110⟩,⟨(R u102 Z1960 102),(R Z6006 u68 68),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2748,(R Z7288 u116 116),Z2748,Z2748⟩⟩,⟨⟨Z609,Z4356,Z609,Z609⟩,⟨(R u121 Z1265 121),(R Z5386 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2100 57),Z6378,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2940 57),(R Z7693 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3386,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z796 76),(R Z4604 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u126 Z1536 126),Z5566,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6767 u68 68),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩⟩,⟨⟨(R u102 Z292 102),Z3690,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z997 84),(R Z4943 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z1752 100),(R Z5805 u107 107),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2576,(R Z6957 u116 116),Z2576,Z2576⟩⟩,⟨⟨Z460,Z4248,Z460,Z460⟩,⟨(R u7 Z1139 7),(R Z5279 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),Z6078,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7336,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z649,Z4400,Z649,Z649⟩,⟨Z1319,Z5408,Z1319,Z1319⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6454 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7845,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3445,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),Z4641,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1577 u63 63),(R Z5620 u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2437 127),(R Z6814 u68 68),(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 Z325 71),Z3823,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1041,(R Z5012 u107 107),Z1041,Z1041⟩,⟨(R Z1817 u107 107),Z5833,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2623,Z7038,Z2623,Z2623⟩⟩,⟨⟨Z483,Z4291,Z483,Z483⟩,⟨Z1191,Z5305,Z1191,Z1191⟩,⟨(R u71 Z2021 71),Z6182,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z2853 127),Z7505,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z687,Z4443,Z687,Z687⟩,⟨(R (R Z1363 u28 28) u155 155),Z5441,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2206,(R (R Z6534 u28 28) u95 95),Z2206,Z2206⟩,(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3506,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z891 84),Z4676,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1663 1),(R Z5759 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,(R Z6863 u68 68),Z2487,Z2487⟩⟩,⟨⟨(R u7 Z341 7),(R Z4088 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1074,Z5037,Z1074,Z1074⟩,⟨Z1897,Z5864,Z1897,Z1897⟩,⟨Z2665,(R Z7097 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u76 Z576 76),Z4318,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1222,Z5345,Z1222,Z1222⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6294,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨Z2884,(R (R Z7595 u28 28) u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z713 7),(R Z4555 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1425 84),Z5483,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6626,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3355,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z778,Z4583,Z778,Z778⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5544,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2342 u125 125),(R Z6718 u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z261,Z3642,Z261,Z261⟩,⟨(R Z940 u20 20),Z4716,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5790 u107 107),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u121 Z2541 121),(R Z6922 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4220 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1119,Z5220,Z1119,Z1119⟩,⟨(R u102 Z1965 102),(R Z6026 u68 68),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2761,Z7301,Z2761,Z2761⟩⟩,⟨⟨Z626,Z4362,Z626,Z626⟩,⟨(R u121 Z1274 121),Z5392,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),Z6398,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2947 57),Z7723,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3413,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z800,(R Z4613 u107 107),Z800,Z800⟩,⟨(R u126 Z1544 126),Z5578,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2402,(R Z6780 u68 68),Z2402,Z2402⟩⟩,⟨⟨(R u7 Z305 7),Z3729,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z4952,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u102 Z1756 102),(R Z5811 u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6972 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u76 Z467 76),Z4259,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u7 Z1146 7),Z5285,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),Z6102,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7347,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z654,Z4412,Z654,Z654⟩,⟨Z1337,Z5413,Z1337,Z1337⟩,⟨Z2183,Z6474,Z2183,Z2183⟩,(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3469,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z851 65),Z4650,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1614,Z5630,Z1614,Z1614⟩,⟨Z2454,(R (R Z6819 u28 28) u68 68),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z329 71),Z3866,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1051,Z5018,Z1051,Z1051⟩,⟨(R u100 Z1855 100),Z5840,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2651,Z7062,Z2651,Z2651⟩⟩,⟨⟨Z491,Z4298,Z491,Z491⟩,⟨Z1202,Z5317,Z1202,Z1202⟩,⟨Z2030,(R Z6198 u95 95),Z2030,Z2030⟩,⟨Z2857,(R (R Z7529 u28 28) u116 116),Z2857,Z2857⟩⟩,⟨⟨Z692,Z4450,Z692,Z692⟩,⟨Z1375,Z5467,Z1375,Z1375⟩,⟨(R Z2213 u171 171),(R Z6550 u28 28),(R Z2213 u171 171),(R Z2213 u171 171)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3522,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,Z4684,Z897,Z897⟩,⟨(R u1 Z1677 1),Z5766,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2501 u128 128),Z6886,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4103,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1079,Z5043,Z1079,Z1079⟩,⟨(R u102 Z1902 102),(R Z5958 u68 68),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2677,Z7127,Z2677,Z2677⟩⟩,⟨⟨(R u76 Z584 76),(R Z4334 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u84 Z1226 84),Z5350,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u102 Z2072 102),(R Z6314 u95 95),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7634 u95 95),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z720 7),Z4562,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1429 84),Z5489,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u76 Z2287 76),Z6650,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3373,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z783 u12 12),(R Z4594 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z5552 u107 107),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R Z2347 u125 125),(R (R Z6722 u68 68) u95 95),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R Z270 u38 38),Z3649,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z945 84),Z4724,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u100 Z1740 100),(R Z5796 u107 107),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2548 121),Z6928,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4232,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1125,Z5269,Z1125,Z1125⟩,⟨(R u102 Z1971 102),Z6042,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2769 u125 125),Z7314,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z632,Z4371,Z632,Z632⟩,⟨(R u121 Z1280 121),Z5398,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,(R Z6414 u95 95),Z2136,Z2136⟩,⟨(R u121 Z2952 121),(R (R (R Z7739 u28 28) u95 95) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3422,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z804,Z4623,Z804,Z804⟩,⟨Z1554,(R Z5608 u107 107),Z1554,Z1554⟩,⟨Z2412,(R (R Z6797 u68 68) u95 95),Z2412,Z2412⟩⟩,⟨⟨(R u7 Z316 7),Z3754,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),Z4960,(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1782,Z5820,Z1782,Z1782⟩,⟨(R Z2608 u116 116),(R Z6983 u95 95),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z473,Z4274,Z473,Z473⟩,⟨(R u71 Z1161 71),Z5290,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),Z6126,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2829,(R Z7364 u95 95),Z2829,Z2829⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4416,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1341,Z5423,Z1341,Z1341⟩,⟨Z2188,(R Z6498 u95 95),Z2188,Z2188⟩,(R u57 Z3022 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z859,Z4655,Z859,Z859⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5645,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2472,(R (R Z6829 u28 28) u68 68),Z2472,Z2472⟩⟩,⟨⟨(R u71 Z333 71),Z3967,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1058,(R Z5024 u107 107),Z1058,Z1058⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z5845,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,⟨Z2657,Z7070,Z2657,Z2657⟩⟩,⟨⟨(R Z515 u12 12),Z4303,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u84 Z1209 84),Z5322,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2055 u36 36),Z6218,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z2862 127),(R Z7579 u95 95),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z700,Z4455,Z700,Z700⟩,⟨(R Z1390 u95 95),Z5471,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2248,(R Z6570 u95 95),Z2248,Z2248⟩,(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3547,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z903 84),Z4688,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1694 65),Z5771,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2506 u128 128),Z6890,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u71 Z369 71),Z4114,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5049,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1914,(R Z5974 u68 68),Z1914,Z1914⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7217 u28 28),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4342,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1235,Z5377,Z1235,Z1235⟩,⟨Z2076,(R Z6342 u116 116),Z2076,Z2076⟩,⟨Z2914,Z7642,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z733 71),Z4566,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5495,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2313,Z6674,Z2313,Z2313⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z790 76),(R Z4599 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5557 u107 107),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u126 Z2384 126),(R (R Z6754 u28 28) u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u102 Z288 102),Z3665,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z952 84),Z4930,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1746,(R Z5800 u107 107),Z1746,Z1746⟩,⟨Z2560,Z6940,Z2560,Z2560⟩⟩,⟨⟨Z446,Z4243,Z446,Z446⟩,⟨Z1129,Z5274,Z1129,Z1129⟩,⟨(R u102 Z1975 102),Z6058,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u126 Z2803 126),(R Z7323 u95 95),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z641,Z4391,Z641,Z641⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5403,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2151,Z6438,Z2151,Z2151⟩,⟨(R u121 Z2957 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3428,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),Z4631,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1559,Z5614,Z1559,Z1559⟩,⟨(R Z2427 u63 63),(R (R Z6808 u28 28) u68 68),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),Z3800,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1028,Z4964,Z1028,Z1028⟩,⟨Z1791,Z5825,Z1791,Z1791⟩,⟨Z2613,(R Z6997 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u76 Z479 76),Z4283,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u71 Z1174 71),Z5296,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),Z6150,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2848,(R (R Z7451 u28 28) u116 116),Z2848,Z2848⟩⟩,⟨⟨Z680,(R Z4434 u107 107),Z680,Z680⟩,⟨Z1358,Z5429,Z1358,Z1358⟩,⟨Z2196,Z6514,Z2196,Z2196⟩,(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3500,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z881,Z4666,Z881,Z881⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z5755 u107 107),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z6844 u28 28) u68 68),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z337 7),Z4064,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1067,Z5030,Z1067,Z1067⟩,⟨Z1885,Z5854,Z1885,Z1885⟩,⟨(R Z2661 u116 116),Z7076,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u76 Z525 76),Z4307,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1217,Z5335,Z1217,Z1217⟩,⟨(R u102 Z2059 102),Z6242,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2868 127),(R Z7591 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z704,Z4462,Z704,Z704⟩,⟨Z1421,(R Z5477 u107 107),Z1421,Z1421⟩,⟨(R (R Z2268 u12 12) u36 36),(R (R Z6594 u95 95) u116 116),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3609,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z908,Z4700,Z908,Z908⟩,⟨(R u65 Z1701 65),Z5776,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2515 57),Z6894,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4195,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1104,Z5203,Z1104,Z1104⟩,⟨(R u102 Z1953 102),(R (R Z5990 u28 28) u68 68),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7248 u28 28) u95 95),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4347,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u57 Z1245 57),(R Z5382 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2091 57),(R Z6362 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2928 u128 128),(R Z7651 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z746 71),Z4571,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u84 Z1438 84),Z5500,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6694 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z772,Z4580,Z772,Z772⟩,⟨Z1464,Z5519,Z1464,Z1464⟩,⟨Z2332,(R Z6715 u68 68),Z2332,Z2332⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3633,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z932,Z4712,Z932,Z932⟩,⟨Z1720,Z5784,Z1720,Z1720⟩,⟨(R u57 Z2525 57),(R Z6899 u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4204,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1113,Z5215,Z1113,Z1113⟩,⟨(R u102 Z1961 102),(R Z6010 u68 68),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2749,Z7295,Z2749,Z2749⟩⟩,⟨⟨Z620,Z4358,Z620,Z620⟩,⟨(R u121 Z1268 121),(R Z5387 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2102 57),Z6382,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2941 57),(R (R Z7695 u28 28) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3388,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z797 76),(R Z4608 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u126 Z1539 126),Z5567,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2393 126),(R (R Z6769 u28 28) u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u102 Z293 102),Z3691,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z998 84),Z4948,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1753 100),(R Z5807 u107 107),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6961 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z461 u12 12),Z4254,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u7 Z1141 7),(R Z5280 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),Z6082,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2813 126),Z7337,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z651,Z4403,Z651,Z651⟩,⟨Z1328,Z5409,Z1328,Z1328⟩,⟨Z2171,(R Z6458 u95 95),Z2171,Z2171⟩,(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3446,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z845 65),Z4642,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1578 u63 63),(R Z5622 u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u127 Z2441 127),(R Z6815 u68 68),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z326 71),Z3824,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1044,Z5014,Z1044,Z1044⟩,⟨(R u100 Z1845 100),Z5835,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2629,Z7056,Z2629,Z2629⟩⟩,⟨⟨Z484,Z4292,Z484,Z484⟩,⟨Z1196,Z5308,Z1196,Z1196⟩,⟨(R u71 Z2022 71),Z6186,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2854,(R Z7510 u116 116),Z2854,Z2854⟩⟩,⟨⟨Z689,Z4446,Z689,Z689⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5464 u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2207,(R Z6538 u28 28),Z2207,Z2207⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3517,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z892 84),Z4679,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1666 1),Z5762,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2489,(R Z6868 u68 68),Z2489,Z2489⟩⟩,⟨⟨(R u7 Z342 7),Z4092,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1075,Z5039,Z1075,Z1075⟩,⟨(R u102 Z1898 102),Z5866,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2667,Z7107,Z2667,Z2667⟩⟩,⟨⟨(R u76 Z578 76),Z4319,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1223,Z5346,Z1223,Z1223⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6298,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨Z2885,(R Z7596 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z714 7),(R Z4556 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u76 Z1426 76),Z5485,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2284 76),Z6634,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3357,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z779 u12 12),Z4584,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1478,Z5545,Z1478,Z1478⟩,⟨(R Z2344 u125 125),(R Z6719 u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z264,Z3644,Z264,Z264⟩,⟨(R Z942 u20 20),Z4721,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1736 u36 36),(R Z5791 u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2542 121),(R Z6923 u95 95),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4224,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1121,Z5233,Z1121,Z1121⟩,⟨(R u102 Z1966 102),Z6030,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2764,Z7302,Z2764,Z2764⟩⟩,⟨⟨Z628,Z4363,Z628,Z628⟩,⟨(R u121 Z1276 121),Z5394,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z6402,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7729,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3415,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z801 76),(R Z4614 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u126 Z1545 126),Z5579,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2405,(R Z6793 u68 68),Z2405,Z2405⟩⟩,⟨⟨(R u7 Z306 7),Z3732,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4956,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1757 102),(R Z5812 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2596,(R Z6973 u95 95),Z2596,Z2596⟩⟩,⟨⟨(R u76 Z469 76),Z4260,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u7 Z1148 7),Z5286,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),Z6110,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,(R Z7358 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z657,Z4413,Z657,Z657⟩,⟨Z1338,Z5415,Z1338,Z1338⟩,⟨Z2185,Z6478,Z2185,Z2185⟩,Z3018⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3470,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z853 65),Z4651,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5636,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2459,(R (R Z6820 u68 68) u95 95),Z2459,Z2459⟩⟩,⟨⟨(R u71 Z330 71),Z3868,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1053,Z5019,Z1053,Z1053⟩,⟨(R (R u100 Z1865 100) u116 116),Z5841,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2652,Z7063,Z2652,Z2652⟩⟩,⟨⟨Z493,Z4299,Z493,Z493⟩,⟨(R Z1203 u20 20),(R Z5318 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2038,Z6202,Z2038,Z2038⟩,⟨Z2858,Z7567,Z2858,Z2858⟩⟩,⟨⟨Z693,Z4451,Z693,Z693⟩,⟨Z1376,Z5468,Z1376,Z1376⟩,⟨Z2242,(R Z6554 u28 28),Z2242,Z2242⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3524,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z899,Z4685,Z899,Z899⟩,⟨(R u1 Z1678 1),Z5768,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2503 u128 128),Z6887,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4104,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1082,Z5044,Z1082,Z1082⟩,⟨(R u102 Z1903 102),(R Z5962 u68 68),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7133 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4335 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u84 Z1227 84),(R Z5373 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u100 Z2073 100),Z6322,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7637,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z722 7),Z4563,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u76 Z1430 76),Z5491,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6654,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3375,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z785 76),(R Z4595 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5553 u107 107),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u126 Z2377 126),(R Z6724 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R Z271 u38 38),Z3651,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u84 Z947 84),Z4922,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z1741 100),(R Z5797 u107 107),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2550 121),Z6934,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4236,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1126,Z5270,Z1126,Z1126⟩,⟨(R u102 Z1972 102),Z6046,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2770 u125 125),Z7317,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z635,Z4382,Z635,Z635⟩,⟨Z1282,Z5399,Z1282,Z1282⟩,⟨Z2138,Z6422,Z2138,Z2138⟩,⟨(R u121 Z2953 121),(R Z7750 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3424,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z808,Z4624,Z808,Z808⟩,⟨Z1555,Z5610,Z1555,Z1555⟩,⟨Z2423,(R Z6799 u68 68),Z2423,Z2423⟩⟩,⟨⟨(R u7 Z317 7),Z3756,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z4961,(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R Z1787 u36 36),Z5821,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2610 u116 116),(R Z6990 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z476,Z4276,Z476,Z476⟩,⟨(R u71 Z1165 71),Z5292,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2007 71),(R Z6130 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2832,(R Z7413 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4430,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1352,Z5424,Z1352,Z1352⟩,⟨Z2191,Z6502,Z2191,Z2191⟩,(R u57 Z3032 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z864,Z4660,Z864,Z864⟩,⟨Z1646,Z5648,Z1646,Z1646⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z6830 u68 68) u95 95),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z334,Z4056,Z334,Z334⟩,⟨Z1060,(R Z5025 u107 107),Z1060,Z1060⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u116 116),Z5847,(R (R u100 (R Z1869 u68 68) 100) u116 116),(R (R u100 (R Z1869 u68 68) 100) u116 116)⟩,⟨Z2658,(R Z7072 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R Z518 u12 12),Z4304,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1212,Z5323,Z1212,Z1212⟩,⟨(R (R Z2056 u36 36) u38 38),Z6222,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2864,(R (R Z7588 u28 28) u95 95),Z2864,Z2864⟩⟩,⟨⟨Z701,Z4458,Z701,Z701⟩,⟨Z1391,(R Z5474 u107 107),Z1391,Z1391⟩,⟨Z2254,(R Z6574 u95 95),Z2254,Z2254⟩,(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3550,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z904 84),Z4695,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1695 65),Z5772,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,(R Z6891 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z370 71),Z4115,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5051,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1923,(R Z5978 u68 68),Z1923,Z1923⟩,⟨Z2719,Z7223,Z2719,Z2719⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4343,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u57 Z1239 57),Z5378,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z6350,Z2083,Z2083⟩,⟨Z2920,(R (R Z7643 u28 28) u95 95),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z736 71),Z4567,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u84 Z1435 84),Z5496,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6682 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z791 76),(R Z4600 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u126 Z1530 126),Z5560,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2386 126),(R (R Z6755 u68 68) u95 95),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u102 Z289 102),Z3666,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z958,Z4933,Z958,Z958⟩,⟨(R u102 (R u100 Z1749 100) 102),(R Z5802 u107 107),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨Z2563,Z6941,Z2563,Z2563⟩⟩,⟨⟨Z450,Z4244,Z450,Z450⟩,⟨(R u7 Z1132 7),Z5275,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1976 102),(R Z6062 u28 28),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7332,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z644,Z4392,Z644,Z644⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5404,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6442 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u121 Z2961 121),(R (R Z7764 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3430,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z821 1),Z4632,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1564,Z5615,Z1564,Z1564⟩,⟨Z2429,(R (R Z6809 u68 68) u95 95),Z2429,Z2429⟩⟩,⟨⟨(R u71 Z321 71),Z3818,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1032,Z4976,Z1032,Z1032⟩,⟨(R u100 Z1792 100),Z5826,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2617,(R (R Z6999 u28 28) u116 116),Z2617,Z2617⟩⟩,⟨⟨(R u76 Z480 76),Z4284,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1177 u95 95),Z5301,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u71 Z2016 71),(R Z6162 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2850 u63 63),(R Z7454 u95 95),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z682,(R Z4435 u107 107),Z682,Z682⟩,⟨Z1359,Z5433,Z1359,Z1359⟩,⟨Z2197,Z6518,Z2197,Z2197⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨Z88,Z3501,Z88,Z88⟩,⟨Z882,Z4667,Z882,Z882⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z5756 u107 107),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨Z2481,(R (R (R Z6846 u28 28) u68 68) u116 116),Z2481,Z2481⟩⟩,⟨⟨(R u7 Z338 7),Z4071,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1070,Z5033,Z1070,Z1070⟩,⟨Z1888,Z5855,Z1888,Z1888⟩,⟨(R Z2662 u116 116),Z7077,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z545 u107 107),Z4308,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1219 84),Z5337,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u100 Z2061 100),(R Z6254 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u127 Z2869 127),(R Z7592 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z705,Z4463,Z705,Z705⟩,⟨(R u84 Z1422 84),(R Z5478 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u100 Z2279 100),Z6602,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3610,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z909,Z4701,Z909,Z909⟩,⟨(R u65 Z1703 65),Z5777,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),Z6895,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4196,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1105,Z5206,Z1105,Z1105⟩,⟨(R u102 Z1954 102),(R (R Z5994 u68 68) u95 95),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7250 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4348,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u57 Z1248 57),(R Z5383 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),(R Z6366 u95 95),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7653 u95 95),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),Z4572,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u76 Z1439 76),Z5501,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2321 u61 61) u173 173),Z6698,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z773,Z4581,Z773,Z773⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5542 u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2334,(R Z6716 u68 68),Z2334,Z2334⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3635,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z935,Z4714,Z935,Z935⟩,⟨(R (R Z1733 u36 36) u38 38),Z5786,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u121 Z2535 121),Z6900,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4214,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1114,Z5218,Z1114,Z1114⟩,⟨(R u102 Z1962 102),(R Z6014 u68 68),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2757,(R Z7297 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z621,Z4359,Z621,Z621⟩,⟨(R u121 Z1270 121),(R Z5388 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2115 121),Z6386,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2945 57),(R Z7698 u95 95),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3390,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z798,(R Z4610 u107 107),Z798,Z798⟩,⟨(R u126 Z1541 126),Z5570,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R (R Z6770 u68 68) u95 95),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩⟩,⟨⟨Z294,Z3696,Z294,Z294⟩,⟨(R u84 Z1001 84),Z4949,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u100 Z1754 100),(R Z5808 u107 107),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6965,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z462 u12 12),Z4255,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u7 Z1143 7),(R Z5282 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),(R Z6094 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7343 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z652,Z4404,Z652,Z652⟩,⟨Z1331,Z5410,Z1331,Z1331⟩,⟨Z2177,Z6462,Z2177,Z2177⟩,(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3447,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),Z4643,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1579 u63 63),(R Z5623 u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2443 127),(R Z6817 u68 68),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z327 71),Z3825,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1046,Z5015,Z1046,Z1046⟩,⟨(R u100 Z1846 100),Z5838,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2632,(R Z7058 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z485,Z4295,Z485,Z485⟩,⟨Z1197,Z5310,Z1197,Z1197⟩,⟨(R u71 Z2023 71),Z6190,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2855,(R Z7520 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z690,Z4447,Z690,Z690⟩,⟨(R (R Z1365 u28 28) u155 155),Z5465,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R Z2210 u171 171),(R Z6542 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3071⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3519,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z894 84),Z4680,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1668 1),Z5763,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2493,Z6884,Z2493,Z2493⟩⟩,⟨⟨(R u7 Z343 7),Z4096,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1076,Z5040,Z1076,Z1076⟩,⟨(R u102 Z1899 102),Z5869,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2668,(R Z7118 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u76 Z579 76),Z4330,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1224,Z5347,Z1224,Z1224⟩,⟨(R u102 Z2070 102),Z6306,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2888,(R Z7598 u95 95),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z716 7),Z4560,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1427,Z5486,Z1427,Z1427⟩,⟨(R u100 Z2285 100),Z6638,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3359,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z780 u12 12),(R Z4590 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1481,Z5548,Z1481,Z1481⟩,⟨(R Z2345 u125 125),(R Z6720 u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z268,Z3645,Z268,Z268⟩,⟨Z943,Z4722,Z943,Z943⟩,⟨(R (R Z1738 u36 36) u38 38),(R Z5793 u107 107),(R (R Z1738 u36 36) u38 38),(R (R Z1738 u36 36) u38 38)⟩,⟨(R u121 Z2544 121),Z6926,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4228,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1123,Z5245,Z1123,Z1123⟩,⟨(R u102 Z1968 102),Z6034,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2766 u125 125),Z7303,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z629,Z4364,Z629,Z629⟩,⟨(R u121 Z1277 121),Z5395,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z6406,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2949 121),(R (R Z7734 u28 28) u95 95),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z802 76),(R Z4615 u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u126 Z1546 126),Z5582,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2406,(R Z6794 u68 68),Z2406,Z2406⟩⟩,⟨⟨(R u7 Z314 7),Z3750,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R Z4957 u107 107),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1765,(R Z5814 u107 107),Z1765,Z1765⟩,⟨Z2605,Z6976,Z2605,Z2605⟩⟩,⟨⟨(R u76 Z470 76),Z4263,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u7 Z1149 7),Z5287,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),Z6118,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2826,(R (R Z7360 u28 28) u116 116),Z2826,Z2826⟩⟩,⟨⟨Z663,Z4414,Z663,Z663⟩,⟨Z1339,Z5421,Z1339,Z1339⟩,⟨Z2186,(R Z6486 u116 116),Z2186,Z2186⟩,(R u57 Z3020 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3471,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z854 65),Z4652,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5638,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2461,(R Z6822 u68 68),Z2461,Z2461⟩⟩,⟨⟨(R u71 Z331 71),Z3914,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1054,(R Z5022 u107 107),Z1054,Z1054⟩,⟨(R u100 (R Z1866 u68 68) 100),Z5843,(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,⟨Z2655,Z7064,Z2655,Z2655⟩⟩,⟨⟨Z509,Z4300,Z509,Z509⟩,⟨(R Z1205 u20 20),Z5320,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6206,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2859 127),(R Z7568 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z695,Z4452,Z695,Z695⟩,⟨(R Z1388 u95 95),Z5469,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2243,(R (R Z6562 u28 28) u116 116),Z2243,Z2243⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3545,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u84 Z901 84),Z4686,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1689 65),Z5769,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2504 u128 128),Z6888,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4108,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1088,Z5045,Z1088,Z1088⟩,⟨(R u102 Z1905 102),(R Z5966 u68 68),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2690 u20 20) u36 36),Z7176,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4336 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1228,Z5375,Z1228,Z1228⟩,⟨(R u100 Z2074 100),Z6330,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7638,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z723 7),Z4564,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1431 84),Z5492,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2295,Z6658,Z2295,Z2295⟩,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3376,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z787,(R Z4596 u107 107),Z787,Z787⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5554 u107 107),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u126 Z2380 126),(R Z6749 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u102 Z286 102),Z3661,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u84 Z948 84),Z4927,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1743 102),(R Z5798 u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2551 121),(R Z6936 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z436,Z4239,Z436,Z436⟩,⟨Z1127,Z5271,Z1127,Z1127⟩,⟨(R u102 Z1973 102),Z6050,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2771 u125 125),Z7320,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z637,Z4384,Z637,Z637⟩,⟨Z1288,Z5400,Z1288,Z1288⟩,⟨Z2140,Z6430,Z2140,Z2140⟩,⟨(R u121 Z2955 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3425,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z811,Z4625,Z811,Z811⟩,⟨Z1556,Z5611,Z1556,Z1556⟩,⟨(R Z2425 u63 63),(R Z6806 u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 Z318 71),Z3793,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1023,Z4962,Z1023,Z1023⟩,⟨(R Z1788 u36 36),Z5823,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2611,(R (R Z6992 u28 28) u95 95),Z2611,Z2611⟩⟩,⟨⟨(R u76 Z477 76),(R Z4278 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u71 Z1167 71),Z5293,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2010 71),(R Z6134 u95 95),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2838,Z7418,Z2838,Z2838⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4431,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1353,Z5425,Z1353,Z1353⟩,⟨Z2193,Z6506,Z2193,Z2193⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z869,Z4664,Z869,Z869⟩,⟨(R (R Z1654 u95 95) u128 128),Z5650,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6832 u68 68),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z335 7),Z4060,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1062,(R Z5026 u107 107),Z1062,Z1062⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u116 116),Z5848,(R (R u100 (R Z1870 u68 68) 100) u116 116),(R (R u100 (R Z1870 u68 68) 100) u116 116)⟩,⟨Z2659,(R Z7073 u95 95),Z2659,Z2659⟩⟩,⟨⟨Z519,Z4305,Z519,Z519⟩,⟨(R u84 Z1213 84),Z5324,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u102 (R u100 Z2057 100) 102),(R Z6226 u116 116),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u127 Z2865 127),(R Z7589 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z702,Z4459,Z702,Z702⟩,⟨(R Z1392 u95 95),(R Z5475 u107 107),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6586 u95 95),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,(R Z3120 u128 128)⟩⟩,⟨⟨⟨Z194,Z3551,Z194,Z194⟩,⟨(R u84 Z905 84),Z4696,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1698 65),Z5774,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),(R Z6892 u95 95),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z386 u68 68),Z4116,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5052,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u102 Z1951 102),(R Z5982 u68 68),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2735,(R Z7228 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u76 Z595 76),Z4344,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u57 Z1242 57),Z5379,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),Z6354,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7646 u28 28),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),Z4568,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u76 Z1436 76),Z5497,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6686,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z794,(R Z4602 u107 107),Z794,Z794⟩,⟨(R u126 Z1533 126),Z5563,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6764 u68 68),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩⟩,⟨⟨Z290,Z3670,Z290,Z290⟩,⟨Z961,Z4934,Z961,Z961⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5803 u107 107),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2564,Z6942,Z2564,Z2564⟩⟩,⟨⟨Z457,Z4246,Z457,Z457⟩,⟨(R u7 Z1135 7),(R Z5277 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,(R Z6066 u95 95),Z1977,Z1977⟩,⟨(R u126 Z2807 126),(R Z7333 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z646,Z4396,Z646,Z646⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5405,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6446,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u121 Z2962 121),(R (R Z7768 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3441,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),Z4636,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1565,(R Z5618 u107 107),Z1565,Z1565⟩,⟨(R u127 Z2430 127),(R Z6812 u68 68),(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u71 Z322 71),Z3821,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1034,Z4977,Z1034,Z1034⟩,⟨(R u100 Z1794 100),Z5829,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2619,Z7016,Z2619,Z2619⟩⟩,⟨⟨(R u76 Z481 76),Z4288,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1182,Z5303,Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z6174,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2851 u63 63),Z7470,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z683,(R Z4436 u107 107),Z683,Z683⟩,⟨Z1360,Z5437,Z1360,Z1360⟩,⟨Z2198,(R Z6526 u116 116),Z2198,Z2198⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3503,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,Z4668,Z884,Z884⟩,⟨(R Z1658 u128 128),(R Z5757 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2484,(R (R Z6849 u68 68) u95 95),Z2484,Z2484⟩⟩,⟨⟨(R u7 Z339 7),Z4084,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1072,Z5034,Z1072,Z1072⟩,⟨(R Z1893 u38 38),Z5858,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2663 u116 116),Z7078,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u76 Z573 76),Z4315,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 Z1220 84),Z5338,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u100 Z2062 100),(R Z6258 u95 95),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2874,(R Z7593 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z707 7),Z4464,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u76 Z1423 76),(R Z5479 u107 107),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u76 Z2281 76),Z6614,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3206 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3611,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z910,Z4702,Z910,Z910⟩,⟨(R u65 Z1704 65),Z5780,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2521 57),Z6896,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4200,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1108,Z5212,Z1108,Z1108⟩,⟨(R u102 Z1957 102),(R Z5998 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7251 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z599,Z4352,Z599,Z599⟩,⟨(R u57 Z1253 57),(R Z5384 u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2097 57),Z6370,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7654 u95 95),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z758,Z4574,Z758,Z758⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5503,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2323,(R Z6702 u116 116),Z2323,Z2323⟩,Z3323⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39318 ok39318)
