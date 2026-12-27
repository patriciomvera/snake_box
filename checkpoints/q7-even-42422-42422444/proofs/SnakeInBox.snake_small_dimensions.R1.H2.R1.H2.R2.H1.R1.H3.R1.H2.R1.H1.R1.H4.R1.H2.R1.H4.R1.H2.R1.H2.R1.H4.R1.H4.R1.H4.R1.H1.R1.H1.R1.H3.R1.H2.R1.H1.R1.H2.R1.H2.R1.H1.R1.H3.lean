import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s27803 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008889888475185176) (lf 90117) (lf 90117)) (node (lf 15100813471) (lf 7379535399074901999670) (lf 15100813471) (lf 15100813471)) (node (lf 112713432342661) (lf 8191291192222633558024) (lf 112713432342661) (lf 112713432342661)) (lf 136904835915977)) (node (node (lf 1138699) (lf 1035927978913873974) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 1035930177333149754) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 7231844334202947633172) (lf 120410416455883) (lf 120410416455883)) (lf 16577781975)) (node (node (lf 3422740499) (lf 14362001419) (lf 3422740499) (lf 3422740499)) (node (lf 12550824099) (lf 136354475212896) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 96767761055776) (lf 14295916739) (lf 14295916739)) (lf 3522841)) (node (node (lf 88520954912905) (lf 10201579544) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685058221) (lf 1103512763341062206) (lf 12685058221) (lf 12685058221)) (node (lf 122610245099727) (lf 8781695118660283990078) (lf 122610245099727) (lf 122610245099727)) (lf 3391829))) (node (node (node (lf 1597575) (lf 116559776407636) (lf 1597575) (lf 1597575)) (node (lf 6644097059) (lf 9150449851752004452406) (lf 6644097059) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 8781343810401557757964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8523735087)) (node (node (lf 112711552868493) (lf 102263642112058) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 126456722931776) (lf 95119232770189) (lf 95119232770189)) (node (lf 114362968211596) (lf 7305604289999667413014) (lf 114362968211596) (lf 114362968211596)) (lf 17181868220)) (node (node (lf 46732801155093) (lf 123153758814219) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633159703) (lf 1103475376589717516) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098995421161226388) (lf 8560145024297365651492) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227943)) (node (node (lf 120409073868947) (lf 12483657786) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405471) (lf 1103512765488545886) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025113761) (lf 130855172161606) (lf 123710025113761) (lf 123710025113761)) (lf 3408225))) (node (node (node (lf 4630814725) (lf 864790093561856052) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499043) (lf 8265123229802647207990) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 8560054939110678544396) (lf 1646665) (lf 1646665)) (lf 974899)) (node (node (lf 1302663) (lf 954873081225707592) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 126457259802696) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 7674737329858134196246) (lf 14966972619) (lf 14966972619)) (lf 3318163)) (node (node (lf 7822230218758660702340) (lf 963864888458526744) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2039991) (lf 1103492969447112726) (lf 2039991) (lf 2039991)) (node (lf 1108007568553853078) (lf 8560289140584953397286) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3359031)) (node (node (lf 103364831641740) (lf 1409150) (lf 103364831641740) (lf 103364831641740)) (node (lf 106115691421857) (lf 7010483398720960593928) (lf 106115691421857) (lf 106115691421857)) (lf 1892455) (lf 3506553))) (node (node (node (lf 1122439) (lf 837769590141796363) (lf 1122439) (lf 1122439)) (node (lf 12282355879) (lf 9150449853951027707962) (lf 12282355879) (lf 12282355879)) (node (lf 110514274869385) (lf 111060070252556) (lf 110514274869385) (lf 110514274869385)) (lf 2007253)) (node (node (lf 5436088337) (lf 13691240459) (lf 5436088337) (lf 5436088337)) (node (lf 12953460909) (lf 126458065109076) (lf 12953460909) (lf 12953460909)) (node (lf 123709085524113) (lf 7674701303260138422298) (lf 123709085524113) (lf 123709085524113)) (lf 3211535)) (node (node (lf 7896026205551489900678) (lf 8486367048604578218008) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1414162721943142426) (lf 1103478676869480486) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 7305793463174249873470) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 10671579287) (lf 109963242962996) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 104462731952136) (lf 13624713411) (lf 13624713411)) (lf 131407143526599) (lf 136348502523915)))) (node (node (node (node (lf 286739) (lf 1116976279532273688) (lf 286739) (lf 286739)) (node (lf 15100813465) (lf 8264979114614571089974) (lf 15100813465) (lf 15100813465)) (node (lf 7822338331541218279556) (lf 130851011411976) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136355080093896)) (node (node (lf 614411) (lf 864793392096739386) (lf 614411) (lf 614411)) (node (lf 11745468587) (lf 9150485886046581620800) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 91269397528596) (lf 14698520779) (lf 14698520779)) (lf 2039929)) (node (node (lf 12013707411) (lf 117656200593419) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856932) (lf 16644030584) (lf 169328347856932) (lf 169328347856932)) (node (lf 14430134419) (lf 8560145022098342395936) (lf 14430134419) (lf 14430134419)) (lf 3277083)) (node (node (lf 720660063086346376) (lf 112162267037748) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356244535) (lf 1103496271203270726) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008928926708973726) (lf 7674755369545411149892) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3359063))) (node (node (node (lf 1335443) (lf 119858310889483) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 109963377180726) (lf 11476983971) (lf 11476983971)) (node (lf 118210990497987) (lf 90169349013516) (lf 118210990497987) (lf 118210990497987)) (lf 909417)) (node (node (lf 13758734477) (lf 963875882433953856) (lf 13758734477) (lf 13758734477)) (node (lf 846771849111306380) (lf 1116998269160849472) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6376005711) (lf 7010510428015306260502) (lf 6376005711) (lf 6376005711)) (lf 1720444884563509310)) (node (node (lf 10268876947) (lf 16643981319) (lf 10268876947) (lf 10268876947)) (node (lf 12819292339) (lf 1103503963892465676) (lf 12819292339) (lf 12819292339)) (node (lf 47834326425623) (lf 122056797306916) (lf 47834326425623) (lf 47834326425623)) (lf 3195179)) (node (node (lf 12684894363) (lf 13423181896) (lf 12684894363) (lf 12684894363)) (node (lf 864796144299327662) (lf 7231790284410349322248) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123709957996704) (lf 122059347443786) (lf 123709957996704) (lf 123709957996704)) (lf 3539297))) (node (node (node (lf 10000375941) (lf 963869285364187188) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 126456051843126) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 7305766414088694906892) (lf 57729796874311) (lf 57729796874311)) (lf 2023669)) (node (node (lf 1695903) (lf 13422911560) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 116561923784788) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 114359276273686) (lf 16040845519) (lf 16040845519)) (lf 3383707)) (node (node (lf 30238650343447) (lf 98966247473176) (lf 30238650343447) (lf 30238650343447)) (node (lf 2039989) (lf 1103509462390210586) (lf 2039989) (lf 2039989)) (node (lf 1558297154224275530) (lf 107763548586026) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359035)) (node (node (lf 4228128799) (lf 918834391621746740) (lf 4228128799) (lf 4228128799)) (node (lf 12953559201) (lf 87970057289736) (lf 12953559201) (lf 12953559201)) (lf 61029808365607) (lf 3416479))) (node (node (node (lf 1122313) (lf 112162400952374) (lf 1122313) (lf 1122313)) (node (lf 11879637157) (lf 13691732026) (lf 11879637157) (lf 11879637157)) (node (lf 114912455598217) (lf 114358605185036) (lf 114912455598217) (lf 114912455598217)) (lf 8121147495)) (node (node (lf 11879456909) (lf 14228185172) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 119861129461846) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322190992) (lf 108861986488346) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326223)) (node (node (lf 13745439023113) (lf 963882480644571160) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911211163) (lf 1103503965637296166) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909938767) (lf 7674737351848366751806) (lf 52232909938767) (lf 52232909938767)) (lf 3227975)) (node (node (lf 14966579351) (lf 7896161325630509187124) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 7674728314962298044424) (lf 14161600707) (lf 14161600707)) (lf 131407143297191) (lf 810731504870522904)))) (node (node (node (node (lf 1106053) (lf 100067101294603) (lf 1106053) (lf 1106053)) (node (lf 123705863905425) (lf 837769594705231926) (lf 123705863905425) (lf 123705863905425)) (node (lf 954875284611965060) (lf 7010438364923710062604) (lf 954875284611965060) (lf 954875284611965060)) (lf 15973761226)) (node (node (lf 1663115) (lf 954865384644313146) (lf 1663115) (lf 1663115)) (node (lf 102816082649251) (lf 116561118134336) (lf 102816082649251) (lf 102816082649251)) (node (lf 8043708269824413548682) (lf 104463537258516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 25233924200)) (node (node (lf 14161207443) (lf 14630871130) (lf 14161207443) (lf 14161207443)) (node (lf 12148170917) (lf 1103464381204840456) (lf 12148170917) (lf 12148170917)) (node (lf 1744981) (lf 114359947362336) (lf 1744981) (lf 1744981)) (lf 3277089)) (node (node (lf 85232590957989897410068490) (lf 98967590256692) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956063) (lf 16443326538) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 8560226106682844512324) (lf 1843297) (lf 1843297)) (lf 3391835))) (node (node (node (lf 872488965) (lf 1409035) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 112162400878646) (lf 15235113123) (lf 15235113123)) (node (lf 127008023060679) (lf 8191102043237306908684) (lf 127008023060679) (lf 127008023060679)) (lf 7449944113)) (node (node (lf 1187979) (lf 1008911876090232843) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 8265105225299742343240) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 96767089967126) (lf 6375989319) (lf 6375989319)) (lf 17248821441)) (node (node (lf 10268876933) (lf 1106046) (lf 10268876933) (lf 10268876933)) (node (lf 16577388695) (lf 1103469879568367636) (lf 16577388695) (lf 16577388695)) (node (lf 12618104419007622332438) (lf 8560145025396877279270) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3211569)) (node (node (lf 10805747853) (lf 14228488276) (lf 10805747853) (lf 10805747853)) (node (lf 860289795624386718) (lf 7231799291609604079624) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1859683) (lf 130855843250256) (lf 1859683) (lf 1859683)) (lf 3391859))) (node (node (node (lf 13221666949) (lf 12080701492) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 1116992771602710582) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 8560145011103226118156) (lf 44535120437257) (lf 44535120437257)) (lf 2023651)) (node (node (lf 1140957193) (lf 117661435486294) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 14631403610) (lf 16040452263) (lf 16040452263)) (node (lf 53331750363153) (lf 130851950936086) (lf 53331750363153) (lf 53331750363153)) (lf 3260681)) (node (node (lf 84023517438318590189256710) (lf 100065759117336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711688345) (lf 1103503965234642976) (lf 16711688345) (lf 16711688345)) (node (lf 12765570287405265141786) (lf 104465416306736) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522875)) (node (node (lf 6375596059) (lf 819754096684089396) (lf 6375596059) (lf 6375596059)) (node (lf 141300197630113) (lf 91268592222216) (lf 141300197630113) (lf 141300197630113)) (lf 108203214782563847118798918) (lf 3441023))) (node (node (node (lf 9740205138888510980100) (lf 963870384875814966) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1908903) (lf 117660227125306) (lf 1908903) (lf 1908903)) (node (lf 936859236700815496) (lf 130851279847436) (lf 936859236700815496) (lf 936859236700815496)) (lf 8523800663)) (node (node (lf 11879587985) (lf 1117009264881107028) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 14362329174) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 127553684439066) (lf 5839167571) (lf 5839167571)) (lf 3211543)) (node (node (lf 1261021641035644936) (lf 117657945423896) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 855787295844155546) (lf 1103489672657010736) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825364418591) (lf 8781541996272953114686) (lf 69825364418591) (lf 69825364418591)) (lf 3408201)) (node (node (lf 35736342749209) (lf 963869284760207412) (lf 35736342749209) (lf 35736342749209)) (node (lf 8338874188302428700867) (lf 7674737322161552801800) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076843046387410583718) (lf 864774700399067160)))) (node (node (node (node (lf 1597573) (lf 105564659515403) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 7896071254737473241142) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 6272586616372495335436) (lf 56630151028807) (lf 56630151028807)) (lf 130857051963562)) (node (node (lf 1206973497100812292) (lf 1008908580172857402) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 6862972516324592599178) (lf 8265123235300205346880) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 8191291198819703324692) (lf 114912724033677) (lf 114912724033677)) (lf 1153058410315284712)) (node (node (lf 1220629) (lf 119855223881739) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1103490769484300296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 186922681532436) (lf 130852622024736) (lf 186922681532436) (lf 186922681532436)) (lf 3227941)) (node (node (lf 12550627475) (lf 963870387358842934) (lf 12550627475) (lf 12550627475)) (node (lf 96111964126363120197550110) (lf 16443490398) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457250336) (lf 114362497499206) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3277151))) (node (node (node (lf 1409392645) (lf 819754097288069172) (lf 1409392645) (lf 1409392645)) (node (lf 160531180961796) (lf 954863185017077814) (lf 160531180961796) (lf 160531180961796)) (node (lf 8486430125394151096454) (lf 7305676342096147333132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 663601)) (node (node (lf 1695889) (lf 1116998269764829248) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 119860189937736) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 8781505945485701529622) (lf 14027448519) (lf 14027448519)) (lf 3195139)) (node (node (lf 12147925125) (lf 136348502573176) (lf 12147925125) (lf 12147925125)) (node (lf 1581239) (lf 1103469879702585366) (lf 1581239) (lf 1581239)) (node (lf 1108007568553951430) (lf 8191246172719034187814) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3391797)) (node (node (lf 87971266199692) (lf 14631141466) (lf 87971266199692) (lf 87971266199692)) (node (lf 175926223028256) (lf 7231817306008113594376) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 8781695136252470034526) (lf 15504007363) (lf 15504007363)) (lf 3375481))) (node (node (node (lf 73735) (lf 1116991672695062580) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 7896071256936496496698) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532530700077023240) (lf 8191246158425383026700) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 1859763)) (node (node (lf 2214731785) (lf 1671303) (lf 2214731785) (lf 2214731785)) (node (lf 1369129474381430800) (lf 1671294) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123709085573321) (lf 7674611231267590848538) (lf 123709085573321) (lf 123709085573321)) (lf 3244301)) (node (node (lf 118209782210711) (lf 102264782405656) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576050203) (lf 16443015204) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244874) (lf 114361021104176) (lf 122060489244874) (lf 122060489244874)) (lf 3375425)) (node (node (lf 10805829787) (lf 918839889179967540) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 96766150443016) (lf 5033746499) (lf 5033746499)) (lf 131407277777095) (lf 100064618266635))) (node (node (node (lf 10268844169) (lf 1008906381149601846) (lf 10268844169) (lf 10268844169)) (node (lf 1450121) (lf 1008908579568877626) (lf 1450121) (lf 1450121)) (node (lf 1044949476249731208) (lf 7231799298206673846292) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7986667575)) (node (node (lf 1204243) (lf 981902372551442443) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 126458467762266) (lf 12148170899) (lf 12148170899)) (node (lf 5839151123) (lf 7010510433512864399392) (lf 5839151123) (lf 5839151123)) (lf 3326231)) (node (node (lf 84122774184073) (lf 123155503644696) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685107373) (lf 1103509463866605616) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195727) (lf 8781587032269226901566) (lf 123710025195727) (lf 123710025195727)) (lf 3342667)) (node (node (lf 10625756950164884619280) (lf 126455917625396) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 112713432342723) (lf 7674755336560062316552) (lf 112713432342723) (lf 112713432342723)) (lf 8121032807) (lf 954846692946640920))))) (node (node (node (node (node (lf 155653) (lf 1008889885857349643) (lf 155653) (lf 155653)) (node (lf 123705863954585) (lf 918836590779252790) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111478853765) (lf 8560226073697495678984) (lf 117111478853765) (lf 117111478853765)) (lf 16712016103)) (node (node (lf 106507) (lf 1116992772206690358) (lf 106507) (lf 106507)) (node (lf 10994520702000933650442) (lf 1116994970625966138) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893214411) (lf 7305631310497920057364) (lf 13893214411) (lf 13893214411)) (lf 16577781943)) (node (node (lf 5570224147) (lf 1035945571099918422) (lf 5570224147) (lf 5570224147)) (node (lf 12550824083) (lf 15033417824) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 7305766425083811184672) (lf 14295916691) (lf 14295916691)) (lf 3162395)) (node (node (lf 10805780629) (lf 1035911485635477528) (lf 10805780629) (lf 10805780629)) (node (lf 1548469) (lf 1103490773510832196) (lf 1548469) (lf 1548469)) (node (lf 122610245099679) (lf 7674737355146901635140) (lf 122610245099679) (lf 122610245099679)) (lf 3424597))) (node (node (node (lf 1204363) (lf 117659288002646) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 864791192469504054) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 7010483400919983849484) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16040911055)) (node (node (lf 11610988677) (lf 102263037575179) (lf 11610988677) (lf 11610988677)) (node (lf 846773498580123812) (lf 136352327729216) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1695823) (lf 84672461881366) (lf 1695823) (lf 1695823)) (lf 69826438225983)) (node (node (lf 46732801122309) (lf 15435874311) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512784544503578662) (lf 1103478675124649996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 134154714382484) (lf 107763145932836) (lf 134154714382484) (lf 134154714382484)) (lf 3260711)) (node (node (lf 8043618172539877081226) (lf 102266125140026) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911309487) (lf 1103512766159634536) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345490593) (lf 8560289158177139441734) (lf 141302345490593) (lf 141302345490593)) (lf 3440993))) (node (node (node (lf 9463472261) (lf 864790088797028363) (lf 9463472261) (lf 9463472261)) (node (lf 12148121765) (lf 119858981978166) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453701) (lf 8781415867995595816972) (lf 44535120453701) (lf 44535120453701)) (lf 811059)) (node (node (lf 1433735) (lf 963880280480464968) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 136352864600136) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 108861718052886) (lf 16040714443) (lf 16040714443)) (lf 3449251)) (node (node (lf 1237015) (lf 11543969816) (lf 1237015) (lf 1237015)) (node (lf 16711606425) (lf 16442900502) (lf 16711606425) (lf 16711606425)) (node (lf 9076798001593970114710) (lf 8781650069469870669862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408183)) (node (node (lf 1302559) (lf 136350985601144) (lf 1302559) (lf 1302559)) (node (lf 12953575585) (lf 7231844327605877866504) (lf 12953575585) (lf 12953575585)) (lf 61029942616135) (lf 3539321))) (node (node (node (lf 1237127) (lf 864791193073483830) (lf 1237127) (lf 1237127)) (node (lf 15503646887) (lf 918844287629197370) (lf 15503646887) (lf 15503646887)) (node (lf 128107132035271) (lf 8191264172823892541452) (lf 128107132035271) (lf 128107132035271)) (lf 2007221)) (node (node (lf 5436219409) (lf 963886877550231636) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 136353669906516) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229322191048) (lf 104463939911706) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3244303)) (node (node (lf 7896026205551422750854) (lf 864774699795087384) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11584834533905444192282) (lf 1103486373450989606) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332690034775) (lf 7674728344649111994430) (lf 53332690034775) (lf 53332690034775)) (lf 3547567)) (node (node (lf 12819095707) (lf 963882482523619380) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 8560145008904202862600) (lf 14161584323) (lf 14161584323)) (lf 131407143526567) (lf 9060728843)))) (node (node (node (node (lf 548883) (lf 83571944439832) (lf 548883) (lf 548883)) (node (lf 12953329809) (lf 102266795671606) (lf 12953329809) (lf 12953329809)) (node (lf 918844288368394372) (lf 8560289124092278980616) (lf 918844288368394372) (lf 918844288368394372)) (lf 16040878251)) (node (node (lf 1155211) (lf 864793387331960843) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 900825487046672448) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198019) (lf 8191120062033862934548) (lf 13893198019) (lf 13893198019)) (lf 206716307161192)) (node (node (lf 14161191059) (lf 1008926169741606919) (lf 14161191059) (lf 14161191059)) (node (lf 169328347856916) (lf 1117019159881777254) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698569923) (lf 107762877497376) (lf 14698569923) (lf 14698569923)) (lf 3293467)) (node (node (lf 1269787) (lf 963869287847215156) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 16443293766) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708908190) (lf 8560199085085080240196) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424599))) (node (node (node (lf 1597587) (lf 119858311290970) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 9150485880549023481910) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 6272640659568023879692) (lf 127007083520195) (lf 127007083520195)) (lf 909393)) (node (node (lf 7527046280383705464964) (lf 963875879145439243) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 846773498580074636) (lf 13691846728) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449747535) (lf 91269531746326) (lf 7449747535) (lf 7449747535)) (lf 1720444884026638398)) (node (node (lf 12147925139) (lf 16644104312) (lf 12147925139) (lf 12147925139)) (node (lf 12282388631) (lf 1103509461450686476) (lf 12282388631) (lf 12282388631)) (node (lf 52232641372183) (lf 127554355527716) (lf 52232641372183) (lf 52232641372183)) (lf 3244331)) (node (node (lf 10403094669) (lf 1117002670294368328) (lf 10403094669) (lf 10403094669)) (node (lf 864796144299327646) (lf 7305577260705321746440) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 140752589668512) (lf 127556905664586) (lf 140752589668512) (lf 140752589668512)) (lf 3424615))) (node (node (node (lf 11074117765) (lf 963869282075574283) (lf 11074117765) (lf 11074117765)) (node (lf 810742502000967812) (lf 136351656640566) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453641) (lf 7674701295563557027852) (lf 44535120453641) (lf 44535120453641)) (lf 2007267)) (node (node (lf 1695919) (lf 1117002667811340360) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 1008923977966157910) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 8191291199919214952470) (lf 1712209) (lf 1712209)) (lf 3178761)) (node (node (lf 47832447000599) (lf 8486313005409049673752) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711590041) (lf 1103473178908606496) (lf 16711590041) (lf 16711590041)) (node (lf 1558297154224275482) (lf 108863060230186) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391803)) (node (node (lf 6375612447) (lf 7822239241346715402292) (lf 6375612447) (lf 6375612447)) (node (lf 12953460897) (lf 8191075019440519381000) (lf 12953460897) (lf 12953460897)) (lf 56631493189671) (lf 3359103))) (node (node (node (lf 40133852209157) (lf 954863185621057590) (lf 40133852209157) (lf 40133852209157)) (node (lf 1368229) (lf 112162669314106) (lf 1368229) (lf 1368229)) (node (lf 128106595131529) (lf 8191291194421656813580) (lf 128106595131529) (lf 128106595131529)) (lf 8121147479)) (node (node (lf 14026940557) (lf 14227767307) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 123159664394326) (lf 1466419) (lf 1466419)) (node (lf 1008921229322158224) (lf 114359544709146) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3195157)) (node (node (lf 18143619768329) (lf 1008918476918358040) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816351084699) (lf 1103509463195516966) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451415) (lf 108864402407486) (lf 69825364451415) (lf 69825364451415)) (lf 3260743)) (node (node (lf 14966841503) (lf 116560312827956) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 107761266884616) (lf 15235342531) (lf 15235342531)) (lf 9076870068535266394310) (lf 819738704125280280)))) (node (node (node (node (lf 1138821) (lf 100067101990966) (lf 1138821) (lf 1138821)) (node (lf 123708011454617) (lf 7379562420672666271798) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 7453160222693544607756) (lf 1630279) (lf 1630279)) (lf 15973761194)) (node (node (lf 1155085) (lf 963872583899070522) (lf 1155085) (lf 1155085)) (node (lf 11745452195) (lf 954868682575216704) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082885) (lf 107762072190996) (lf 114912724082885) (lf 114912724082885)) (lf 17249018103)) (node (node (lf 12013756563) (lf 1035947770123173978) (lf 12013756563) (lf 12013756563)) (node (lf 12148170901) (lf 1103472077786349576) (lf 12148170901) (lf 12148170901)) (node (lf 186922681647172) (lf 8191291205416773091360) (lf 186922681647172) (lf 186922681647172)) (lf 3326241)) (node (node (lf 10671579283) (lf 837769597792239670) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705591) (lf 1103503968053215306) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332689952801) (lf 122058944790596) (lf 53332689952801) (lf 53332689952801)) (lf 3440987))) (node (node (node (lf 1409359877) (lf 1409163) (lf 1409359877) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 7896161326730020814902) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 8560036924712169029644) (lf 127008023044291) (lf 127008023044291)) (lf 7449747505)) (node (node (lf 1187975) (lf 12885426183) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 117661166649416) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 7305766419586253045782) (lf 7449731143) (lf 7449731143)) (lf 141303889002688)) (node (node (lf 12147957909) (lf 1032203) (lf 12147957909) (lf 12147957909)) (node (lf 9076653868811560468630) (lf 1103489670777962516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631495) (lf 8781505954281794551846) (lf 122609976631495) (lf 122609976631495)) (lf 3244337)) (node (node (lf 12684894357) (lf 116559776301140) (lf 12684894357) (lf 12684894357)) (node (lf 1581121) (lf 7305586267904576503816) (lf 1581121) (lf 1581121)) (node (lf 6913024067) (lf 8560289163674697580624) (lf 6913024067) (lf 6913024067)) (lf 3424627))) (node (node (node (lf 13221798021) (lf 12080021515) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 7379562422871689527354) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259970569) (lf 107761535320076) (lf 57729259970569) (lf 57729259970569)) (lf 2023635)) (node (node (lf 2214731789) (lf 117661435084811) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 15034056800) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502259728) (lf 8560289131788860375062) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3293449)) (node (node (lf 84023517546408279781031942) (lf 8486322012608304431128) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2039961) (lf 1103473179177041956) (lf 2039961) (lf 2039961)) (node (lf 122610245066907) (lf 8560145030894435418160) (lf 122610245066907) (lf 122610245066907)) (lf 3277119)) (node (node (lf 4228112407) (lf 7084387492795500675124) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595480224) (lf 8191102041038283653128) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 108203214782563847118798886) (lf 3506559))) (node (node (node (lf 9740205143287027277830) (lf 963870381587218443) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1450149) (lf 963872583295090746) (lf 1450149) (lf 1450149)) (node (lf 8560226109437932765320) (lf 8560289126291302236172) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8523800631)) (node (node (lf 14027071633) (lf 116557293273172) (lf 14027071633) (lf 14027071633)) (node (lf 3959840803) (lf 1035945570495938646) (lf 3959840803) (lf 3959840803)) (node (lf 6107603027) (lf 8781650062872800903194) (lf 6107603027) (lf 6107603027)) (lf 3227927)) (node (node (lf 1261025489527685128) (lf 963853891597418520) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 846779546229620890) (lf 1103490772168654896) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 105784551419033653416149022) (lf 111063425695806) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3539273)) (node (node (lf 35736342700049) (lf 119858847760436) (lf 35736342700049) (lf 35736342700049)) (node (lf 1613893) (lf 108860778528776) (lf 1613893) (lf 1613893)) (lf 9076870068535266164902) (lf 864774695634010123)))) (node (node (node (node (lf 1138823) (lf 13691617291) (lf 1138823) (lf 1138823)) (node (lf 6644080675) (lf 8265006136212335362102) (lf 6644080675) (lf 6644080675)) (node (lf 56630687899719) (lf 7010456379322219577356) (lf 56630687899719) (lf 56630687899719)) (lf 1957999)) (node (node (lf 147335430619140) (lf 12482723851) (lf 147335430619140) (lf 147335430619140)) (node (lf 97318390292645) (lf 119859653066816) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362968260804) (lf 122055723565076) (lf 114362968260804) (lf 114362968260804)) (lf 2105589)) (node (node (lf 29138736029715) (lf 15033491552) (lf 29138736029715) (lf 29138736029715)) (node (lf 1499191) (lf 16442785800) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 91270471270436) (lf 117112149942421) (lf 117112149942421)) (lf 3309861)) (node (node (lf 14698111123) (lf 12215222326) (lf 14698111123) (lf 14698111123)) (node (lf 96114251522628260181950494) (lf 16443572328) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457250336) (lf 8560226107782356140102) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 819754091852234763) (lf 2483134469) (lf 2483134469)) (node (lf 1315079680977813508) (lf 117659958689846) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 8486466154191170060422) (lf 7453250294686092181516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7047094321)) (node (node (lf 1302667) (lf 105562176995392) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 981894678385999944) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 7305793441184017317910) (lf 14966989007) (lf 14966989007)) (lf 3227907)) (node (node (lf 14295408773) (lf 819749700382408728) (lf 14295408773) (lf 14295408773)) (node (lf 12953510041) (lf 1103473178237517846) (lf 12953510041) (lf 12953510041)) (node (lf 999917328870719638) (lf 114360350015526) (lf 999917328870719638) (lf 999917328870719638)) (lf 3424565)) (node (node (lf 103364831690900) (lf 15033794656) (lf 103364831690900) (lf 103364831690900)) (node (lf 1441187619047604256) (lf 7674539163777948139528) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 15504007331) (lf 3408249))) (node (node (node (lf 188423) (lf 98965107228724) (lf 188423) (lf 188423)) (node (lf 11745419427) (lf 8265006138411358617658) (lf 11745419427) (lf 11745419427)) (node (lf 12101532530700077006856) (lf 8560181039900245147660) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 1728691)) (node (node (lf 3288473609) (lf 1671179) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 117661971955796) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556937) (lf 93468823470106) (lf 123709085556937) (lf 123709085556937)) (lf 3260685)) (node (node (lf 6715326495144419672198) (lf 837753102030815256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1414164371814629418) (lf 1103503965503078436) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122060489244826) (lf 122057602613296) (lf 122060489244826) (lf 122060489244826)) (lf 3408193)) (node (node (lf 10805829783) (lf 105565196386356) (lf 10805829783) (lf 10805829783)) (node (lf 5570617411) (lf 7231979435594699227144) (lf 5570617411) (lf 5570617411)) (lf 131407277777063) (lf 105562176487435))) (node (node (node (lf 13490069641) (lf 1008906378532012043) (lf 13490069641) (lf 13490069641)) (node (lf 1908913) (lf 126456320278586) (lf 1908913) (lf 1908913)) (node (lf 1663051) (lf 7305586274501646270484) (lf 1663051) (lf 1663051)) (lf 16712130791)) (node (node (lf 1543675923) (lf 1008923973335646294) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 136354072559706) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 91270202834976) (lf 6107586627) (lf 6107586627)) (lf 3408153)) (node (node (lf 10268893333) (lf 1008889887871205400) (lf 10268893333) (lf 10268893333)) (node (lf 1548475) (lf 1103512762401538096) (lf 1548475) (lf 1548475)) (node (lf 123710025195679) (lf 122058542137406) (lf 123710025195679) (lf 123710025195679)) (lf 3244369)) (node (node (lf 87046201075363972919787536) (lf 136351522422836) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111478853827) (lf 111059801817096) (lf 117111478853827) (lf 117111478853827)) (lf 7047274569) (lf 963853892201398296))))) (node (node (node (node (node (lf 286725) (lf 10201653272) (lf 286725) (lf 286725)) (node (lf 10805780625) (lf 7822257256844736544822) (lf 10805780625) (lf 10805780625)) (node (lf 117111747289221) (lf 122054918258696) (lf 117111747289221) (lf 117111747289221)) (lf 15638257865)) (node (node (lf 221195) (lf 100064618856502) (lf 221195) (lf 221195)) (node (lf 1342097980609806346) (lf 7896107289032050409536) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 120410282221763) (lf 87970862596116) (lf 120410282221763) (lf 120410282221763)) (lf 16577650871)) (node (node (lf 10134659219) (lf 1117010364392734806) (lf 10134659219) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 136354877866086) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698602707) (lf 7674701306558673305632) (lf 14698602707) (lf 14698602707)) (lf 3195163)) (node (node (lf 10268876937) (lf 819754099771097140) (lf 10268876937) (lf 10268876937)) (node (lf 1548461) (lf 16443277380) (lf 1548461) (lf 1548461)) (node (lf 1008928926708973774) (lf 108864805060676) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3490133))) (node (node (node (lf 1335435) (lf 117659287601163) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 7896107283534492270646) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 7453205258689818394636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040911023)) (node (node (lf 13758472325) (lf 112163071459339) (lf 13758472325) (lf 13758472325)) (node (lf 792728653582860428) (lf 12885934144) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 87970996813846) (lf 5436465227) (lf 5436465227)) (lf 1720444884563640414)) (node (node (lf 10182836929063844724740) (lf 15436144742) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437512784544503578646) (lf 1103490769752735756) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1761367) (lf 108862657576996) (lf 1761367) (lf 1761367)) (lf 3309863)) (node (node (lf 10805797013) (lf 12886310976) (lf 10805797013) (lf 10805797013)) (node (lf 105015911309471) (lf 7453115184498247565320) (lf 105015911309471) (lf 105015911309471)) (node (lf 141302345375905) (lf 8781650087062056714310) (lf 141302345375905) (lf 141302345375905)) (lf 3490145))) (node (node (node (lf 10000343173) (lf 900818890580885556) (lf 10000343173) (lf 10000343173)) (node (lf 11611185285) (lf 123157516910646) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 96766418878476) (lf 57729259987013) (lf 57729259987013)) (lf 679987)) (node (node (lf 1695879) (lf 981894678989979720) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 13422805064) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 8191246163922941165590) (lf 14966972615) (lf 14966972615)) (lf 3514795)) (node (node (lf 30238247673875) (lf 1116987275789402136) (lf 30238247673875) (lf 30238247673875)) (node (lf 1581237) (lf 1103503964563554326) (lf 1581237) (lf 1581237)) (node (lf 1794139) (lf 104465013653546) (lf 1794139) (lf 1794139)) (lf 3424567)) (node (node (lf 2214846491) (lf 6863008549512073887796) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744801) (lf 7305631303900850290696) (lf 141300197744801) (lf 141300197744801)) (lf 61029942616103) (lf 3187075))) (node (node (node (lf 1368199) (lf 864791188308672523) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 109963645616186) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455614601) (lf 8560199054298754662412) (lf 114912455614601) (lf 114912455614601)) (lf 2023543)) (node (node (lf 9731940489) (lf 981901276059746388) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 14228111444) (lf 106114751766673) (lf 106114751766673)) (node (lf 8265082710607389065360) (lf 7674728324857902694426) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3260687)) (node (node (lf 1253401) (lf 918844285347495960) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 1103490771497566246) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701915) (lf 107764890763326) (lf 69825498701915) (lf 69825498701915)) (lf 3195205)) (node (node (lf 14966579355) (lf 13691682868) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 7305793433487435923464) (lf 15235326147) (lf 15235326147)) (lf 135805726941383) (lf 94568201642008)))) (node (node (node (node (lf 548899) (lf 98967589650443) (lf 548899) (lf 548899)) (node (lf 15100813457) (lf 8486340043499488362550) (lf 15100813457) (lf 15100813457)) (node (lf 954873085387358340) (lf 8781695088973470040072) (lf 954873085387358340) (lf 954873085387358340)) (lf 16040681643)) (node (node (lf 1269899) (lf 900822189115768890) (lf 1269899) (lf 1269899)) (node (lf 11611234467) (lf 13691781184) (lf 11611234467) (lf 11611234467)) (node (lf 14698537163) (lf 96766955749396) (lf 14698537163) (lf 14698537163)) (lf 206716307161192)) (node (node (lf 10403111059) (lf 1008926169741606923) (lf 10403111059) (lf 10403111059)) (node (lf 1387137825643986964) (lf 1103458883646619656) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569875) (lf 108862389141536) (lf 14698569875) (lf 14698569875)) (lf 3178785)) (node (node (lf 10404224882845061103626) (lf 12081004596) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823350956087) (lf 1103503967784779846) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008928926440472734) (lf 114362363281476) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3490135))) (node (node (node (lf 1597603) (lf 123156845821963) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 900819989488533558) (lf 15235080355) (lf 15235080355)) (node (lf 118211393167559) (lf 7305658327697637818380) (lf 118211393167559) (lf 118211393167559)) (lf 909361)) (node (node (lf 647215) (lf 981890280943468608) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 116561655005256) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 8191102048734865047574) (lf 5302214727) (lf 5302214727)) (lf 17249018081)) (node (node (lf 14295408787) (lf 16643981323) (lf 14295408787) (lf 14295408787)) (node (lf 12819292311) (lf 1103512759985618956) (lf 12819292311) (lf 12819292311)) (node (lf 12618104422856248672326) (lf 7305766428382346068006) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3260715)) (node (node (lf 12684845205) (lf 1671340) (lf 12684845205) (lf 12684845205)) (node (lf 864796144299262110) (lf 7674512142180183867400) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1153045214564843680) (lf 122059750096976) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 981883680853491723) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 12214845494) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 104463000387596) (lf 57729259986953) (lf 57729259986953)) (lf 2007251)) (node (node (lf 7600842271574581133446) (lf 1117002668079775816) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 14362968150) (lf 16040452267) (lf 16040452267)) (node (lf 5436465225) (lf 122055857782806) (lf 5436465225) (lf 5436465225)) (lf 3211529)) (node (node (lf 47832447049751) (lf 6863008534118911098904) (lf 47832447049751) (lf 47832447049751)) (node (lf 1581209) (lf 1103486373048336416) (lf 1581209) (lf 1581209)) (node (lf 1558297154224209946) (lf 114360618450986) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3440955)) (node (node (lf 2080595991) (lf 100067638165556) (lf 2080595991) (lf 2080595991)) (node (lf 17248559281) (lf 90169080578056) (lf 17248559281) (lf 17248559281)) (lf 61029808136231) (lf 3383707))) (node (node (node (lf 9739988966106397196292) (lf 954863182198259723) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450151) (lf 116560715481146) (lf 1450151) (lf 1450151)) (node (lf 128107132035209) (lf 122055186694156) (lf 128107132035209) (lf 128107132035209)) (lf 8121147447)) (node (node (lf 10805715081) (lf 14228217940) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 126458199326806) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229187940496) (lf 8191291202118238208026) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3227925)) (node (node (lf 18143619751945) (lf 13691453464) (lf 18143619751945) (lf 18143619751945)) (node (lf 855787295844221098) (lf 16443064362) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825364451407) (lf 8191246185913173721150) (lf 69825364451407) (lf 69825364451407)) (lf 3293511)) (node (node (lf 8191210140627843104918) (lf 954862085505450036) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161633475) (lf 8191237149027105013768) (lf 14161633475) (lf 14161633475)) (lf 9076870068535266394278) (lf 837753102634795032)))) (node (node (node (node (lf 1204357) (lf 102266124582923) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624741008) (lf 918839889314185270) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 56629748359235) (lf 82472767504396) (lf 56629748359235) (lf 56629748359235)) (lf 15973564586)) (node (node (lf 1206973497100812292) (lf 963872580610506763) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12550791339) (lf 117660629778496) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082829) (lf 108861583835156) (lf 114912724082829) (lf 114912724082829)) (lf 16712130793)) (node (node (lf 14161240211) (lf 1117012563415990362) (lf 14161240211) (lf 14161240211)) (node (lf 12685058197) (lf 1103473177297993736) (lf 12685058197) (lf 12685058197)) (node (lf 186922681647124) (lf 122056528871456) (lf 186922681647124) (lf 186922681647124)) (lf 3178789)) (node (node (lf 12550660251) (lf 864791195556511798) (lf 12550660251) (lf 12550660251)) (node (lf 69823216672815) (lf 16443375696) (lf 69823216672815) (lf 69823216672815)) (node (lf 193520556818512) (lf 127556503011396) (lf 193520556818512) (lf 193520556818512)) (lf 3490139))) (node (node (node (lf 2483101701) (lf 136350985707640) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 116560447045686) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 8781397853597086302220) (lf 127008023109831) (lf 127008023109831)) (lf 860241)) (node (node (lf 1302673) (lf 12886007872) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 963880279876485192) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 104463671476246) (lf 7449862223) (lf 7449862223)) (lf 3162371)) (node (node (lf 14295441557) (lf 1117019160485757030) (lf 14295441557) (lf 14295441557)) (node (lf 1499317) (lf 1103490770289606676) (lf 1499317) (lf 1499317)) (node (lf 135804653068487) (lf 107763280150566) (lf 135804653068487) (lf 135804653068487)) (lf 3309873)) (node (node (lf 12684894349) (lf 14362706006) (lf 12684894349) (lf 12684894349)) (node (lf 35738356162593) (lf 7674521149379438624776) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913024035) (lf 127558247841886) (lf 6913024035) (lf 6913024035)) (lf 3539315))) (node (node (node (lf 7231862348606289805445) (lf 12080734260) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 918839889582620730) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 7453376395475658784780) (lf 57729796874249) (lf 57729796874249)) (lf 2023603)) (node (node (lf 3288473613) (lf 119860458373131) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 15436709990) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 8781695096670051434518) (lf 114912858317001) (lf 114912858317001)) (lf 3178765)) (node (node (lf 118208171548823) (lf 819738703521300504) (lf 118208171548823) (lf 118208171548823)) (node (lf 1116998272919437464) (lf 1103478676735262756) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 122610245001371) (lf 107763951239216) (lf 122610245001371) (lf 122610245001371)) (lf 3309887)) (node (node (lf 6375596055) (lf 102266661453876) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 8781397851398063046664) (lf 4765294659) (lf 4765294659)) (lf 131407277777123) (lf 3539327))) (node (node (node (lf 110511187370117) (lf 981884783385329718) (lf 110511187370117) (lf 110511187370117)) (node (lf 1351817) (lf 119859250413626) (lf 1351817) (lf 1351817)) (node (lf 1044945627757707400) (lf 8781650055176219508748) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7986798679)) (node (node (lf 14027202705) (lf 116556688949259) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 123159932829786) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 7010501426313609642016) (lf 6107619411) (lf 6107619411)) (lf 3277079)) (node (node (lf 1261025489527668744) (lf 8265123213309972791320) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12953559227) (lf 16443113520) (lf 12953559227) (lf 12953559227)) (node (lf 105785658228184424395685918) (lf 114361960628286) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3162443)) (node (node (lf 53330676293657) (lf 123157382692916) (lf 53330676293657) (lf 53330676293657)) (node (lf 46734143692867) (lf 8560181037701221892104) (lf 46734143692867) (lf 46734143692867)) (lf 9076870067985174806694) (lf 900803497418096664)))) (node (node (node (node (lf 1204359) (lf 116559776374868) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 105565330604086) (lf 2886000675) (lf 2886000675)) (node (lf 56630687883331) (lf 7453178237092054122508) (lf 56630687883331) (lf 56630687883331)) (lf 8523735143)) (node (node (lf 11611021453) (lf 1035930177937129530) (lf 11611021453) (lf 11611021453)) (node (lf 103915728511147) (lf 123158187999296) (lf 103915728511147) (lf 103915728511147)) (node (lf 114362968260748) (lf 127553281785876) (lf 114362968260748) (lf 114362968260748)) (lf 2105533)) (node (node (lf 46732801122323) (lf 1117015861950873696) (lf 46732801122323) (lf 46732801122323)) (node (lf 30239992635415) (lf 1103503963624030216) (lf 30239992635415) (lf 30239992635415)) (node (lf 134154714497220) (lf 96768029491236) (lf 134154714497220) (lf 134154714497220)) (lf 3162407)) (node (node (lf 14698373275) (lf 100067101884470) (lf 14698373275) (lf 14698373275)) (node (lf 106115691405495) (lf 16443621486) (lf 106115691405495) (lf 106115691405495)) (node (lf 193520556703776) (lf 122059079008326) (lf 193520556703776) (lf 193520556703776)) (lf 3342687))) (node (node (node (lf 2483200005) (lf 837768495797583924) (lf 2483200005) (lf 2483200005)) (node (lf 11611185315) (lf 8486466144289054965814) (lf 11611185315) (lf 11611185315)) (node (lf 8486466157489772093574) (lf 93467883945996) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 974947)) (node (node (lf 1433739) (lf 105561572507659) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 123158724870216) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 7674728322658879438870) (lf 16040730831) (lf 16040730831)) (lf 3260675)) (node (node (lf 14295670933) (lf 864785696656195608) (lf 14295670933) (lf 14295670933)) (node (lf 16711688375) (lf 1103486372377247766) (lf 16711688375) (lf 16711688375)) (node (lf 1108007568553951382) (lf 122056931524646) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3506485)) (node (node (lf 103364831690892) (lf 15436447846) (lf 103364831690892) (lf 103364831690892)) (node (lf 175926222913568) (lf 84671522357256) (lf 175926222913568) (lf 175926222913568)) (lf 1859779) (lf 3424633))) (node (node (node (lf 319495) (lf 98964502642699) (lf 319495) (lf 319495)) (node (lf 12282290339) (lf 105565599039546) (lf 12282290339) (lf 12282290339)) (node (lf 114912455614661) (lf 8781541968785162420236) (lf 114912455614661) (lf 114912455614661)) (lf 1108019663920054450)) (node (node (lf 5435957257) (lf 136353133158520) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 963886876946251860) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724066449) (lf 8191120065332397817882) (lf 114912724066449) (lf 114912724066449)) (lf 3293453)) (node (node (lf 7895918115861830975622) (lf 7379562404179991855128) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1414164371814629402) (lf 1103509463061299236) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122060489179290) (lf 127555160834096) (lf 122060489179290) (lf 122060489179290)) (lf 3440961)) (node (node (lf 12819112095) (lf 8486367063997741006900) (lf 12819112095) (lf 12819112095)) (node (lf 6644359235) (lf 7305766411889671651336) (lf 6644359235) (lf 6644359235)) (lf 135805324288199) (lf 117656804573195))) (node (node (node (lf 13490135177) (lf 12214919222) (lf 13490135177) (lf 13490135177)) (node (lf 1908873) (lf 136351925076026) (lf 1908873) (lf 1908873)) (node (lf 12175256455500754599946) (lf 82473304375316) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712130775)) (node (node (lf 1812111379) (lf 1008923970718318603) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 14630764634) (lf 12282388643) (lf 12282388643)) (node (lf 14430150867) (lf 8191102054232423186464) (lf 14430150867) (lf 14430150867)) (lf 3424537)) (node (node (lf 10805780631) (lf 126454038577176) (lf 10805780631) (lf 10805780631)) (node (lf 12953559213) (lf 16443228222) (lf 12953559213) (lf 12953559213)) (node (lf 123710025162959) (lf 127556100358206) (lf 123710025162959) (lf 123710025162959)) (lf 3342673)) (node (node (lf 10805829785) (lf 12080627764) (lf 10805829785) (lf 10805829785)) (node (lf 117111747289283) (lf 8560199052099731406856) (lf 117111747289283) (lf 117111747289283)) (lf 66527500755017) (lf 981868290710913048))))) (node (node (node (node (node (lf 548869) (lf 1035911486239457304) (lf 548869) (lf 548869)) (node (lf 12953329817) (lf 7896044233139708969014) (lf 12953329817) (lf 12953329817)) (node (lf 954875284611965122) (lf 127552476479496) (lf 954875284611965122) (lf 954875284611965122)) (lf 16712016073)) (node (node (lf 352267) (lf 100064014286859) (lf 352267) (lf 352267)) (node (lf 102816082665643) (lf 109964048269376) (lf 102816082665643) (lf 102816082665643)) (node (lf 13758980291) (lf 7010510426915794632724) (lf 13758980291) (lf 13758980291)) (lf 1117028512710705334)) (node (node (lf 10403094675) (lf 117656804900950) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 15436071014) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 104464342564896) (lf 14430134467) (lf 14430134467)) (lf 3244315)) (node (node (lf 10805780617) (lf 837768498280611892) (lf 10805780617) (lf 10805780617)) (node (lf 1564735) (lf 1103509465208782916) (lf 1564735) (lf 1564735)) (node (lf 8265145767599913156766) (lf 8560181070686570725444) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3539285))) (node (node (node (lf 1597579) (lf 119858311258202) (lf 1597579) (lf 1597579)) (node (lf 15235063971) (lf 8043681236124437119030) (lf 15235063971) (lf 15235063971)) (node (lf 113812943986883) (lf 87970325725196) (lf 113812943986883) (lf 113812943986883)) (lf 131407076245678)) (node (node (lf 112711552835717) (lf 954868679756480523) (lf 112711552835717) (lf 112711552835717)) (node (lf 846773498580123788) (lf 1035933475868033088) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465223) (lf 90170020102166) (lf 5436465223) (lf 5436465223)) (lf 1720444884563640382)) (node (node (lf 10182981044251920580612) (lf 15435874315) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437512780695877238806) (lf 16442818572) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641470535) (lf 114360215797796) (lf 52232641470535) (lf 52232641470535)) (lf 3162411)) (node (node (lf 10805797005) (lf 105564660023360) (lf 10805797005) (lf 10805797005)) (node (lf 7084410014100092207262) (lf 76974940848136) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140752589668560) (lf 8560226109981379395658) (lf 140752589668560) (lf 140752589668560)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 112162266054667) (lf 13221568645) (lf 13221568645)) (node (lf 12148056197) (lf 1008906380545622070) (lf 12148056197) (lf 12148056197)) (node (lf 40136939708425) (lf 8191147079233580695564) (lf 40136939708425) (lf 40136939708425)) (lf 1666396739890462770)) (node (node (lf 1433759) (lf 13422878792) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 14228750420) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 111060741341206) (lf 16040714439) (lf 16040714439)) (lf 3547567)) (node (node (lf 47830433718291) (lf 94568201568280) (lf 47830433718291) (lf 47830433718291)) (node (lf 1482905) (lf 1103503964831989786) (lf 1482905) (lf 1482905)) (node (lf 52232909840411) (lf 8191210146121038413866) (lf 52232909840411) (lf 52232909840411)) (lf 3522871)) (node (node (lf 2214846487) (lf 7084369478396991160372) (lf 2214846487) (lf 2214846487)) (node (lf 12953559217) (lf 7674566185375712411656) (lf 12953559217) (lf 12953559217)) (lf 57731273252903) (lf 3219847))) (node (node (node (lf 1630343) (lf 900819990092513334) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 900822188511789114) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035269) (lf 8781559983183671934988) (lf 128107132035269) (lf 128107132035269)) (lf 8523817079)) (node (node (lf 10805715085) (lf 981901273039798283) (lf 10805715085) (lf 10805715085)) (node (lf 12953460881) (lf 8265123247394833252438) (lf 12953460881) (lf 12953460881)) (node (lf 941365585509941392) (lf 8560172040397571784730) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293455)) (node (node (lf 18143619768341) (lf 109961363914776) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276699) (lf 16443031590) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701911) (lf 8560172060188781084734) (lf 69825498701911) (lf 69825498701911)) (lf 3162439)) (node (node (lf 12819095703) (lf 112162266660916) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 7453367386077380771848) (lf 13624729795) (lf 13624729795)) (lf 135805726941351) (lf 94568200732683)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98967590363188) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 9150422830154240180278) (lf 15101075617) (lf 15101075617)) (node (lf 954875284410613892) (lf 6272568601973985820684) (lf 954875284410613892) (lf 954875284410613892)) (lf 15235375275)) (node (node (lf 1400971) (lf 112162668757003) (lf 1400971) (lf 1400971)) (node (lf 12550774955) (lf 112163071967296) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 7305766418486741418004) (lf 14698504387) (lf 14698504387)) (lf 25233924214)) (node (node (lf 12013723795) (lf 14630469643) (lf 12013723795) (lf 12013723795)) (node (lf 169328347742228) (lf 1103463281693196296) (lf 169328347742228) (lf 169328347742228)) (node (lf 8043744303020015894674) (lf 8191246169420499304480) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3244321)) (node (node (lf 10404368998033136959498) (lf 1035926881885274164) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956079) (lf 1103509465343000646) (lf 69823350956079) (lf 69823350956079)) (node (lf 1004422578034032798) (lf 8191291225207982391364) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 1409159) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 13691699254) (lf 12013887651) (lf 12013887651)) (node (lf 127007486189767) (lf 7453232280287582666764) (lf 127007486189767) (lf 127007486189767)) (lf 7449944145)) (node (node (lf 81605370723245044590002182) (lf 981890277923356683) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 8043744296414825070664) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 93468555034646) (lf 7449731147) (lf 7449731147)) (lf 17249018049)) (node (node (lf 117110136283283) (lf 16644137080) (lf 117110136283283) (lf 117110136283283)) (node (lf 16577454263) (lf 1103464382010146836) (lf 16577454263) (lf 16577454263)) (node (lf 12618104422856248672278) (lf 104464745218086) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309867)) (node (node (lf 12684845197) (lf 963886880033259604) (lf 12684845197) (lf 12684845197)) (node (lf 864796144030826654) (lf 81372987424776) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140752589553824) (lf 127557308317776) (lf 140752589553824) (lf 140752589553824)) (lf 3359091))) (node (node (node (lf 11074183301) (lf 12080021511) (lf 11074183301) (lf 11074183301)) (node (lf 56628540137507) (lf 1035927978309894198) (lf 56628540137507) (lf 56628540137507)) (node (lf 57729796874309) (lf 8191210129628363997196) (lf 57729796874309) (lf 57729796874309)) (lf 2007219)) (node (node (lf 1187857) (lf 109960223506504) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 117661435412566) (lf 12819226791) (lf 12819226791)) (node (lf 6510223433) (lf 127553416003606) (lf 6510223433) (lf 6510223433)) (lf 3227913)) (node (node (lf 84022336846697872777953286) (lf 7084369463003828371480) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 2040001) (lf 16442982432) (lf 2040001) (lf 2040001)) (node (lf 1558295504352788506) (lf 122057199960106) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506491)) (node (node (lf 4228112411) (lf 8486322028001467220020) (lf 4228112411) (lf 4228112411)) (node (lf 17248559265) (lf 7305658325498614562824) (lf 17248559265) (lf 17248559265)) (lf 65427854647335) (lf 3408255))) (node (node (node (lf 79791760533807327459983364) (lf 954863185889493046) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368201) (lf 954865384040333370) (lf 1368201) (lf 1368201)) (node (lf 1044949476249747652) (lf 127552744914956) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 8523800679)) (node (node (lf 14026940553) (lf 1035944471588290644) (lf 14026940553) (lf 14026940553)) (node (lf 3959857203) (lf 136353804124246) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 8560226083593100328986) (lf 1728595) (lf 1728595)) (lf 3162391)) (node (node (lf 1261025489527685140) (lf 8265105198911463276568) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 855787295844221082) (lf 1103503965905731626) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364418639) (lf 8560181067388035842110) (lf 69825364418639) (lf 69825364418639)) (lf 3342663)) (node (node (lf 1318945) (lf 117659824472116) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 8560172030501967134728) (lf 15235375299) (lf 15235375299)) (lf 8781695141208057757862) (lf 837753097467133963)))) (node (node (node (node (lf 1335429) (lf 102266125246522) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 7822284278442500816950) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 8781325796003048243212) (lf 47834058006599) (lf 47834058006599)) (lf 15168258218)) (node (node (lf 1206973497100812292) (lf 981886979388424203) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12550758563) (lf 963875881829974080) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 114359142055956) (lf 112713566560397) (lf 112713566560397)) (lf 17249018089)) (node (node (lf 7748434236364146507923) (lf 119855828156506) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148056213) (lf 1103489669972656136) (lf 12148056213) (lf 12148056213)) (node (lf 1531270608053633044) (lf 127554087092256) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195173)) (node (node (lf 14698143899) (lf 954863188104085558) (lf 14698143899) (lf 14698143899)) (node (lf 69823216672799) (lf 1103512764549021776) (lf 69823216672799) (lf 69823216672799)) (node (lf 193520556818464) (lf 8560289157077627813956) (lf 193520556818464) (lf 193520556818464)) (lf 3539291))) (node (node (node (lf 4630585349) (lf 11543756811) (lf 4630585349) (lf 4630585349)) (node (lf 1315079680977813508) (lf 8486457137089800208438) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 7896134315035445444742) (lf 7010528436916257636364) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 860209)) (node (node (lf 1433745) (lf 12885426187) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 8265123239698251857992) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 8560145016600784257046) (lf 14027448523) (lf 14027448523)) (lf 3187075)) (node (node (lf 117110136316053) (lf 126452897923174) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711606453) (lf 16442884116) (lf 16711606453) (lf 16711606453)) (node (lf 122609976533143) (lf 108862791794726) (lf 122609976533143) (lf 122609976533143)) (lf 3375413)) (node (node (lf 12684796045) (lf 117659287928918) (lf 12684796045) (lf 12684796045)) (node (lf 175926223028272) (lf 82472499068936) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892579) (lf 130857453863016) (lf 1892579) (lf 1892579)) (lf 3252619))) (node (node (node (lf 1105927) (lf 1035926879402246196) (lf 1105927) (lf 1105927)) (node (lf 10847144912193109417990) (lf 7822284280641524072506) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12101532530700077023300) (lf 108861046964236) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1859795)) (node (node (lf 5435957261) (lf 123158993305611) (lf 5435957261) (lf 5435957261)) (node (lf 4362477585) (lf 16644669560) (lf 4362477585) (lf 4362477585)) (node (lf 123709085573325) (lf 6272613645666841002010) (lf 123709085573325) (lf 123709085573325)) (lf 3195149)) (node (node (lf 118209782161559) (lf 7084387477402337886232) (lf 118209782161559) (lf 118209782161559)) (node (lf 1531963) (lf 1103489671851704356) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 108863462883376) (lf 120410684874907) (lf 120410684874907)) (lf 3350935)) (node (node (lf 6375858207) (lf 837768495193604148) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 93467615510536) (lf 5033730115) (lf 5033730115)) (lf 135805726957799) (lf 83571943604235))) (node (node (node (lf 13490004101) (lf 981884780365135883) (lf 13490004101) (lf 13490004101)) (node (lf 1908901) (lf 123157785346106) (lf 1908901) (lf 1908901)) (node (lf 1044949476249747592) (lf 8781695091172493295628) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7986798647)) (node (node (lf 7674638256168252833928) (lf 981902375571374166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170915) (lf 1008926171754922074) (lf 12148170915) (lf 12148170915)) (node (lf 5839151171) (lf 90170691190816) (lf 5839151171) (lf 5839151171)) (lf 3293463)) (node (node (lf 88520954929301) (lf 119856968712216) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685107381) (lf 1103503966308384816) (lf 12685107381) (lf 12685107381)) (node (lf 123710025195735) (lf 8560226103384309628990) (lf 123710025195735) (lf 123710025195735)) (lf 3195211)) (node (node (lf 10625612834976808763408) (lf 8486511179185817124916) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1459205866317692932) (lf 8781541966586139164680) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1908841) (lf 112160387686424)))) (node (node (node (node (lf 1335431) (lf 116559775957003) (lf 1335431) (lf 1335431)) (node (lf 3422871587) (lf 8486367065097252634678) (lf 3422871587) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 8191048000041778364428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8523735119)) (node (node (lf 13758505101) (lf 1116994971229945914) (lf 13758505101) (lf 13758505101)) (node (lf 97318390292621) (lf 1008911878103760960) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713499443340) (lf 8781695095570539806740) (lf 112713499443340) (lf 112713499443340)) (lf 2007229)) (node (node (lf 29138736029701) (lf 123154363039840) (lf 29138736029701) (lf 29138736029701)) (node (lf 34638307581975) (lf 1103509461182251016) (lf 34638307581975) (lf 34638307581975)) (node (lf 134154714497172) (lf 104464611000356) (lf 134154714497172) (lf 134154714497172)) (lf 3211559)) (node (node (lf 120409073901723) (lf 864793394579767354) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405487) (lf 1103509466953613406) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345490641) (lf 127556637229126) (lf 141302345490641) (lf 141302345490641)) (lf 3375457))) (node (node (node (lf 4630683653) (lf 837768490630152203) (lf 4630683653) (lf 4630683653)) (node (lf 12148056227) (lf 963870384271835190) (lf 12148056227) (lf 12148056227)) (node (lf 8486466157489704943750) (lf 8191120057635816423436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 974931)) (node (node (lf 1695883) (lf 112163608395787) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 1008916276150272072) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 107762206408726) (lf 13893198023) (lf 13893198023)) (lf 3293443)) (node (node (lf 117110136283269) (lf 954857689203769368) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499289) (lf 1103490770423824406) (lf 1499289) (lf 1499289)) (node (lf 1108003719927611542) (lf 127554489745446) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3522869)) (node (node (lf 103364428988556) (lf 16644407416) (lf 103364428988556) (lf 103364428988556)) (node (lf 12953575613) (lf 8559982879317617229832) (lf 12953575613) (lf 12953575613)) (lf 1859747) (lf 3449251))) (node (node (node (lf 581639) (lf 837769595309211702) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 8486367067296275890234) (lf 15503515811) (lf 15503515811)) (node (lf 128106595147973) (lf 7674755338759085572108) (lf 128106595147973) (lf 128106595147973)) (lf 2040053)) (node (node (lf 3288604689) (lf 13691314302) (lf 3288604689) (lf 3288604689)) (node (lf 12953460911) (lf 123159530176596) (lf 12953460911) (lf 12953460911)) (node (lf 123709085556881) (lf 8191147086930162090010) (lf 123709085556881) (lf 123709085556881)) (lf 3162383)) (node (node (lf 7896026202252887867526) (lf 105563317338136) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1414164371814563866) (lf 1103512761596231716) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 120410617757850) (lf 130853695766576) (lf 120410617757850) (lf 120410617757850)) (lf 3506497)) (node (node (lf 14966595743) (lf 864790092957876276) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 7674701293364533772296) (lf 13356277955) (lf 13356277955)) (lf 128108608413863) (lf 123154362793995))) (node (node (node (lf 7379382255801213173892) (lf 12214255627) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044931881714614408) (lf 12483280954) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1486230763019452426) (lf 7010483405318030360596) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 16712130743)) (node (node (lf 1812127763) (lf 14362402902) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 126458870415456) (lf 12282388627) (lf 12282388627)) (node (lf 14698586323) (lf 8191120068630932701216) (lf 14698586323) (lf 14698586323)) (lf 3490073)) (node (node (lf 10268893321) (lf 136349643374616) (lf 10268893321) (lf 10268893321)) (node (lf 1581245) (lf 1103509464806129726) (lf 1581245) (lf 1581245)) (node (lf 123710025162911) (lf 130854635290686) (lf 123710025162911) (lf 123710025162911)) (lf 3375445)) (node (node (lf 12953329823) (lf 1035926878798266420) (lf 12953329823) (lf 12953329823)) (node (lf 117111747322053) (lf 114358336749576) (lf 117111747322053) (lf 117111747322053)) (lf 8121032777) (lf 981868287690473483))))))
set_option maxRecDepth 524288 in
private def p27803 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ee033843a887b019c21e443780ce10da6f8c3e71be136f60328dbc82fb018c0ed817d02b53a3e747806c8e47076c03181770e453b9e0428ee69d7b16f401747558932139a38ec0db0e391d4e1e786a08def19f434c42d98566037c1da82d88adb073c02e831f1d790e6e3a98e8702a615b437b875507351d4e2b585690ea60e6a21fc067087d3bbe2c5858d0e5b14142af47098e5a1c22776c0f309cd1d563cd87549cb7074c73347798eae1de2381c7c50e051c9615880d50e4a396a04ac08301aa00ec04a4eeb8056103a771c08d03ca3b8a774c107005d376e0ed80cc8dcb011c6ed425580ba0952057c6e5015d3b9e07e818c9dcb03d425c80cc9dc703d4770c4bb01993b7e16f80cc9dbb1d9c3654edb82fa0cca3bbc7c70eed3b6604782c1019939f60578e7d02a10b0e03282c301993b5e25d858e9dab0c7c7334ed38152128204cc03101313b46367872a8d6f1adc04a4e619cc202ba374c6e9015d1b7e05786df0f8a1b2c0384ecf80b205ac0a84eaf8dbe02ba3e4ce5d04a91d4e3a980ae8f631f243d886468e4b025475787249d9b1c3c0fb4ec980b23b22765c0d900e701640394ec9806a01b2763c16b01b20ac47334e838b2623f2733c0591d061e6c3928253001200147334e8380b21b4c37b8e828ea71b943d687529d8b1bcc3834e6b801e02bc73586b88e5f1e6c3974399839e02141cc4ec384460a9a3b7c7570edd0e661cc818d0eaa1e6c38546b78d6e02ba370c6e1015d39b61ac80af1cda0632760ceab07793a3e74781f69d7f1b3c36c4ebd81fe053a141c35905053aee27a85630a953ae60f182c507593ade04382829d6b0e2c1db4eb38f9e1d2e3e4874a8e5b1eb43964eb18e5e3abe3cd86dc9d5b081c0dd4eab8f7a1d72754c4f31ca91b16362878489db13b42cb4ea78cce1a32752c7cf0f231f243c847bd8f7e1ef2373c6e7015d3a8e3c687a70fa51e063e487809c770bbc1854749876e38ec3a44ea19c920c2274fc6710ace1aa274ec2ef06113a6e3e18dc49d331cfc3b18e978f861a3a74ac2f107260d723e5c7cd0f963932749c2ef06ba1d243e687b90d193a4625e80cc9c970bbc72547278f8a1c9a390c7b70e413a3e38786cf8f6e1b3a38ec05d0e393a1e02d80af1cfa054a725c309045a0d723b6c7cd0e911ca6724868c830301140c0471d806601b236bce4b0d191b563e386d68d83021c02e821d1d0e0a1438f87c70e511ade36f87c50da9001e38e87250d6e1b04365876d000d1b8e37180ae800f001c0384e8d815e108437187698f6e1da2745c7250f361db2744c4c10b1d3a1e10e82549d0b03fc73d4e8380da000c0a74731812a0b6436b87c70e613a060488e7f896e033273dce7b015d1bce3db86f29cfb1bcc3db86e29cf71b946f9814e8e6b1b0439a4007800e1082377c7c50ddd39e602d803501b205ac73bc06d1cb302bc72c86ca9ceb1eb43844e7388ba102a386c7670e19398e731871c9ce307340a74e6f8f8a1c72382c7c70e091d9e3e287669cdb1c14735c7c70dc139a638681f89cc339843734723820a056a37ac6f50f5a1c8a733c14f00da39963778e638f8a1b2a375c7c70dd539861298e5f8d821c9272ec725015e1b0437341a3811a068a72dc21d04a5068e08681a29cb31f1436f4e279b961a2a6e7c08d03450eae3338dce87530eac06383a89c0b133c2ff8e048e8f19841ff851c8d8f1b1c3a3422d9c4e1d22115c22b045a197272bc65f0c021a6272ac5151ca71e1434786c58d8a1f02728ce350d931b243e54e4f813e1282726c6670d51386e70d87489c970c2c724c7bb0e731f2439c4e478f761a3a361c7bd0d861d741db46c98d921ee43474e4585aa0eda721c675083614b2720c645061538fe333868e9c7b08940174e3b8d921d6271cc59709e21e8c3c185149c6f1e94362875f077138c632f84fd1c6138d633986a89c6707d41dc4e31827a147a717c7590e831f343a04e2d8b2a1e043e487a09c57198427e81350a3d1cee39d83b90d861d72714c7cb1c4f1f3439b4e2585da0c2a711c07d08ed38860a583248f671ecc32347838f7e1e0a37fc6c50dfd387e3ca87a70e9d38763bf878f8f9a1e3a70dc7cd0f71386610785ae9c2f1b0c3a283249c2b1dfc3c4c7cd0f11384e3df873a9c23027c10681bc9c1f19e4706c14b0a5d382e16582989c130b5c0f983bc9c0f194432586ad0d3138163458e038b2a13b63de87bf0f45138e27180b909d93806339838d064537fe27885128a830f9c2a04dfd95ae17e456a4dfb97fe11245f94df986f20dca6fbc37d0d4137d603384390d0210da0c0c06101da060403f4df38f5a1bd2113c0bf018a00ba112c225044e19726f8c067097e10da6f7c67d0b0937b603386990cf619f421f4deb899203326f4c5650b31379e25d84ea9bcb03c41744de3858e189a2a0c091097e124229dc5410ca614ea6f0c5a50d41377e2cf86a09bbb14f429d86810b11376604883e11bb1162625c806708ba0f7c21c45858b1203242c24ddb80c203bc234807e9bb3124c25b84909baf0e143504dd586fe1a82114c2290531374e08581150375136626c84e10199374633385f10bea17dc30d8dcf8d1a37363538dcb8f7237263e687ca9b8f19ac3474dc58cda1a3a6e1c5010a0600ba6e0c641061136fe178838906b536f611482c904cd36ee2b184f50a91) (q (ReplayFast.packedGroup 6 0x2516263843c85370b0414d87cb84460a6212cc0ff039a016c37086e31d0e1ae4390841d04b110a67f08fe51fd210a40ee83a906aa3f241c1838703de0ebc05e80c3059e0b2c1b981a503320c640be8275048e08fc121802f128a1f2c4e18b07151217fc5604a899d4e1f0c3b083b91541270e33485f913861a343e1876107722a924e1c61d07551f2e58289c30cde187435387cb0faa17ec3b083b91511251634085b90bd91f2e64f8cd5181a05a44a245358f961ee21f5c5070a6a0fac32e44299fca3f841aa8fc903ba0e0c10a83a91fce16841d780bd01860b2c1b981a503320c647e38247047e10a423b4fe783ba0ea47f380cb075d3f9e7ed838303ba3f9c7e980bd06e606940cc831902fa091c11f853b085310a40174fdb80c63f6a7f5c5051f0d3fa60ee8e8a9fcf3f4c066808d06e53f967f083551f9207741c183a904ee0c640d28fa906e53f8e7ba8dc49fc3077410a865f0d5a0ea47efc37b0d413f1e13a83191f8d3f76752854a9fb7019c29d4eb7809e0502758c0971d623ada7ecc5e904cd3f5e35686a09fab073407f818c9fa7023c16580cc9fa30b141d74fcf8226373a73ec05b1cf93f360e6818d1d8a05427e5c053005d3f2617a83a89f8f0d5433e86ad04fa1a627e2c2e506fa02841534fc3855e08641424fc18966170c2104fbf83c204340b14fa3897e3e8a7dec1e306d20b2c1d34e0b86d2382a7ddce130eb939461c98e509f7302a40e04fb78992378a7dac4f10a291e0e27887829f67159c74f8fb18b2e3ebe3cd87d28f073a7c28a87830fa13eb6282855a9f5713fc3a34fa985960eba7d3c4ff0a393e9607584e89f470f9c21c441181520aaa203c407003210427d0c0eb01553e7e2b285969f3b13fc28f4f9b85ea0dca2a8c56b0aa13e6627f85209f2f0e2c1af4f9585da0e341924f9389fa147a3a6c74d1c2638ea7c8c28f1bf13e3e1c3836e9f1b12242ac4f8b8f4216527c4c68502ae14f27c3c19d0ab515362b2854c86c319141b04f8585960eb27c1c1f50b393dfe7bf830a9f0304ec2904f7f8c821a3a7bec4cb0b293dee0f784cb0b393de627f85589eef0de43504f759d560ee27b9c20d040203327b8c13d06313dbe09a851e9edb0a3c3094f6b851e0db27b4c2ef06c13d9e75d8f658f263d8e3de868e9ec30bc41c983629ebf13cc2a74f5d87b211347adc4211dbb3b740384ee183be03cc7704f598b6e18427abcd571aab111c6aa4f5598ce173462a4f538b023d4628285589e9f05ec0ad4f4d876a07247474f4b83a60c7c0a74e61810a017415d81cf1cc13d260ee82149d7b16fc75e45e18bc2179432e4e6d87d60fa432e42b9810e0ae47364f47897210e27a2c4fd0a391e963d287930a91398e10b8ec91cc6094a7a1c4c5087d3d062d08214878f0f1c3504f3f83d2056a79ec2c705d13cde1d683af06f63cda6edc0631bb53cee068803100d93ce618d83ae9e6f0bec1b94f35870a0aa2799c3a1019937ae0f58dea8e570864142872b04713cc63138f2f8b6e185a796c4fd0e8d3cae1ea841e9e5304140b14f279d261032792c4c91df537ae1698dea9e4716dc2f84f21898a10da78fc2ef06b53c7618d83a69e3731542e38c649e3312e421b4f1786121ce43ad83b68deb1bd412c4f1582a21af66f986bc9e27039c3e24f11816e02d41d64f0f83de0622786c02d08153c2e368871103f139a63ba8e689e130f7c21f4f07831a1c2475b4f05844a092a781c6cf00e13c062638eff87be10e277ec6630cbe0d5277dc2d30c4d3be625c843e9def079c77ac10502b53bce16983ac9dcb1b3c0364ed181d612640554ecf87be1032763ced100e13abe3b083b89d270f941f1865c9d170b4c1d74e798e821cda395c7190e5537b63cd85948f9b0ac4398c0d500761cc23e4c0f309c91f1e19c82148f8b378427547bf9d1610821cdc1d707351cc604187308e4b020c39246b781061ada3dbc05d0f911ed63368e92800f017c00347b3838e39e2141c08705051ebe32f8dec8f5b019c77247ab838e3b3a3d3c1c71d8d026604180988d830adc360407180b201c2036c05900d901be02c806e831b02140c6425380ba094a04dc08301350a160438284831f02140c74191810a0642210c05f084111fe044847e883f017c20f442580be1092211c05f0845096602e825884af017412b415380b6054a0a8c05b02a1053e02d814e88fb022423e40978106025a37bc65f0ded1e963df87b28f3b1efc3d5478b8f7e1e2a3a2c7bf0e891bf63df86fc8d771edc35d47198f6e1c62376c7b70dd91dd63e28eae8d6b1f1435a47638f8a1dd23b0c7630ec11d463b187508e7f1d8c39f47018ec61c023cdc7a70f491e563d387948f1b1e9c3c647858f4e1e1235fc7cd0d7d1d5e3ab879c8efb1d5c3be471b8f361c6a3ccc7ad0f311c463d687108d731f1c35c47658f8e1d9238bc7c70e2d191e3da86468d7f1ebc323400f8d7e003a35ec6bd001d1aee35d800e8d731ae400746b58d6a003a747c0d900b23a3a738c0ff00b639c2773c1c51dcd3bc633d8e569c17023c705449181221242055c08b01550c66331831884cf01941334299811e0a62114c08f04511a6632f86988a3f198428f443980ce10e20adc06302b50586031816082c7018c0b1407f80c201fa0afc06302bd0576031815c8a471984291451d8cc21472290c6610a41) (ReplayFast.packedGroup 6 0x194031806100ae419c84090a117e62edc5e88bc9179a2fac0e38041088a301c13d8bd901be377c20c81b7174d106615882170d6e025c20c86d90e420952850c061163542060308b1b062e004400f90a11bbd419e835831d20ea110485b8ddf062a419c008801f2141419e8359075088242dc85c8ddf018602cc8339081070a0ba2840c06117b1419e840806500c2419a85cc37f1bbd429633687291c49420618e8441216e41ac83a84931bbe03040d680c52136146c2af858f214a420430450b780420044330840ca16b06cc35050b3803a00443318661028142c60ce82fb06dd42be3f68e999d3238ea856cf0b1d9141ae370891a8f9b03040598067030608540d883b30f9a315a732c7bb19271ce47124b3380ce019469b47ab9b3211546cf431d80ce0c7464a4769893206e218ed0a308820c7482f83dd8896325a18ec4412146111c225831d193603140608c9321363e742c743db818a02cc273431d99363e4c2bb831d192d0c8673287aa863b2ccc01080110b3e16846498409093241ac0dc42218442087c35f400b8b9a0af43718769084a002c1ee83db1d0e0c8418e868b0d7e1ee2851c061175d427e03080631e1d1b862c884cf213e1b825f4c44517d142861c2824a8dc3110406280b300c213ac5ff45cf8cae194429f41458cc6418a080c2b100ae1b84373905b0d72397c2e785cb0202040c12986bf028a1ee43458808a13f428c2fb84cf213e4282855c2bb1da942a613d8d58a0ef095418d9076a143428c85084cf0882369406280b300ca13ac69d82771a4e00d410b827b1ab2036c15890a7101201b4731834d067e1b2c83b8e6f04a9429e0328d3b0562018c66480c1016605940b58d11042a06c41d9873118d142963409078a147133c22080c50166019c85184eb1b31428e22684cf0882031405984eb1b5d17ce39c830e8bdf17cc32885eea143133c220905f192d2cce01080110cc21034599509f9c061a4284ec44120bd426e0108011081942660338c94a12f05ac63e50958cce1a92849c4890c2142461d78d6aa11f01840338bf2a11b0f0c10a508b842e416a844c38b1c99421e1ec847ca0d7030400e8fdf1b9d40be06180c1077e0eba7add02f0d2100360b38596800b00340028f5a97570dec8354ba99756110c5d4414582920514735508582963332841c60708ed3c5e1768f16a10319f483c4c0980ce018460485cd17e541de060806700c633246cc831f0b9a35d47458db09b4b369483b4da3818a030403380630b1a368c2c5507f870e0cca83ecca7179a05ac67b507b80ca018c0308bd1195605ac67d507980ce018c27e853ea0ef0d3c0328d3d00c6333483a80c3018202cc1a982151a2a05ac1a087eb063e0ebc6bd507580c230126dcc1f51a29369606280c100ce018c2c6858b0cfa368e282853e9a870304059837f042935066d18d411a72170c6a14da39b72368c2e28da49b73171c2e68db8a0e7019c032867b1e4537b63548ded0fa541c61c68e3520df0edc836c7610fa93ee61c28fb8a0d706740dd50698e720c2a833c2d504fd41968308e0ea0c70e0c35050618f121e7a82fc0c5016613aa70ac4f120ba3854707505d82423ed282dc2b10f6d001e0038254a0b338bc1dc50578cae196c1195055842e3c0e15e82549d6314740a040ad884202b412a477b89a63c0c3bd40438086039403f472f898e10e2385c5b70c311b6e31185b70bd50d6624b82af87c21242141c5531b9d06361ac8283031a000c00482ae85071c2c73a872f0db60a0c0028096855f0abc7584153839a03fc0a9505380b6075437343ef87de1972828c0b301620f84028802e82ef05dc0ae504f8aaa1502826c05108ee102a825c4811ea541262d38fdb09b1411e07985aaa08b0e140de81c1020e373a2d6cf730b59084e031806104260622821c3750d41410627e86850cb937de3588df69df311d477c8478a07f1404205503d8d0a14f280ac63f0c82405281dc1dd1fa540e6244849ea06f0be40978318a06b15942a45033870a02a41535031813e1272775c0151dd53cbe1c683b8902f02440478f2e901f203c40b48358f1214ba407c80f106a40ae357837f0cbe1a82813c091011a1572801c0bf0162024404590029057136c2d748218122022c01380132055204e30d86a6901f204c40788210cda0dfc415808b011a1a3c3dd8781204e1452407c813011602341bf81bf023204f46e2880f205f1eec39c8e3aa05b0484814482b8122023427784f30abe20aa815c49f093a136c20650299d320c2a810c37f011602348105027823206fa812c3930755408e3dd87391d39408610781bca03f13cc28a501d81220234806501b8cf2388280cc6610d41405e2798121202b1454809c30b20231cfc3c3500f8116023c153500d89fe157a805c08b011e0aa22eac5d50cb93d762568f5ca0130b8415350078cda401a70bce170fa140168028324a00f0c9434790058d8e1f0a801c4eb093940062b2854a9fff0244046872c80df00c40378ebf01313ff6045808d041206f27fdc08b011a06f27fcc6c50a293fde045808d037d3fd602680aa9fe71a6c7f8c22f046219727f7c7910f42165a7f6c3851f413fa62c680b509d13f9e02e82170d693f9615d81d70dc53f8610b82369f9303a414f80aa9f8f19bc3534c9f81e230360ee80cc951303c44e1c1df0199))) (q (q (ReplayFast.packedGroup 6 0x1b8400583dd00d6423c25884cd17b22ffc5db8bd101c60ac429587dd04ee414c5e68e5f042e094c18d831f17c2040403685a682030304059872503064232035c06b00ce1eac599856100c636646ab8cc301ba12a415881d504ee349401a81010f9a34342c987df0f65040603380570b5206c435b8c5680d715847ed806500c612c422b844d089634ec6648d5904ee075429580db0006349c3ee816500d6085c853905b0b4e105434b810080171b840c6856108820314059806300ae002c84e82d7088e113438b8c9518a631f46588cbf199e31bc06d82771bc2329c2738ca5006a12640e584191829314e220818d0dc2002c84e82d7088e113464a87170ac23f6c6298c9d1aba31bc0018de102d6345a629c18d05ae14ac22086e100164274223844d192a1c5c2b08fdb18a63234001816b190a37841c2882298a714ac0ea8441088e1c5c2b08fdb018a02cc02b8c6f09ce33dc6aa80db000601ac0b582771a16348c789841918a532562b08fdb018a02cc0328063191232ac69a8d3f18de14ac64a42d780ce019469b806700c6330c370806705ae355a64accf709cd0b5e0c6800b213a158403382d702d632545c58d0d18de378216bc2b10016036c0c681d5213a15847338ed50636019c64a8b8b1ad631bc350806d8186030435883ae800712c402b81d50a561f7406d82b10eea39f4365800300d9002e84e90a30dc206342b0806700c601846378bd917e62edc25881d50a56346c7ed8061163617dc3ee806517a2018c5db806717e6015c35087711bc21a5c4548bc9120a241c16b83b500160eaa68dc18d00ce01845f98b1b0ac2428c63786a10d5a347267bc27709320aac4114c6f8d3a31ba3b8c6b10d420f242d546e180c21b845d786e12132113413d8c9c87bb019c85183dd19291b860c687710dc21a742b08441018a02cc2758c6f836616aa3b8c7710dc1133622b84cc8ee306343b88441018a02cc031827b09d6139c13986ad0b4a346c68e8b89089a126468b8ccf1a5633dc6374d1d831a15847ed806300c22edc603852b1a39346e0598441018a139c03380611a362fca68ec5ff1209346e0338063195e12646928d0d1986315c67bc0d902d600d47648ebf012d32be6c284531b3d1dc62b08441018a02cc03386a1216642dc0c190a10b5613ac3b84b89888e11346ca47718ee2112c2238d8c8ee32e242288b828e4b15847ed806300c22f245ff8bb70b2614ac47d46e185aa09ec26684571ad9133603380611bf6301a22bc44b089a36ba0c6d06b1cba115c0c68441088e1c5c26680c301661a841c2837f05d10f6e06c816b038e30a218ec27b1b29063672e8457063a41ac2668771031a06cc2d7418d863a41ac72e84570ee2111c0328063036606346858cbf1a6a355406c816b038e1e9c1588ed5063640bc6b2418d863a41ac72e84570ee206cc226806500c6063468b8d3f199e357406c816b038e1e9c1588ed5063640bc6be418d863a41ac72e84570ee206cc03183db194a32c406c8277194e00d41c2837b00c606dc60a806519560ac406180c100ae007c0d68299194632bc0e28725031a0c6c65a837f074d0f6e18e8e5d03661b841ed8d0104ee03640b581c7215a34721edc31d1cba06cc370806501b60f6c67d907b04ee071c8568d1a98533c2c03643db9cba115c1ed8493093230a467b808918c130a6158849319ee309c6308277095a1ecc6144cf78562036c02b8031012e1b64367872100da05ac13b8cf7042e10640a482528ee311042238717099a1a8238bd0b71709115e18e906b1cba133422b80671716420222bd06b1cba419c26680c100ce019403185a1198634dc6868b8b01b205ac0e384571b3e1a8438b8d5705621e9c76a831b1ad60efc74586311b411c5e03382731a4a00d403380651a6e01b4368c6cd0e2e085c11c44579cba018c0338cc320d6419c2d08d0d02d6036437084571b0a00dc036806300ce330c2d08d0d038e05ac06c80651a6e030c06086d10e2207ec1d9827b1aae1e9c1da831b2121115e2fb806300ce330c8358e5d20ce1684686816b01b2019469b84cb07e609dc22b8d250ee200d410b8ec90e721b3438b827b1aae1e9c7128236a0cf019c6ce44cd80ce13346ad8d6d0b3e36726b6c0670f5609ec6ab4d5b889611343ed859f215236ba3edcdb504f6356a266c441018a02cc032806300ae036c266844b088e11343ed87e31b2636b46668db504ee16942738d291a2a126401a81c7083231b23f1c6b10186030403185a30b3e344466487a706360c7c1d78d748fb734f42cf8d3a899b2ccc26680671b3a34942cf82770f55133630f86ad0d62019c2669067042e0ac406d87a70fb61ecc3f087e30bfe3a9c6e58e348c3f019c0318cc2899b1ab435884cd217235b445c85ff0c3d42e603390679b3a168c6864d6d8d62030c060806700c60ed46b683af06361e9c6614d6d9ad2167c6b6461f917222ec75386670c3e372c3524e5da0d60c74033806120ce2fcc03380611bf641d458d8bff180e129c13b8bcd210201940308bd1042e301c0318bb70186030402b86b10d5a168c13d8bc917b2071c07082b10fb62f841d7831b04a61c8437187e10fc618cc1d547db8562071c02b831f076a094c3ed8e5ca16b14d47535081a16a16ba833c441018a02cc83384e687b711041ed5067a0d60c7483a85a100ce) (ReplayFast.packedGroup 6 0x13cc289877f0f1e15242a584ad07b207340a886f10df21c1435c876f084a19bc2da82210d7e33ec1798ee683f7002c0008169024e018408c8063000606243eb844d088e019402b841703f634d418e8d0b1aaa03640e387de83f7049c20b841b01a6002c000816900c20464031800303121f5c220844d00ca015c38781fb184e345c67d80d104f6340438e82b10d9639bc3ba814d04ad07ee2c8803307b506462208127088e002c08c8d930e061c3c0fd40d78ac214ac7ed87fa8007034c22081270002002c0b480fb023216847ed80030e061c3c06b87fb0a5607ea001c0d30b423f6c005800102d2049c226844700ca34d46c9831d0006355206bc00b0232034c10985a11fb607bc2c88441024e00040b4844d01f6015c381870f03f60754258852b0322035c3ee88a90df21d5c34885730aea1f0c3b083b9077a0e341c7838b01b60e6a0fdc127089a002c01980651b6a34f46368da90fb6020c1ec871d0d963f9c13b8d2881af14ac03640d3801600040b4812701a6035c2b0852b1fb601b43fd40d7824e034c06b8001001605a422580fb0232019403180611b4a20240c481ef0b361ea43b0909d099a34ec1a688b904f6356438e86cb0dde3d2c1dc40d7923a035c6d240d38882031405984eb01a5035e2b0852b1fb623ea069c00b0002049c2258447023211046c680d72136018c033853b018a030406940d7824e000422584471b1a002c08c8441018a0304010801101ae14ac6d685871f3a103206bc00b000205a4093844d08960464031806111f61fec34881890f8207bc3cd859c81a73e742c5406d86a6241201cc1190371000600580fb024e0464220806300c200e40008bc90312071c03684a7082e12b45ff815117f61bc438186d517d600fc3fb87cd092a2e9a036c03900c2002c08c8063000206243eb8bc900ca2f44093844101a60c6c18f8be100da035c603844517d61c3c0e081b9077e0d92036c06100160464031818917fe133c400806d0b5d035e0e3806500c22f4406280b300ae09ec5ec82b101be02bc38884eb018603042c881fb07660eba069c7d7038e018407d844100ae1fac06b8e7b01c2034c06f8bff174e2f643878beb088a09ec60340d780ca01845e882b117b209ec60383410bfe2022000c039024e002c220806104b213345ff8443094e2fac2d182b90ea6035c07d806100ae053c73d86f10106022400086eb174e2fec24b877081af018412c83c9039a2ef40d480d685730184093825917fe002c07d8039094e0ae40328bd10186030418d831f075e2f821e4c0c100c2002c07d8039024e09642668bff094e0f245f082b901863ce4093825900c22ffc00580fb0072129c15c80c101660854267833f10f1168e032806117a20ac42d1475380c21d4a1e4c061079201945e8805705760c7c0e98e7b0ea7038c2d1c27b17b10f260418085174e069c5de42b980ca01845e8805707960f0c5ec8be10562038c18f81d31cf61f5c19d87d884b300e40938441018a02cc12c84ea856f1e6c3af425980c216847ed8c050a5608243fd403980c22c6c093800b02320304059816502ce2f2401c8beb08862ffc08082150b4a16842918fdb180a14ac471812120c6212201cc0610016059c5e48165163603040598039042a350c3a941b58ca6196c1994039801601840b38bc9163600e4080c3cf07921a8201cc441024e0184005811902ce2f240808bff0072035e093806117fe129c0338dfb099a2c6c0328bd1001603ec350827b0d2e168c5ec8fdb180a0ac407181d50a561f7448289070c663a1c18f83aa8073129c032806117a203ec06180c100ae007c0da81a9070a0dec5d38bbd0532020c01c80d7039a2f5c15b821d0572096478e8be08203018458d870317f6417c2d08de11fb6301429581a902022ef23aac31f10e11c3e06280b30ea9187e38d8238832307542958150824f1c3c84780670f8a355c22081910016423c01980210022187c0b480fb16661c7436686eb024e10323b8c0210022049c2044703804200442498dd91f3a10222b4c21705621cc404b83b30db21c643908fe104a60c1c18d835483231c3c847800b00ce2f1c84e85a100ce2e2c3b887c500ce110406180c100ca018c02b8f5701b62e2c6618d3702d203ec38e82b10d961bbc3818f4b1ad6417c6f085a10352367467481d1010a39c43ba8151063615a41d3835703211f163e2827b17892f365e6845108a6366a5e6cd8308aa361a5e3cd8508a236623e2c27b00ce11043d587c5070a2f1a3e2c0c501661f125e3c3cb018602cc1744bc58882019c85b8b8f1707114c5c1470f8e1e019c6864bc383a642aa387c06700c61c3c5e181c719852f0e0338d99211e002c0b680d90066133c61441278a22049a5dac1c71d1d1f7e38e82b11cb10d9606180c106ca0e9a387c0c30182019c031870f038e07140e48ca119661f7c1df836507591f7e38781c700c6019c0e58cc5167e377c84e470f8882031405984eb211e002c0b680d900661f7c772870e8fbf1644847800b02da03640fc47cd81a6025a3d9cfdb12091e9e5e18bc708862f12392c06700ca1a042f8471788862ed2370c44917d1106618f87a6878f0f341e34415842e094a1eec6c50d210b5e30e838d1f8d0636060801d06f6373a080c55d0a8e23da035c65b0caa150a005c18d0ac23f6c032806300c2)) (q (ReplayFast.packedGroup 6 0x19b41914ddd8e463772859c4c10b191fd600087f48037023400d909ca15b42341b650a98ace3852853c4370bdd396e15d831f02d2036c72d50a38cce19b43348a4ea14307740dd509d86de0dc4047908ca13702340478370a13302c405d82151ff542462c98d58a11f341c6ba85931af542361808303005d42060dd81bf01ce085283dc49f20ef03ac275506f8196161a835c6672051361e2b18d871b753a1602d8e84a0cf194c34c5063a0de1a9a82dc56b2129414e2f885ed2083131c21b502f9a460e3483750158316153a7f4c1ef037530a62798c288f171e4c3c58e0e9fcb04d42914e498aca39227f0c38d1d3d3f6634185bb0cb93f5e0fa8f629f9b029420284a09f1f04642f94f8b8ad62baa7b2c65906d93d8e276868e9eaf13fc28e8f9d1e9f0f847a6c05108153ce614582a89e3b1a0432e4f1984be16ec1194f1780a6013c2904f139c9a062c7c746c38d861a32785c3af06d93c0e1c68f169d830b547604ee982421452772c05308191ec617687b11c8d3b5609087d88a33404c28c4e458ace1a9262bc3871c891e363cd878d0f0a19c4278856718ad329e2788ca71c4939c67388dc49d93404c82e4ec183de0ef2757c2ed06111b261bd86c887df0fb41f7439d86ea0bec1ce836e9d430b541514e8f84c617c23ecd0150fb132861c68ca0834314340d0855a9c73159c71c4e878d0217aa73eceaf0fa939ee333866f160939c61768ea0876b0ed435188bc9ccf1ce47314e65896e13aa731ce3b06160bb45054e5d8d0217d272cc2e104fe0d3403f4b3386fa2cca2f9c5f30d1d39560488dc30a3a147c1f0812d005d394e31683b69ca303241d74e4b8122147428f83e11dd139262b38ae89c8310147c04e278cce3d8a70ec001119d386e00088ca9bf70e347f14da98596078c1d64d878f223e2a6c1c18b1ed135b601580190281356e0148dce861b0bb41864d5789ba03326aac1ef077134d632f8fd69a57141c0174d299d821a3a692c1211d51348e339838d0d4d07f60fe80cc9a3b046468dc18b037d342e0ca81bc99f703cc0de422d845a3c7a67bc38b1d4e386c78f4ce99c3e3d7a663ce3b1c923a9a637c6671eca31ba477c5f9193e23bc3e84cbf8bfe1a2a657c5f70d211f6634787bb0e721e043ec4ca7a0221452651c0f309d5328639d8e24993f19bc30e86a4992b19f429c4c8d8cf617aa2f9c5f30f7531be279903498af144c29684430b29314e01783030793142432e43bf877e0f22614d0351c3a144a5fdc3bd1d561a325f4c78f0f3d2f1e7098792923b13c448e4bc585ca0aaa5dec0c7042914d629a868e97130e2c53e4b3385c20aaa585c6010bd924763358e549227100425048fb9cca3712477c7bd1d4d230630e8fc690f3076406648018b8e0ae23fcc38b1c951fde00088448fc7000446047df8c0a17ba3eec4b50d6d1f6e6428c970b26326a3ecce410a291f5e2b382b88ef72d3c2c98b9881bb03743bd47cd8ce639423e2c05d1fc91eae25d8fe8882f132c20b46e1889a1b823d4cb89195d1dfe33090408ee308242d54757806a3f823a9c2c5193d1c7607f8fcc8aa313d42a841d183ca07420bbc1db02ed1c461688fd88e1f0e3471a409981a202622d1c2f50b450a0e0f2828284530b2411447038d72226a002c5cd00091bae0ce855c8d9306742ad865b06e51ae604280871ed11ad62648643859a03322e9c66b1ca641722dac19d0639168e1bb836c8b3719642f8442981b60012003c3c30851001600280068aeb07ac2c545698bf229ea266c6750cd619c458544578d0a1a0c21d44258bf617fc582441788962f321dfc3bf1bf50f2660383bf88ae1eaa1cdcac30bf22b02141c11505050d9614682a8863b13fc2ad42f38b7600ba15cc6671c4e1a9212cc3df1e31095e08a85571b9d074626085550b15049e2de84870c21034e082832b1e9d00e614782a28017187435387d10e8a1e7419186430ba5000e2e68f028003018c22081270002034c2258cc920be018c0328001024e002c0698cab088201842258cc9088e32fc2268ccf04f632c43878c1501a22d0c0198119000633342d08ddf0312329413b816d1e9a329c1bf8039196a15a41a083648007110403180d3088e32fc2258cc90e1e04642b080030b56063634e81c0800711040698063089633242238cbf168615847ed806519561134667827b19621c3c60a80d102321c0c66380331bc209dc6538003070a06a42b4882319461574301841b0a8e244a001c06300ca034c655844d199e111c65f8277194e085c2b08fdb0882112c664827b19620ac43878c1501a204643818cc707b212b4044803300ae059438e86cb0eea000c0e88f9d031a328a069c06300c22eda001c0571cde09542e0841b01a61f7435a8347023a000a109c4f30a2507ee36486a483231b0c34840d78a8a161a069c8e3083623ba001c8490836215a000c00b024e04640328001089605a40698003099a34ec06b821304f6356406d871d05621b2c73782771a4e398c10b907681af034c09380010896000c0328d3b099a002c0b480d71b5a06442d790a900ca34ec0b480fb01b61c7415886cb0dde39bc13b8f4b1a4e35d47318217078641da0c8c12708961f8c6ad400381a6002c0008169024e111c01980fb02320194031806100ae000c0c487d701ae06440fd87fb1f2615dc3fc880b0ffa) (ReplayFast.packedGroup 6 0x323c41e4007818a03047ed858b0ac21a043428655000e13b46438937110214d41c38393113a323e1ba9110990f3f6c2b0834d11de202a276c91b000e3f6c2b0866500c6018400e801102ca050434784ed175d001e06280c11fb6162c34086850cfa1954059806300c224d44788c8f237a20240908baf190e350c0039110a37b018c03082070311323e00e8011069a0502643c8831272030c060806700ca227c1d88e3b07261cdc6438c8f1b9217347e351bb8ac23f6a8dcc06700c614fa8dbc16707713fe606d80d907751a2e7fc868a9ed70de47b551b59eda0a3c7b242e582ce0b92884c0a9093d1efe302910880730de401c47718d5a1dc20bbc10502ed000e2e687bf00050b960e3916885bb0b9416e80cca02741741779012a3670e1469a51b1808a01fa8d7c3810d4110260288408a35b03cc74851ab8c6e0ef27bacf750d1946a62b28e34978b02745e251a78116024424f515f811a02442af47a98f522fac8af8c06a27b36d46ce844d18090cbe197865ca1bf023404580b1017644f279bc65521bd006e1bd808d011e02ec05e8f37003546961368332a347097411951a18bce19728cfc37f041e07024a6c38b129946760f583aca33715642af8f5303ca03328ccc4ff0a06373a8cbcf8503ba078c0de51959fee04d484c5193816e2ef28c8c1d91b9d463e0e081bd020e3ada8c6c05102812aa617f8dce94a32944554518b805e066484e4af38a0e0fc2266c4cd15e5462675583baa30f04d410485ab03720a0c28f41a98aee46140d485aaa30b15dc7d65183826a3e721e4c68107914606046808f06e545fe09880549ab7356c14c4c85812232128bec1eb06dd264e1c6838b13251cb6396855d22f712ec2c65179870604ac0cd81bea2ef0e244e850c58ca6431289ac19b2269429e65d90a6a2eb3bbc2ae517385820b1c309517185820a6286bc0b521ad45be1c383aaa2db07840ae5091a12234028b5c1e1021a056a84bc1e31b9d32161f0802e975f2f246429097175d45a607d815097932f245db816d19492f260b381691791459e1f684908e771cec18451659b463f6a859d0b30abd458e26284389f2b064c0dd81db022d2a0e3398f9494a32a0c1c48a50a2c30e2c1dc515f888a2fca73cceaf1cf23e528aec1970ab5456e1bd819d09fe156c7d4877f0b19401633390051c7d451e8a38c9094431a0c8a0865c941f283c5105159871628028abc1110cb94556095802ea2a70bdc17c802ea2830bf48a04ed1809a3b428a0c2ff005d37363338dcc83f7199c0fd4a61a2824202510ca61072628828a8c19b0abd3ace1c586a91d660d7a48fc91f122e158c483514f89ea15ac721514d9b8600bc096851ea29702a424e4a0787160e345035147a28e32d28a4c38b06b5256e1c4895aa28f05a45f04e618ac625ca52bc2171cc1285e52b8393142d283e1c6838b141d4516084810b0cb91e2e0c5878a9c73048471c51438172032410a420583be16320fec20503f945060ef81baa27f0bbc1768a08a27b08540dc48999132159c449513ba0463a9a89cc38b118144de04e81bca08b3dcc066809d208944d6286855a95e719a457949d3938e0e4c4e95103871a440a799c39f1e6544ce0ca8370a24b0e1404e82e5054d0086008802100c2019c20784749e7f131423b4cbd8046449265dc6810bd92ec665e8bb1089632ea542c53f1e7e14e24aeca851426052c4ae50ed8cb639040ce90eca26306742af512f8ca61472896c0b7016a0eba876c65b203a43b42af512b87be10ea83fc67120fd38362b58e0ca25315843875127871a0eda706c4f51c19449600981411fed43be35690eea24715dc7f551218412001a88fc6711d461a9288ec38d1cfa348a72bc67b0d5a395a7eec6710ad613d47ee86a4a2371ab4415511986f634d288bc4df09ae033288ac00d1b8d13b60f784eca227195c2809052a1871a0432e82f38b720bca2ddc5bb218541fe3c48dc909ea15ac29786a9028641fa888c19d06dd443e338814b0e1e3a8e751852e9e271eec3dc87911b923c4c2a5400d8f761ee43e087810f121e6c00645358cce14d2713ce9f1c4e1f4241ac8350f7144361bd819d1fd6160c7d4510b847e091c01751098d06098c2dc9107885617c2882c5070b723c72881c56520023a9471a47b1848e0c623ccc66d0f6115ce05787990ae5440633884f50ad63f7435450ff8ad61544752870e95ef29041c68af6a1fb02940e050fb85da43e6090830aa1ef062c0dd4fb19f621aa287acfef1b7543ce31f854aa1e31c3c7148eaea1df181c34c50ed890a42327ddce331f760c2a875c2e904fd43a61ff8fe4a1cf005c0148140a1cb13042c34d5789aa355a806c19d2019438e2b185968f1713d42b1878b1d754386736843ea1bf14f429f84c50b15404e0909012a1bb06ec0de90db8092050286cc0b90b1937366e6868e9ecf19ac7b350d78192139286ac11102bd41968328594a1a703cc10a90d1819213a2006cfb5001a14ba867c66d02323aa2866d0bb219701340df50c989ea158c7074fa986e63ea41b74ec982423b22863c3871181431628290529fd3062c7f450bf8d0242fa861c25f0be13a1e2188e86a1831a0c85fc4310be142f60fa83bc9c07380c34750bb837606fc07380aaa00313cc80050b98ce61a9a362c6c50a2d002e339800a87bb0f7428b50b785da)))) (q (q (ReplayFast.packedGroup 6 0x246c8dd80730ac623fa039c321001a246c039800108e612948dd839d0cca1a3c3e187610f821e6c3dd87910f021954329806300c223dc43a88c505da40a408c81891236019c03081ef07723dbc0fb86f19bfe32e42ce44a58ffa15944054473801a0c841ce8689000e05941aa439d8d0a247a190c007001a01cc32985610ab6062c190891b03ea0e7418d868906aa246c00680730cca194c2b0855b03160c840fa839d05da40a408c909e873b246c2b086650d1e1eec3a5839d0ace221419f880a873b194c2148685073a1c141de442980ce018c29d8870873b194c342839d07160ef67c388928643199448d868f0f861d841de87c10f3618e42ce4073801a216c2b0891b00ce018c2b3853b10910036006833f00e5051e34787c10f361ee43c487bb0f2213d47b38dbb0b2a14bc04284a51d0901ce06280730a4a03042c686650d1e051c00686550ca60c844428f6f0a6a0e2c435885f09e20dec7c38f1310e90c860a383211236199434787c10f3601cc3dc8dc90f761e04000800d0ca6019c030870f119e3dbc4798dff0b2a0fcc265860508e50c9607d84f90a5d0c8634480730a4a1a1a0fbc387071222441bd836f0316067475d88e4828f001c45a4073800e195406280c100ce018c0a381f700e6218c45d853b0a6a162c1c9910d111101ce0a380c30182001c00681f7075e199434787b91b921954062806700c601cc19088850a760e2c2c5910d10bd0c8606280c100ce018c3878389114214ec886858a80e71a3c3e187610f721d04000816500c214d4442885b05da0c945f0902901f60ee47fc832100e507de332868f0f72372445488710e1e241a0a3c0c501821a141ce858d100d003648d80070cca031406080b300ce01940308215001a1bc4000814703ee1a14454858d085107de003868906a9051e003868906aa1494062800d0182163434181f706361bc400380b3042a246c33286510caa194c033868f0f821e6c0a3884117a607d43fb8d0e828f246c34787bb0e9614d40fd82bf0c36000406280c10a4a1634033806500c210a40a388ad0ab6456c0c588890c260a047b444298a6a07ec15f81f519fa343c5e58d290966200421446f1801a246c0038653018a03043f88535071a0e2c3f587ed0d0a1fec2c68cc51f0e1ff21cec685120d0e661bd836e800712cc10b8002801b001c48d866511763f5c40540078cca246c0038859195a1bc4006834d0f1a241c48b880b09ea371c7b387bb0f721f040c587390f121e6c707852f0b2e22140b3839d1c7622820a3cdc70f821e6c3dc87890f761ce427a8f670b2e14bc0a381671c760e62662c6650ca21a3c0fd87bb0c361e446dd8cb388f61842403c06700ca34f46ce880112061a0c438870d0a69003606280070182163465688590ca600343c689071b8e00043dd88cf0e7233123c6c00d018a001c060858d0de2216419c80010a6a194c38688670e8e21a2386c06500c634f418f8ccc894f1d2c382400d818a001c060858d0de232b448d8859094e0034341833b03ef019c032806300c2007400881411a7a33346028d9d193605a44008806801b23a447f86890d0e17041d986650d1e13c43dd87b90f8200343c08dc90f121e6c3c68dff1c9a425429685950b2e0f540e484b303ed129e34483b30cca241c47984f119661a1c70e88850b82110470a868f1ec61eec3dc87c10f021e243cd8dff0a5e14b42ca83d5029a129c0fbc0e103ee1c342104cb389e20cec88a880a91a3000446188998e8e2342382c2ef06b91bc665981d5195a246c42c80070cca194c48f8d39120e00046438cd311320bbc3788c8f2052046409088e30a420ffc46846f185de151433281650d1e40a43dd80fb22d21d2c3788705031e3a5419d88709a73246c2b3893099a7001c48f85610ca63e1a659c561195a246c42c80070ca6247c65985670002321c669834d191d334e6e387bb0f021ce482e88f3198b331408c852107fe237a662ce3b1f0e2282659c00710b232b46628871120e247c2b0891b0cca194c34787bb0e720cec6478f87113238ec08c812119653316483891f0ac2194c176900707263e1c44c4cb39f3a238a656c8591236001c42480c50182019c031858d10b6159c6568cc519661fa40a58339107132ce03280671a72018c6628535063e0cec41c4cad9236001c424885b0ace0314060858d10b201943fb8d3c97a7246c424885b0ace019403180c501821634656806117a61fa444fc16b0b2d1fde332806700ca200442b8683107220d429487f70bee17bc30d81fa8fef018c66986050fed20062e68800906b14d418f88351b8d2166003891b113e21644248da50ace216a465c4f100ce019403180611a7a33346ce8cb30f9e1f4c3c0879b0f1a144c2ca88cb19730fcc26584709967199435486a5063e17344418683126932a62238d90923f246c48f85670aca23da647c80b0ace1fea44fc34f113d321e4618567119d227e003833911060d3440482ed113d24de033806500c632e465485cd1965227e48288830296246c00088cb0cca194c06280c100ce01942c68939113a1a1c30285ef0c361a9488f87d109ea1d1448a83250ab60e4c0ce889e913b24e42b3890489db21c42b38884800f001c276883d8002231a276cf2d11b1001e342867d018a03047ed85610b16001c41c885910b6195429a83870726) (q (ReplayFast.packedGroup 6 0x103a751c0f105553a8634d82031d0b15fc2d54e7f83ca16aa73cc66d1ee939363308ece9c3b197c3308ae29c37192432681df03b614f270bc57d209138566dd869b0b5616bc2bf84d88eab1d545814e0f8cc237ce2fc8ae09b7f1924326842d0a7212ec23b4dbb8c9219348dc4db981d6039423b42118d36138410885ae9b231a0c1994d438b6e184a69ec3891b7e0edc1408ea09a7319846eb4d0fa28a00ba67ec28b1bf1334e00b8f0c8dd712243754cc5899213047ac4cb983ca45f2658c50522cd32b61bd837306260c0c0a04ca585661cc2649c02d004a007c00b837b2159055e27e868502ae14fa647c565212932263388ea30d51321e27886711d3e159c7514c7d80963e825e9c4fd1f112f2e7c98aa780a2147252fc39305e20d6a48fc08f059a46b248ac69f0375241e34085bb0f1a00ba481caa714be0e4c50f40058966001247bc0d100e11ba60e480e10dd11d266df83890e9123c62b28dc90f1e43cc35248e5a0da3cba471d0470b4d1c6e79186268dbb1c6c36e48df97b205ac65848d1804e102a467c37f0379232e7f88298917712dc27348b988ba0962456c0b50192139a088c11102c5227600a889c91530bc41ae48a183d2058244fc087010a306244ec02b08152266016802b060a3a4a449c49309cd224637285ae9113181c02148638d5a16ba42cd08103b606ea086c10d22d921260228140908303b410a483582c2057c05a801500fd201e25f83e7087d200625a84ab0b291aee02d805d064d13de37986bb09ee45a23fec4890abd1fee0bd87f7820a057a3f8c1e702c11fb609090688fd30dd42ad855f09820f84799909c8fc3014c12547c78d5a1bda3d9c37706311e362dc84330be11e1e32d86550a791e0e09e8f9c8ed718742fc90248eab29dc1c98a448e1b370c28e46f585c200e236fc48f0ab11426284853e8d7b014c642456d892a3e92276c7a10f9e165431786a4894f1ab434c44a58ce639e2239c6731c2e38d2211c1d9011a03cc73f441f80b21b7a1e1c4ad07b2107a0e2c0fd038a063a1e0c299046218421dec3c507821a821cec4a70eb50d461bf901886430ffc7fa41f781b601c20a8c5b71ed9053e3388e171d3d003600680c50182163448d806700ca018c0fb83210cce38fc3dc8dc902a2159c74f90751b3a34f46668c9b0e1a0aec294880101f6074c0b4814f04421bd20a8c32103ee38fc3dd87810cce246c00680c5018216344248151123e3e7447183510ff6048474c851509de0ef21a8cf9d11c600044618e3f0f861d843e0879b0f761e04033806300c206240f7859d099611c41f982070a2622a4277916107790546000806700ca018c0308d9d1a7a33346028c9b03f614d440084b3084603ec0e981690ed637cc0a8432183ee003406280c10b1a018c0308321109224146d2891f1f3a238c1a987fb024231f45d780c1016601943fd821502420f0c19e8c910eaa3222190c91b00ce0194031806100ae159c3388da520ea367469e8ccd19361f84019852902d203ec404818903de0c844788f9d122a165c3d0879f0f2237241108dbb1d763a7c1ec86bd0ad90c8629486710ace165c3d0879f0f0237241108dff1d3e0f5435e8f4a83ef0034031806110b607dc0c481ef06420d4c49c43218002233c483891b00ce01846e387bb0f821e043cd8597123e3e7437888f283ef241c48d80c10166018c030880b175e07bc10a834f1272371c3dd87c10f021e6c82e88f31f3a247c2cb400d8232003442d81f70002233c09a880b064224e46d2891f09fe1d1c46f4321920e0314060858d1236018c3358e991b8e22843e085b50f36247c83a889f199907de006890710b6046400e801111e605047da87870f0a1cfc3e08907018a03042c680c31c7622841bd8dc7127236941a88343123e0ebc7c38147833a01ce32d836e801b046406280c10b1a246c0328063003a0044006814102ca01cc2b390751b4a34f466681831a2a03640e390ab0ace14d43c188f080e70074008800d0282246c08c884911c601cc3ec8353113901ce6d287d91209003606280c10b1a001c006891f1b4a01cc4248905028e21c40fb81191c9a324c3e741f7828e1c3443841478cce046403280630a6a0e1c19982fb1d32224a039c00d123e0314060858d00e60314060858d20ea36940598063026a2024666814b02d6220c3e38d1480e719c448d80651a7a018c66680671b3a14a441a9075026a01cc0b580d9038e1ff433885350576051a039c91b0ce23d8a006c0c50182163427f855b001a01cc83a81f700c633347b781a5073a1fa20fbc4ff03ee0c821cec16b1a290c866d28e1b0e8e23720fbd0750ce213fc2ad8f6f00c6333408c8f87034a34540b590ae80e713fc468400d9236159c27f80011132321a003c321000e00340fb80c50a4a03042c68da51272246c03986530166232c4788f6f101208546dc4321800e003403981f71b4a031406180c100ce019448286850d02220c49a8939075e0e346b58d2f0b9a189c6bf41f7800e0034039891b0186030403380650ac207dc3d9867f0cf619f41d784ed1206241c1c68d6b1a5e1a542e38d7c83ef003448d8525113a001c006807306a619fc48d8567110a149406080b300c6085464781f502963292039c91b1172369433e81f6801b001c039800d0ac2246c7ed81f79152159c45d4073801a) (ReplayFast.packedGroup 6 0x350a90ec6251eb1486e2a091670a7d486611e8245005d3dfe1dc875b0eba1ce43de8f7ea42f0e341c589c4a2ef45dc4eb5215822e0bca5e1c0d91785484e1c488a8a3bf183c32e5079800e41e2194c32907511fe611a87f8933f0e2c29a49939326267a8c5c0071b4512ae1c5870481bb12ac06e4c6d98da01bc602452d89ea15ac296515b87263a7a890c66d0cce28fa766c1f51d9939163388e4497df11245f7510d8cc24432747c6051d1d3d060ef8f40978b0dfc5e24fd98cae3f62843c4ad210d439632591de9f131ac47c44e1d81ea3cf2707ce0f1c3923de01888f68f1b1a043c6456d896e15b200dc0270035133634484cc913f020c44f4bcb89fa2f2a0d1c1e1034543161bd918a9fb3142c86241a98d3a06a27aec20d224138363388e0c9577036c7ae401b8026006a266c66709992ade17e8fd8955f2abc55d8567156d09666f882590939190e3088617098e190a7a5c55521c938f60278e3c8de706148ad40098de61c840048f4a8dcf016c0e986e6a42301341f084970815224e25b8892a39b078c7e94a81950247346c2520f8d5a169a8efc6510cb2477a906c13b025a0bca739c3df1ce53b368b08eab1c7d1bb62ca8549099611ec24d43258ace37b2191c38920d9071e3a28322824b15946f640e18c0a11e201fc4f10cd61a3c7b187bb0f721f043c087890f363ed46ff852f064a165401f81c702ce049407086ed1d99482e23c8f0908ed379e6f384bb016a1632904c1f50b2d41b6178901a9e5319c41c58eb520da1aa2088c1111e52147a903c4f3203e152c87bc11921ed43ce87987c2a40b463c1554ddd9bba14728e6d1cd1b31238e47184e70b4d480e38f86d50129466e8cd848d019a48062c1915ca3ff185c30891fd859a189a6eec5a71bba16aa8fdc0f1042947e68348e6ca3ef14fc0828a84864f052c19351f5852e08ca0bdc5610639034e27e8f930a3a0144205802b07ca0f7c29c853f03d205ec0ad80d30efd38be7178322902714147c6463d8b6218f44098612a047408c71f51f387163a7a8f8c1c103720dec8cc45e784c6179c2f1822b060947be35886a0a3db13c4335868a974f05ac5d34bb582d62ed28f5c6b10d5a0d527eac4af1fa947a60288d6d0819479e7368436a3cb01447934eb7862e3ada821c6b120852a2e1c4839315150f0e22383c2a3c706f402481ba9dbb013c02581be87873b741e14d2b821634aa8f0c57d0b5212e429d51df9cda10ea8eec66322a619728edc5f50be23fbe30d85f7057128665038a1897d32fa42a444258aca3fbc2a543598c2e0aa42618358873710941cd457b8af645728ecc02d05320b3409351d7851e0de4154424982720922714ceaf1c52348a8eac38122a60c628e9c4050a4147461c281ba8fbf10c413187de849309243d949c3812213044e150f58ac643d28e7c4db094143960f290e495530bec55451cd950211445f951af8cc646ba8e5c3ff0a453dc61c18f7094bf123c308470994be3a541428709031d331634086530ffa3e340cb8cc50b19472617687ed0f76371a8e3c1eb0b1947161478616a387122430b4f3984823ce28e0c3fd0a4145960528405093d30361bd901892af001c8b2495585a630324a6c94d12aa0e341c98956a37f0dfc1e951bd809a32128ddc6270986185a8dcc4831eb146b624b8ff48f670bd43d951a187be10da7e0c44d1f813a4607a8e908bc7178c8d04e91858e3a428bec5b70c1a17b286bc49321ad455e263843e82c7079c0b14fd587ae11fa7e5c10f22ad3b167498fca84a707a40ae40098012094a2ebc74d0e09054e0a98ec51fa917562eb85d497130e1404e81c095032a045f5844b1b192a06221844717fd28365c48aa293472a441c58a6c9207240c5408389149d267e5268aa5071229fa4c9c993143a0e4c52e4993871a0e2c505496392060e341c58a0c92b7256c4ca899f0726269a4adc993133a0e244d14955929a256c4b1494d929a2552528ca0f14a145d66e28a4c94b7286c1c98a5a9bf30de46fc503d82b240f2037c0d100dd3aee026866107c23aea726c04d1c9937e66fc81e306d9253e10185aa929b25344a7516d846a00e2504c38b071a28228b4c58b21da03328adc0ef236145661c69158952728e4537838915252a5e5398a3f07122a5a5f7c44b08862fba88fc44f1b31445600b802d0819443627e8f1c9f5f3ebc6f4480f827a203a879c7611d69203e1c18ff6876302f405d83b1101d2396472870ea1db02fc05d8091011a45d2857c69d213142ae1ba91808e170244047870a8bd7195432c85eaa13f3cc430a4bcd8bee11345e64bf78b8e2fda7fdc3851ff5425605e80b105d1166e32a859aa103205c05e80bf0c4e02440478614a01302440478616901f022c0479081101e0df48045081811e023483ac37506e13e6e047808d06ee3e6a834c02d00560c12162c379053e0b141b981e30199411e10381351f7112161fe8485093d0ef6330819d21da233c1de836ea0530e0412182a2a04b0e2c1ce91609ff3120c24d4efb89863bea04ccebf01313f5e2b08f8c9d1f192c32484311d1d3e962fc89f88fd71984331886b0fd6048441c42c3858617b210fc217043e0c22394c66d0e523aba45dc49501d622ea70ace151c3608347974f89841e16aa7b3c6490c9a160c0ac853c9e5f1a6c70b80cc9e1b0ac412a4ebb892e))) (q (q (ReplayFast.packedGroup 6 0x401082e106960dfc0e091ad000e018419c805700c6019440487e480cb2cc45a6831f0fd5018e008866300020084170801f04960ecc032806116962c545a980351769015e033806500c6018402b8b4116722cbc59f8b11167a022425680d9006605b40e48e7705762cea1a5c83d0002019c030827b08e9031633080c180420f1c000400387aa000a003c34d004100060038001104603140068dbb00ce018423a806504fe007c06040c58696019c030847500ca09fc00f866101831fd43f0400780420d342fb88230fc6209c495800108ce2014003868d0f761e443c08021018a0304358820f1f1246fc2b08387216a20bc4058fa70b1d202e0108f89041e018c030801d002205045d7880a905f00847c48561041e0dfc7a2857711e6481c48b4001925600841bf87e3000219848f7905e904f0ce401047e38fc6208e1a28020900b19b4334860511011f8e42887e300420ce443e47e3925620f43f188d88feb00846fb80068fc7018403384710cda1f8c3dd873905da00841ff834d11d243e440247e380ce018434685f708ed000601080010fc60d3419c83450fea219c422866d024247246928e9911862314446912312ad20760908e98826f04f409b8f70901305ac0b38b0e8e4b129c329851e8de3062c909458786f642c2288ce6f0d9607da15cc545092104de32d85208187090c7b840218002231c09b80210c0a2492010c2b900ca019c2f78021116a031406180c100c61c6c83986830d020ebc28888091272220c482838d029632d2288c02120e6030c03380650bde031438d868306aa1a0434186531262030c06083af00ca019c2f7861b116a07ec6e58dcd0ac221c41c5856b10be21d42d1860d0ab10ae64928137826e170401088b5018a030c0608627100a24c41a0887d075e0e3473e893702d60ae209bc137125510a61768ec88823360469985c71ae104de2fc85c1018a030c498862711de187409b85611fb623fa1eec13d0a450ae6032806118122f4215bc1bb1fda06e2010c33f004104de86582b88043000446382b706a624ac1ee8021026e22d406280b300ce018c030866d11d204d4874818903de082427484770bee2fea1eec02102ca000406280c10166018c03083dd103a04d48c18e2b1fca43a40c488231fea082448d858718da158c41343dd85aa0f72010c021056e0b5441783dd91b20eee1c28410856f0d1c11a8851056e39c409b42b786a624aa003c00700ce018c0068da30a7504ce1c68fb280430d1c01081370266246c1a984f100ce018c030892b1b8e1eec3e087810f363ed4289811907e606247bd847082670d4c033806300c208240c48119056e0eec49a860508ee136c09943bb89e2019c0308dc70f761ce43c08e250a2e215c1f9860508e90ade0308063031204641a984f100ce04cc26d847708e217dc13d83f307ba170439289388267247446e406d856e0eea010c02100da0d4c09b88b500ce018c29d856120e224e2010c13711fe19b445a851100ce018c030853b0ac210a41048189023204cc378868d0bee0082378c7bb0f721ce46e48e250e1e216a214c56100c6018448d918b1ec604cc787434b80ce0184010c47709b6008209bc6f106961584214813700ce018441c434b826e019c030834b10e20d4c4418839907221a423b48398cd617dc346883910d3136c43448398f761e04033806108e20fcc6ff886b07fe21a2392c0c5018618743138d5e86972214378806700c6173c6cd88ef110104de1a5806300c2062408c8137026a21aa09bc1371f6a1e143e08dc70de30d4c44141378696018c0308871085215840c48da50232220c09b886b0fb204cc41c4137826e41e21a5c91b00ce018c0f7834b10e210a42e785611b4a220c7b186690b2e22043d187250f7a32ba1a5c18303de246c29286f111060d2c00646f180ce01846e387bb0f821e043cd90e310ea3e74378886a9017158429a880aa2230bd488851378232148a865c06700c636866d0852b19a13fbe9248cb49b37019c03287251fde3972105c20b226d32a632d924718070a5c1b94bf580a2432a5f7c28f1f220dc432c82fb03d63a2c7b6436b8cba0dac4654417882e300c6548d9a882f105c5f78bf494c7133c53152558cc2451428d8e3ca4a718bc31d8d5ea4a31a740dd4879811a21e2927c4bf196237c288fc445223d49366ca8d9f088636ba60ec08301123072890c66b2241492e6e18520a49335ec2958d6a9d1b017c2598e8ca48f1434285802ea42b195c90a52458b5e077c2d35243a43a47fa8b6d1c509863db2399c2d522d9002618f82d90566002439952418b7e0a34309523f86f20a3c15346b5811e1ad291ec0b5019213aa7c5cf8b16052ad62b28563156948ee1ba836c9b9737146e58d229a1f01840228d0ea47336c43188d58a46f0ea48468fa8865f45041975235817e12342ae855f1bd6195c30c52339f461a0429e523181ea13aa61cc087010630e2917c65b0a02140c8858f709cfb39f4460522d8caa19642f651a3851a16fc8d1522b851a08ca1cec18b073948a614692278b7e08ca912c66f0aca1aa2717ce2f07714046808901e9c3f387c2a6522387123eea533d15914cd234600988d09d570e2c755439d873a0ee2377c6ef05c944a626184909943328471281ef0e6e16ac6e49128a44315fc81e4eab87723aac753521f8502) (ReplayFast.packedGroup 6 0xcfc3de8d2915411f7e5708f2d1bf91ef62ff833f0fbe1a2435987bc9563362c55847bd8bfe1ef456289670cce32be0fa8cae8f7b098c17d8d5713fa26043de8387073236440868e8f1fbd1ef60fa8f7f07720464090875d15ca1ef46e38f9315e1355e13182fb0bee23c41c383991b22043468dc5b7156123c66c081f51ae11f7e543826305f62a9468d8d570f720e1c2c383991b222a6c0c5810d0fbe23c2694c97d160e07d42fc86671c7e366c69487c1070e18ec3cd85871bd22be26cdce3f0f861d846e68d978c620eda6c5c9391f2536066e68e3f0c6246226b8c9811c4e37344b887df8c361f7a6abcaa51aae1f7c30d8dcc9aaf2a947138a949a3738fc5524ab184c64302545c5ff1579299e1bc91b4944b249478e46f58a0e247a2d1c1190a41019e2d1806706c626a41cd88c906ea0b84555828f007205442db86171f8a09143118487110222322d1c36300ce168c4d489e1144a1eec39c8a2905da0c2411a86f48b472b14512836313521ee46e4828f14ce168c8638ac094cf0a3c0a8861b22de168a510c6370c5240ba3f2c2f504923e440cc87ea80cf2b145148363150e019c4f089a90fca2aac31b80a91e0608d48eb47e5871a19b41d5862d0d85019e1b1801b14420d8c17a801b06f62ab43f28ab9033a019a3f2c7e51351019e8888fa903d6019a529c4fd1bba3e4a454caaf0aca15ac55847b5a46614ea3b5c3850daf02a40de436386c62b0a1b4c3931b921db41b48e34829f052c0a743698ac222a40c5831c86c70d8c5328ac514520e4c1b443638ed60d8c36b87b514c928b690f8f1e8f6b0dfc5628a2913c20e4c75387b5198e42d43e0818b023215843cd81bb063a07bc1078ab91f3e2af236bc3630dad203e4078a2094571ac410791be8ed72b0c556836314ca2b14514839306d228a44f08393198e1ed436b81190242062c1bf8ead12cd0da63148dcc86c72b0c5328363068a28a45628a871b96371431890f286c729941b48383158a3a9c3dd874b119228a44d482f107261dac1d590b51582186c2b08d43248244d414080b306c6028c09c8d1a86d30d141b44a27850218621b4ca27158a0e6c2fb83691586284c4d482431b9a2aac30d83bb04da16dc65d4a2794260ea455589a904860eec054827b04f231445f1803111ee3afc04d4a258d1a3a9c3368a2c933f188c31280cc92bb101c20683e109390da61a38a13133e29941788aab15864484347900712ba0da44d44a1394ce284c5338a8b14a5280631186db097e3d624cfca2d1456284c5008a27144a15ac4cf4a6794ce0e248ac8a2c9a6732d45f0816b1a0d1f8e3f18f589a5713f448f4d018fea147a673c66b195f18dc6944ca985b60b8c0664c85816e0b4403f827e98db076c0b04c53832a0b72604cf9d0a3e140c00f4bfb80c6186200fc01f037d2d4e7ce851f0a46140c280840b16a6013400f4bef9eae40325a0ceaf1c4a08d408c8b4097a3226420548df91be34025dac38903ea41648364b5397ea102a5a6c2ef24452d2e7ab8f7896833ee476083ba878f0e141e346d794ca2b0c5438a290dae278242cd16b10b1288609e8a210a3d2cfe83491e6967b078c8504b3ba30e3dbc09a82090a4616bc2d5804d09320a0c15b48c585ce2312000c00124a92ce6000924a8d6b000435a4879800221e2598c001248d2c4600092149513000471e4a21800248ba4e1c0012431255e0009234865f00041974955800248da321c0010c8524e6000920c926f00048cd493580024732498c00123a924ae00089c2924b000469542f380020bca48fc0012185246e00091dc922f00047404907800246f2482c0011d891af600086bc91ff000474848f380022552162c001058923be0008f2e91d3000451043bd80020ef246ec00122d123660008e14918f000462948c580023b7a386c0010e19230e0008906916b000448f488d800242b216ec00105b91fa600087e8884700042114885800243120fec00103f9220e0008c8491030004799487d8002453243ac00122a521c6000911690d700048a0486980024112433c0011aad217e000910a90b70004846485780024272428c0011c9521160008e54907b000481d483980023b62417c0011511209e0008fd28ea700043a9482380023dca405c0011dc120260008dea900b000477140cd8002033226cc00109b100be000802e8feb00046e147eb80c63db23f2c243066a1ecc8678a288fc737c42fa45ad8002032445685ac8daf0e2433682ef0dae1ed473c8119031607bc8e889a88fc3082443146ed84260fcc37646df870a02a488481bf08f640521e3c0a905510da63dd87c30e961d841ad834f876e0a0416a9032869703ac273431f9b2e362c2a38ce685770de45f7428b851e3d948e2414786f6051c89841c9a2e603a417440c181820da43fe40c589923bba060c489238618542db8f2480cf00041bb819d00ce3e1c09c8ca88167000492386df005d019e3d982f506ee06743758edd1f2242ea032c65d00c7000475e4061813a48fa02bce370b39008600086c91f0e0a2c923401fa322070200ec3fd0a390046000813922a90036082815c800f3f2c0ae400180020d3c0104001802203140108007003a00041a281408003030401086630002083c6dd800c8003000401082e1003e0d2c325837f016624540e091ad00ae382c30b40578166)) (q (ReplayFast.packedGroup 6 0x1c5c5d94bcf8bb23d6255fcabf179e170c5ea4f7b9106185a5fdc4e7097a245c05f8bfa906b20d46034f73a376184a166c2cd05313dc66ca8de3237616f41134d958c2618540488062993b345c603816b199d2fae6ca8d8d08aa2faa5fbc05108192afe2e28bf6906b20d464e4ab587be0efa41ac16910692abe25c923091531774736822723cd1b864548aaf156a2afa20bc6e1082d3306228844719813d9625d85aa9ec713148d04f0d95de2bec2b58b089b6f085c9018f0c8ad315a46db8d5d0c6636ba1f8c65907e13d5e07984e89e8341848644f338f8e13f47c9867d1e8a117c8fb4ee3826a3b8a797c80709353c9e6918f1d8c5a449a787c6890d653c2e80f8f038426046409b4ee1910a3b840174ef3900e11c2120c24112613a262aa81e51d112cee34e837b16753b8e10483850382028c7dc8f6f207e148a770c199167a255276fced31106452a76ec4cf15a53b6604e80cc906b333c0b087fb106a076c64e8c0702da345a2d6c0c70b593b360af8161021e3e52762c43b07d214723f2cf9b0fc90086813802084170df4105410b8a36042a145c37905153b060798f40983b021460e44f78a024702081c10309ed0d661ac86128fd3457c3f442c581160b1249bc505126d0f0e01b83c2800b0af4002488da136223274cc3791d313af6333866d14993ab61f886530be13a666fc8f0a9d2335bc5f184471acd386634086591c3221d2746c051081d3a2e41181ba9d031a0421884fd1509102632e8e930a36102273cc0a500a9246e1fc8401123539de11f8247062e340270cc4330be9247e7ff8505123d04be32d91c1025d1b7e17a86631e4e479412387b28afb10cc695412f85ee04bc8e988748ad3494c91c42df8d623e2470c857f0afa138426c888105be28aa09bc3f30dbd030e0618137206e0bdc20185689cab15847c44e4b8d3a0a8a71ec19d1f5138de0a58a829c2b057c3fb85030a3d3826280851c9bd726044a8838d12bd37a60d08a349bbb078c7454dd587fe1282461c4311185370e0ca829501992a3e74e8eaf141528f60cc89c292c711dc23c842b081d067e0cf89630aba196c65c4963833e157a481c963120519a63348a3c94d72a3c1c48a6a9a57196c17c8a8497e307ac0f3853a8b9f1a0421885cf0be128f6335866d14792f962bb8a5280cf1a240334bcd8cc234aa370cbcd0dc22f942278bf09b772bf42b18af09b4b199c3534da39c323b448cf4d8b8e6e1d047004d298cda34a26c0ce251506059c6fd4d7191f629326abc2f30bd934a6176902c9a4b031c8374d1b80f6482a554caa90665339e05c82e8955b028424e4aa78096013c0e041fd83fa0702545c6b11ba9042e085918c92f302dc06584e892cf078c77948f187f621f2474c5fd160d21ae7c58af490a3141490043c18782185240ed18d109211e23efc0b521b11efe02681c0874b0e8c1d280cc827f174c428412f827e04ba3dec58d03ca157a2f9c0110381174e553851e8b37199c2b28e028b0f12e48f3456987f600ba296c56b211100fe2b3803e8a2f196c43584cd88063e02209c9390a3d0e4611a8f8e834317e41c88b0706720e442fc87bd03421a241cd833f12fa2a842098af90cce1f7c692833513f1104e2fc9123160e2ac42b443918f7a06842ff833f07222b144b382630cce0cd44f08413155a349440e8ab922462992209c5f70f1a420433084fd1f262f2c49c88e8872323c40d0412f825e00ba1c7c69d0b5d06860d08689073613342fc8aed160e0ce42fc892708822a842098af90ad60cfc4be8dc7156214d40fd87bb0f721f0c2b48387071e0e443c887890ec20bec1cc852d0316154470483d91d19104e2fc8aa11562366c673856883430ce42ff833f04c61a0c0d08ac5150e2ac46cd8a65070e161a0d0c51704c61a0c84085f70f7e068454a8aa5152219ac6e385d30f72104c54d41a18f7e145c19f833504c61a0c4bc81a10be6098c33386830bee38fc55887b914e229d4209c78920fe14b4209859a834342042e981a1156229b24bcc7bd0a2e2b9456c83ff09b63b4c4e045d38cc213fc68d8ab7027621f228bc97906720cd428b89db0ba62a5228bc165066a098c3418a8b0a2e17ce2c383871b35161e17d8d57073106861bd8587033a0e1c29a8d810ac207bc0d090dc8a2f2ac471f87c30ec21f0437f87b90f121eec3c086670bfe226c4ea8a7102421fb42788d9b1c1217cc28b82eb070e0e3c1c880410666050c29781710ade107a558c38b1b352a2e76a89fc92f30ce44bc833f12bd25e61318683067e26044b886670d1e366c3dc83870716256417d858720fe25da3dec7bd151617e457f833513ea34a45588adf067e3b544bc4d298f7a34a419c8a9c9aaf04341994d298f7a2bac58185f915fe371c3dc868304c6366c1c3838b14ee0bec2c3907f15e9346e33084ff0a42100c1fd85b711d12ac684085f71561339e1c385868f7b0cd419c87bc91e317dc68d47bd8f7a17e4478856913f22a8419f897d03ea339c5768d291c7604640908f9315c134a60fa87390eb646aa657c12d167123c63de85ff067e355c6b886671a5223c452e89db12be2a6c40e8e991522046427f852107fe2a32478c66711e20e2c65789589ae317dc552898103ea339c68d8af09aaf29945628a871d9a259a3dec3390f7934a6333856503f618bc70147bd8bf2) (ReplayFast.packedGroup 6 0x9c1f185b9077602a476f86f504f609b416d8de1037a377c43887f71f1a06541b1913d1d5a41f45d3803b01361b6438c8237042e34fc2ff8f0c825f203c14c840707ba04bc0a283830692198c2db89ab07e215f454980ab0f6210322bec7b3048e2ad21eec349027a198c09c8313062e04bc14c8bf707c63b3c20383451356049c55a85e3207504be14c838304ee0f747fb87b3063215f409789ac8afb02ac20343f19da237840e040ab85f20bdc32c83831fee0b3424480aa87bb04f409c8bf7182a101a14cc14506920a6412183dd0f660d8c1f88383063219543318a0117aa37845c48fb909cd0fc61a4829904860f743d9836307060c647fb824304f60eec13886590caa0e0c1a382ab2052028c04e887507e21f8c2be88ad133d0fc643a8e19086618341f8457d8cb219542be8c4d15010f7614c831304860d2433185b7102e417c1b183dd0f52141c0088e6d07ce1792283c5b704be48aa1eec8170b6e04ac09c831304860e0c331827b05560eec814809d051a2ea44548a81117622b44cf861085330e0c1a38349068a198c4d582991fee0f7482283a917aa141c11f824706222ea47ed8ead14a217fc41a450787060c641a5865509721b6a1eec2990b6e0e0c0a2834706920d1413b8271063219541ee834b0c4612e42fa434b87060c647fb834b1f163e8477681c086970154052834a87bb26ac5d887b307520e0c7fb89ab0b6e0f7472e87a70c4a188c4a688231d1645ac38b43dd87060c647fb85d91c32015405289ac85330d244d581450cc60c4c38585d5207e04ac09c8313062e16dc1ee83450cc61a0432e85070bba1a2c12f80110162208414c468b84fe387465d45dd8cc616dc18986810cba141c7cd8ce704be231a2eac70b025604e41898317068a0d241ee89ab0cc609ec13885d507521a2c2ee8993142917762ee85868d170ea42fb81190b6e1a0448f865d09de28943458a5114291a2e2db89931ba23af43454a258b6e1a0432e83a90b82176425c8f5922ce256c5d945d5825604e42db83830cc63e6c8fa8011144a22a44df85f722422f7c2ea8d6897bf04642db84ef0ca617d430d868b1b9a0e1c1b7819517be26b2345c68b15c91c2e1a489ab17aa04e41898317028a0d141a4866304e241bc1b18bb107521c2c4c987a68e1716dc340865d0bb210d4299870b0c2616a437a8293104541be09581390b6e198c7cd91f5144a22a454089ab80ce26aa830c25f04fd417e17a8f9b0b6e090c01c8f6d051e0b8c6fc899e8bcb17943085059855609b48be50458cc63e6c17a87b317aa08fc1238ba9207f1ea425c8df123ce17947ac503b84fe38742f74ce79f360c4c18b834504fe339c16387a917aa1eb470e828f1bf1339e2db90a71eda339a626c5d90fc52ece6978d511a3e0ac410b82552406313424a9211176540de1f086109d23147c7c98653222502ae1c180ab009a007a6b0c16d192105161a4814497bb00e44d64bdb9d222f745ed844d1ac12f76229844517b9401e023807e81bb076c088403399222f846bf8d7500660372450c8a102c2076c2d54f958b7e401a52ad17305d128567ca8d649407280c1c9838d14a9280e501838b14293996732849ea00f401c03143eb87d616a2817c577016502ae17c801f1f1642ec05580b51b9d40b64d6901587f2121c26d849a9d5b0ea44a68fed1af939460ee88409b0b032c7284d69824e26b26b1c6b31fbd301e603849a9a5b17142e18d2c87e3196c1f844438886358c6b0844f1ad1110e6b784431aed32363018c8c884f10ac2134a978b7a2a4e8ec8e48828b0d14359814494f329e454f8389148d296605b80b90c4d28662dc8eac940f281c54b41c78ce61a9c0e387d0940f28641c98a0714b11126926911f1b1a11246c2406f989a01bc5f0442787ce109c8ff4749932644843538a4d154a1d2453f4a179526285c1c5838d1409401e04780bd044d0b3630b82cd0c213fd66be8d510c7635d27bfcf7f1611110e2218d669ac711242228d629fdb17fc4bf4fdb9aca2f842298d7c97f70e6c3048d7c853322b427380cb05322fea2bec6550af9339e0658ce697672ecc5f04f8b85ea21d48ec8f8a9fa710e43978fa301960f027e5c0c7016a0ba27e2d16b1dee0dba7cacbe1088e35aa7c7c43f08e13e2e32c8e4910e93e0621586050bd53dfe2fc8b069ef7267c2f74619897e1862113c5bd1b2a089c3134e49890e185a6ddd1a700c5357e859855a8f9716dc90e87ca922f12347a943d187a2233a435c86b1c9236ea47fc8ff122e1842641c80707c2122c274846e990307ac29e4c7b80ce2b0a55acab517a931e640b8ba897fb400c0314ab5956a10325d9cd7508a235925d6c54717f91e9e3d38bb3088e11446b447a79ac62f6c2258d608e2f1e9c38b4ba98b6e1bd23d3cbad0f4e059c5d446f587921bd401742af855e47fa5d6c16918f231ea5d4cba9175931ee6408447190531e60b6816b18f2111c63d4cc18b6e4432613c02b081930561f283e3005600b433181271ef6175417a91d88dbb203c203423b8076025436e823a974f30545d38c26980f138c6f884b920f52fae243849a97bf121c093849f013e267a5eacbeb17aa113c2288c0697ab2ffc2298dae979f415412a82b11abd2ece5ee844317bd1f2e3e586168d0f1a1c482496b899e25aa5d8ca811be22f3a38bcbb11982))))) (q (q (q (ReplayFast.packedGroup 6 0xb1236dced5158d1b168e2916d09211a2e3308df68d0f32e42c64625851e0a2c83a8a670986314a2f7c28f1eda37e44cf8f728bcb0e1c30d8a668bc7028c8bf45e182621efa2bcc579091a3de22eecf650b5d175630d8cb28b73068c554401f802a04ec00f457d8d6634e2287c29710f913a623385a685bb21445e28385122e24dc16e82890545125e08c8f9c88870de414783588133026479d442f940e284c20d890287d7267c12343e98d42070410486b287bb02d486843db813a33ea1e0c28d06b10dde1bb865c8703472c80187f486ef08cc3fa434b8b6e1f8a1a4c80722ae1852120c241005d0d1e32c8b10866b13642d74319816e13aa18bcf3f24150c56058807e8623283458442f995de3ed457142f78c2618542de8490859b00bc49281050a790a664b5896484b7018c549802e848f3654047806314be00ba121c46b0a3908fe26491fe82bf3bcc24d41458bf22922019c335006504e653c8a0914b504ae2449031126d045657b8a98818714147eb40ab83ea015a01dd04b091247fa019c03b00660d141a480ab0486030c5828b0914a20e0446087cf0faa1d2c3b08aa314fa34f452540c381560e041218349007600cc1a290a301863dfc5528a7f0d1a1f0c3b087bb0e9634f452640c3806602ac1c0824300760d1406185f90c3a264c1d540c39206030c851868d0f761f0c3a587611542292469e8a7a81570d244df803b00660d1405589c08187366c55040ab815617e44de40aba1461a343dc8dc912b623044de409b816e29641e0403b869202ac1bb8f9b00760d14331831501560bd41bb8f9b00760d141a48663062e04e40958063013600448168d6281570bd41a28243051e00e416d8e98813747d414b825b046d01be8b58fa903ce0dba019c033068a417c4c9834707060514019824306320be401d829902be205c08a8625068a417c1d4865b0caa02ac3028a01018616dc0378931085617c4136826f0136258c6dc84e90b22208c68f8c91196a2f84683803d07b501be22080a300ee01ba08ac2f905ee195412185b70c0a17b47c0826d005e028c04d40ab8c0a090c2db83bb078e02a448d826d22fa127a019c80f015609d411f834b00761814019811508ea3bac35e87ca822b00cc0558247007609d4302896318fa205c1a5842b085e217c8bc84910f9500ce33180ab047e0c440a28383102e09d41a2834b075216dc01d860508820d2416686a10d66164426d847908ee125c0df8115132600ca055c34b028a00ec2db89ad07060c6417c82f715263fdc055802f00ee39e21a5c663068a0d2401d814507063e6c18ac7b3047e091c4d68fdf1dc24054359406fa28e01ba14cc655086234aa11dc5b70c2608a42f640f581ea295211bc36d046e0eba08ac6630856178408a885e846f0db40f18372828b00ec11b881706260c5c283801108560d1c331813918f21fdc1a2905f07520d2409e81190b6e18140a2807b04f209bc7bd809b205217bc2f881ab0362183432986650abe07b48d78a190b0a167c1f9834a828b00ec11b881706260c5c28380110856198c09c8c7920be05142db8605068a0d2423a83e31d260f8433286170c220a0430d85e304fe0b5456b868f0f7237243a44237935a05160958139027a0c5418983170b6e00ec3028349068a198c35088170d66136c80a801104be08cc8fa82930a0e08dc17481450476136c08c85b705320fcc23085f10cca0d2e1d48ff514a2285c503868f09e21b1214cc4db093618342b4423b8c0a230a11bc0b5013e384424e84891ab505162db825f04660a4c875412f9b9242e201dc145069200ec1cd8609068e0d14183812f008609e413a826f013608dc3d983a912b634846a98d3118a2085c11d42378086026c3048663062604f409c81810de626ac03f895d016202e48968a590532256c221823708710a6609c812b00c6026c8fa8d69002108de1f5843c825f05141a4803b0c120d142be8c7b025e08dc121824705320f741f483be846f31ec1c186090cc61ecc18c86590532143c1df8de11f721b72097c383028a15f47fb8349007631ec3048663025e090c18c865917aa37843d48fb917123e8c4568642825f0e0c2be8ff7068a0d2401d8c7b073618241a5823f048e08dc77083a912b62f6c7a3812e846f2f543d485bd046d0d2e63d839b0c121ecc1d4895b17b604bc25c834a8afb0d2401d8609068a0c5c09e8139025616e42be8bf7222a101c1f28487024e185c8ff8a591b7a12f413f8edf1e7916e60338363119a26ac3f28039051e018c16391ba8afb04ac09c8349007618247ca8bd5046e1ea2287cfa31e0218421f4c311047e00ec0a283490cc63e6c1f48407113a3e4c34343e99f36135c24991ff1cee194436f43dda2563e4c76742998752256c5fd42379f4612e48ff412f97c6359c2288d76807705141a38349007609f413c827504de0e0c021812f03820c647fb8201041a267c916412f8706010c331804503020c4c379813d025601fc0de85a9055626ac09786dd222a414424e412f9c9e11248278f590bc20fa47ec85330a1d026e1c082aa807704bc121838300760c6432a87b3028a3fdc14c82371402026c1dd8fb9040232a211bc12f04860e0c01d87b3053209ec1dd809b96a6101a01dc12f04860a640a28383068e0d241a28663060e0c4c09e813902562fdc2038ecf005a) (q (ReplayFast.packedGroup 6 0x27ba30cc391069a269430c899b1b8a1f0c3b089f71381186619f8391826e0e442e8c03313190e4609b83910f61144e2798f0a872300cc09b89eb13fa38fc3dd87910f02199c42a838501520e444f987052072186c1f981fb0c32144a1c8cea909e63c0a09bcc7b0db604dc2e8874902320e444c08ed515c90e468118e3f046a1eec3a58a6c826f31ec14786db026e2b9433383c7072223b436d8c7b051e179c1bc80a9078e28f40df41379daa1f644c08119018238fc4bb87bb09e61e043c881370a251d2647d87491eb531ee4a18ed5136129b61c280a91abe0f1a36dc6db12d917464ac8ed514d916ce0d08ea70f861d847298c7a883b10742d985d09adf3e944fd4d6981b63f0c01a8ec69acf158429e4d63871631ea662c38d20c51ef626384bd08dd0b0e05b82c705851dbe3de85848df31be43b78f2a8abb15146ec4179820a01140bc855c920b0bb46c58e24900b17e44bf455d806605021e8c48922960dfc06290ed0e0a12f405490390a1a1a846b191c323fe0a3466283d1120a0d1418243d18912490c8a580a907762f141e888050ab9358e32c86510b7e182c48283c68e0b02a481c850d0912424c92086150cae1964325865105121ff438289050555357e0df82811b051b260ce828f0d91355601989ea96632cc48a8802e8a1b066c28687fc9aa708f478c4d1d83be47ea669c7371c49296e11e8930913b0e1415582a30146296a3fcc67b0d311c168a588050ab11b2615d86c8873b0e1404e8ea317110d3e1ce81191c761cdc39c876d0eb60d3c78f439d81520e147dc81bf03de0e7236bc38b01521b5c3ad87390e9638ec68e87048daf458475a81ef05aa1b5c1dd818b0ff11f9643389131dbd0b4e4108f6b05a61f92449c4931bb2224c6698407113a41447ce4817902e267a4fbcf1d1b95045e32b8659022d252e4ee894b03ea27da6a5c03313f935262a285849a7f08fc2ac4d3d82761fd2515c20f1456382c467422d845a38ea698c14b203611cc3a285610eba35542d54d2b8c06458a3d2c4f50ad61e92468c2ed071a3eea287c1f51c710e0639c87810616191477442658a56333a009c3530c06004c32984a70d321a7460481bf032a08548fd80b701e648fc4d686530a0213f432b91cb1f9a2bdc82982650a1d004e3298d2b017602c40098025042a46547f2869d1de20e044684d2b8c06129a18ac013062934862b38f2899f7194432c91a499cf197411281130d7912b602f8089095a1b8a20ac2b10829041e0e081bd020e21224b5c9390a41230e5ea8f470f511bae7c886592389067e1bd848911861bac0cf864d0cae377c4b54b3f967e10da65dc135167608240e045d58f761ee43c88dc90ba90d9e1b3830499672b64517838d15192ef68a18a59177a189a657ce3d0b1d314e14482a897af2f5c6a584471a911f268a187c8984f070462981be802b005461343ef87de1242648d1431945321634e818d037e07644204c7d897a189a63dc1a1075531e6260858a98b70e149024c578aca38b480f4c5383b247ea628c4bd23fd313670b80cc986712fc3214c2993b607d44a44ab9958a159455c4c15a2e63dc25fdc1ab054d2fae247823f12612f8e1f99038884b13cc2124bdf9da6452c1f9847b185118662778fd68beb399427143a38b6e267c06686190be9018617d8f6b1f220e8c5ed85ef05c601825edc5bd0332018c4e180a323ad133626688f095530bf45544bb382762fd42904bb185c226fa588c10d1abd00ee01d8b1115312d4e17e825d044a3fc4913403b80762c463fe819b1f292bde00e887d080a04ec2914ab585f63daa12ccdf104b2127a554c23d23452a667c6909323861ff43ef81e50d692a4e27f8d5e94f33e34244823e82f705ec354424b809e092a52fc0b909ba3e3a479cd950c2e130c4794a5b851a24c200fc0a3003d29460098027081a469a02ac0a3048a01dc201813b00a923c6478870c94330dec7e68a19101d289624383f9093528661fe8bea8a1f0dec00d885b0a1e08da50ac0470819284e2068bf721f9283639c874b10e123a605483851f7223a40de4a098b6e267c7434913814a244a4d5d21103ca25aa1e0c5bf0781246e00e83851ff63ee448d812d10fa270c14683c692d712743088617013e1ad21b9c19906e508fe11f861092cb121c017495d847a091465789c292af3afc47b40c586f6230c32b80c4926344d4059492589ba393a1a8c6b106a1247e8b5853c923704ec87e49178fea0192474c1072319233613e846e8c4b189491f48c7824e184c14b802e9187122489840c58912424c375819d033e03122aec489212615744cf91fe8abb12240cb855c9153041486e4875a24a2202438ce3b21ee1c12407c80f1109217e61985cd18b520d66b785cd1a61029e1bc828f0072475c2f3808b014e216c4468d8501d120861478236901f0a5c44647e38c3605422eacc8f0baa40d2060c489238a0a2c32b80c08f9711ec81a45f3860217ca3dfcf6b18ae00e23d9c5450a8105160d081448f6300cc4f247a7852608ca3a4c7d91bd11c5e07784e68e1723a456245f38b7e47d22f3c5bd1c910076280801c820700cc2f3405b80b6040a0fecff703f90e0e1c185f28deb0b1c64246df80663c121dec37b07790b7e81082de8dbb1ac46d140b3a04e02ca060c0c10dd50c963388324858b02e44ab40e981d2) (ReplayFast.packedGroup 6 0xd646de86091cb1000606980270cc238ac0ab82af027a0e1427e8bb30a3a04b4288835507621a041b1889900020b721b1c0d3070a13f4330868119820f04182402789fa147409682af070a055c5d98e2b0046034c1e6820b0fd2009c42b82fd1dee0e848108f372301009e27e851d1c562ecc1df812d004e0f7c54286550d023f143c586090a7612ec1b143cd870a006c17e83df150a19541cc8bf11f51089e031822705f90efe0c0807f01ca06f2157cf451c563e4c06984fd0cfa47dc1ef812d205638c41c281571766008c3308d390d5a42bc44882fd15123fc41e389a282af38ac06984fd0cc202348b58f93027604b40d582af0cfa3d1429f83df005e2a240ab4363877e019a157cf93034a06ac096813b011a008c06983850cc21a8403184cd0d660f342be82a7055648fc4c38ac3051209ac13a827706c6138c07b878d126e373c06491ff055e0f9c20b44cd9f2604b4046813b00c604f40d28e2b01a645ac3308f4523c21334147828d060a00bc56188c9220a0aba266ce2b01a645ac7c981a523c21a2c096808d0276018c1c281ab004613f415386171b2a45cc42287b51bba324c2bf8868885b04ec09681ab0afa22421e0c2250781089e1f091c48047034c3308e2b1e8a100c1138e810a1200a4011810f1751089e2168f4508060fec79684fd0a3e04b411384cd05fe08f416e457d9d860aaa216c42d070a3e4c7a2840307f63cb40968511044e1334146924105fe185c2618de317f64612216c57d1c56034c1c284fd0cc219f47c991f7085a2d0411e8ff10546378c9204b41870a38ac7a283fb080640ac0698f3310fa2bce01280231121220e01682ff8b7e0bfa113c025011e02f480e8227157d10ce0478abe85ff0a3455f42fd805e216c67e41579fe23cd2069c4fd00661dfc17e82ff1f262f2c0698091110600bc1f381571d61034e3bf865905fa0bfc5e58ac30d0a185c047802f08660fec06948698aee21a2219cb410efe196430b808f17960bf417f802f17a62bcc219823e96832f2c3bf82ff00663e4c27e8eb09587259430b808f005e0ff488449658122259255fc6132252185a3bfc77f1f25261e170900f1385224684c802e8eff1dfc096813b0a212016291851d20ae34f23dec1ff237d19a63348f208f1722041b74669898a3d0c30087ae881b103402682aa88c325241168958879326144c3839313210e3e0be810f07910d2e1df912b17a90c863de91fc856f2bc4538838b1529094e341834a82e738ec53b4161806627d2080c1bb056e0e3a003c805006635bc0908ac31c1e04647c98161000e0684080835482c317e40a2814b15d9001e08c839b100a00cc6b78121158606840b0800702e601a45e4417383423e4c334880502e61c0474b4007900a00cc6b781211586383c1cd811903de059c0b6800704a606847c98f9d08c20684402835506fe051457f8aed15f21e2c0dd41619f2645ac0b090d50372474405a83210a4111867c9851f0a464354230425383de094a230cbb704de1182129c9bf1f722b5a003d0811f26147c29184030ca6195c28187f51122068412e8b0508c2001c12980c7019216a478486270dca2afa230cbb719561184562c5c7198522460198e15176e47ac4484ac39be62b8a402c80512f92af627e91f69573014c36f4ab39d3a29da555c033020d22360cc85e700c622346ee861286ab00cc1aa4a8783421a32532c4c90edd0aee1bd84ff1f0e067406282bb21991abe8088e248ceb1ab4357441d8cea1072476d0ab11d90d9e0898366803f0e1400f43db870a0f6a0cfc19f0189188e31191b89453121c64142278b6e089a4f0cdbb135926a610b8bce91933ffc81745ad817616b2213c5bd084d14462db8f94882b053c322910e867b00d4288841482a30684753406791922a1c0338a29067a019c51489a902a229924d4cac50cce019c51481a10d1a1eec3a588c9150e0d144f0913b1352331a19ec33d1585019e4648a870636019c8158ac29353046411a89a914da2aaa464cb87157a23245628a29168200cc4f08b8f15662ae463b89a8957315847f58ab898ef41c487882d5046a0eec5554b8f871a19cc2b390710c7237b25c3c8c900ce2b0c5a089a906f234d25a0ca65158a0e2c4d48aab069e00cc4f048c98066278456289a9155623245608a64919323240304ac187160d3a0a8c2fb16822b140d086670d1a1ee46e483870756230430d8ac102a226a25a0cf6b135128b63a58a2c8a271e043c8851290430de441044cd89fa1332357c6af0271217e42f8c76947b2c7c5c78447170d27de7a090e2934722647a6491da07213fc7cc81ab0ff91fc663687f107a523b6440923a8fcb1a84327836c850f0a1c3f2450988621a042848e808fef1fdc86a85208e931fdc86a8ecc8bab267c0a8439f8086041a149c375050e0e7c1b8425b89e61752095c50d091212748a5812b014a018c12d829323851b6e3a488ed0c320e4436d8a351476247408c89f68db7186436d8a9115ca16cc1c38ab513451b6e0d080330c320e444fb81190fb21b6a4fbc0a9070a1a247dc83e9041219343258a990b0a27ae4358b9891db1d2430c8033015219b434787bb0f021e444fb89eb0a2623b24fbc66d0d1e1f0c3b087bb0e961ce405488fb1ce22d0408c823514da475c52e48ed93de27cc5f18dfe8e930d341c846dba3da))) (q (q (ReplayFast.packedGroup 6 0x1940408083034607640c981c1070600bc08c8d0f003e04c40cb811304ce1cdc5d3817285430ca417f41fd84d202cc00c80650cbe459c2a0849107de00ac17a81a3212e01ac17f82a103fa22c2150c2a111c10ca61238083059631742958c1685ff020c6278c49182214ac47e89090aca23e217ac2690166006403280850106307c6108c9505960ca460d42cb8d46091c4908563123109a600c80651bde09a406481e503be07a460e876b24361612134c0190166019463c8def0cbe30747e782830cba162c0418089099213142db8c6718aa249c7aa85c3185e09c4632419b8106021c6218c3f0d4630da059c06501660204147916d17b6227a059c081247e0a3c44f8195195100663648065070a020400c80b3055e121427f82cb1ede39040cd802f0afa0b546138119027a065c44d841713ea210c690884a832f228c20b885c816700cc00c80650166065c1c280810112020c043848920721c1424e8c3b116a0d4c47440b38912307200cc065070a02140418087116e006460c919707da306a00cc0b3003107f6490838b14ed02ce2aa806504d1006600c8065010202cc49b82890d01006600c87df016702e405b819b0166019404082ff0ab207f41a4828d06c2069417182f486c3123c04089c307390d261c282a9054e3adc61341fd8ab2123c1c2865f03fa04c4498857d051a49046f1836105510bfe032855704d302240418c60848f22ac484838b1129006603281970102022404180870032195c2a985571876318c32186110512315440b8c7d18be0d4c0868215182630942958e828033020403282ff0032065c1c2824702620fac13486130c220a2424681fc84d30e1404180870b6e249c21382a9054e0d2461c8c4304d2173461544278b6e249c32f8dd7070a022404182890c1e07f42ac8c67098a31542e1869718c90fae0448083010e205c1f58c3b0c1634fa1f5c48d0c1a378c15342ff8336065c1c2851105fe00bc2be828d248245cc40b8f7285ff066c2888197005a0fac5f542478336065c0598065070a2c4410a81c115563adc04080890106314c066848d182630945d2816b12d902ce032838501020abc27f8f6f0596065c0cd82470ab2123c24682ff09fe0abc7b782470ab20e14165819b016e02cc2908c27073a15f435e40b389fe156424783850cbe04ec0598511051a0aa47b983618cf62a2217fc385042a03340e0813b085a14448b94247870a0b2c0cd819709fe1f7c7a5876f0992085492081c10276091a165c1bd063a077c5494113810a022404388b1121a29dc56f8ce91f2d0196054811311c2019446b82a1810a022404382ff114901961c28065013a028c05488d7010202140438f910dd60a3c32c83030ada365466c837111e6202466b859319b9044e032811301520d8404e80a9010a021c36488a5084e122c66c8ce105420a7c165919d1139122e0408085010e133c45f88e1111e3e5c3a887d523e62304469892710a21804504442781520fb6470838b111d0d862b683dd0e59044e05488d680cb019408981970336027405185110c22185c14686b51261044e05480850112021c08988d7114a238417fc88f11aa387c7cb4267810a021c3b68267115e24647cb889684cf1db43c780850112021c2a6854f06c2228a089c06501460664081c5112389019603281d10146296c08180a9022623840e8806b010a22dc44d890f12020e2c880406b8346150432f867d00d6150c1f780c904ad044e0548883035602740518081032a06642ea87eb120e3bec59c8ab5116e24cc042887f11d6440c487410381522b4a032c08100ca027405180a90d9206540cc828f0072175444185111829019604086c503a2069c04e80a301520e1403281030226392c75c82ff126200bc2a081a309222afc6e980cb098616dc64a8cfb0c0e249c133886b1a81040e0e8802b0b7a109c247848b07da373c081860d084e0fb464a85bd0c0e323451440658d8a028c3708693006600ac04083ed0cbe01941a090688207031c32f8d951ee619ec08186030e351b8604086c5242207440d380a301520e140898e4b05fe24c4017854103462afc6e986510a86021c37042ff813a02a417f9241032e123440b8de28227069c05183850cbe0a34307802f1ba6044c349865c8dc30d4c0218bd70dc2353a362c65f1bad06a68d981a88d1730c463a85cd18b106a601981a88d03020c0438c3c8aa31a8c41b41a9901a34d41a981a88a1320443398eb283530dec2848551103e06a43568f931e8a06cc0db81ad0b5e376460e455186f6207c0428089104a205435c84170e9e04643ca8f9d1052154441b4509901a1f9c0908417102913368b6828f10e9105e3a686b8879f40ac49643cd924e020c04383cd079e30ac616860d0b8630d21e6c927079a020c0438c410c1a217a1e7c0830b8a171c62e860d18710f3604480831e3630ba1e0c3bf24221af48eb43bf851e0a2c3758ddd0c290e8632b850309fe140444186c5003e00ba1b1d24105eb0e1444e8aa712610b4e17a82d285770aec7cc435989361284052896485bb216c0324173929238ec4ac415782e627d2013c3df1e99000627e851f055e13f41c28157176638ac0698661025a1a842888355079e233c000823d0542211430b400182ae0e1406980231c560abc27e8bb30a3a009c096851106aa00041d8820b05ba) (ReplayFast.packedGroup 6 0x98c19f810d1b2101d603a85e10bc5089633082251572092c290401980323c52133c0191cd1091e00c86e6845f00642b941fd80321ba202dc01900b5072600c8e6a835f006420f41a98032422a0d1c0191fcd066e00c87c4815f0064057419780321dd20bec0190dc5003e00c800e82a300643db414f94c629da098cd431609044e6c291c6816704841c040898d361a7c1e98efc810f0cac087817c810b1914644408189123eac48e850d09fe45941fe8bfd14f22a645e68b31045e470a032c28f0b6e17542669132803f144c5ef87a11ef9006600c801f0f7604c201dc1a10d21007e01980650032065c040801f02a22a1c17d88f50cd61dfc484401f810a08d4418808123ae00e40cb803b0766022436480a3010e00ec1d986c911060b541bc828f003e186c16382370cb24714422886d198a23d2044c03b0766029a042c0850e7202ca043c791003218fc3368112810b019439c801902a22a1c6e0885c80cb00cc032808910190196042808903461ee46e48033051e00ec00c8001109621743358065070e0e3455a883a810b00cc044874b00760214043814e811302240cd40818e960202044c83100760ecc364803b03461f0c3b08739011208d43df865b05d6196418584430b45022639c87910612191404280890a9e243a0d1c8eb032f065c418419b8e961c0a0cbc089010a1e447af874b00760ecc0cb88d50d92223c35c8033108d065e04480850f223d7c487874b018200cc040414f907e3e5c42e401f80760ecc1478a670d92007a01dc019007604c634780190cce24ca089c0850112153c43b40b390fe3abc42940818e06214a01dc8b700761eec41880190f7237243a5808110fe24cc33680b311360a3c03283870c4a02a446d40658d4e230403240b3810a021c7b040658c36350c493403b867222da00fcd8505ed006649683cf03520d0401980650076007c32f80810166006443d89f5026219f41a9880302262b7c27e8f451f26174c8fb812d07be0b72089c08501123d7c5e390fa8033006401d806500660d0408980b3921a21dc426891901660bb41a987ff029e234447c811902423e4c4734113902220dc1c6811282630214044892110f643fc47e4113810a02242a68ea5235102ce43b838d1231020e09088d080d7048456f4065803e00640cf881a803f0d0400c8815003220dc00c801f00d6019404280871f2e1d443ea874f0f2a02242b0808310f615348f988771ea221ca041c561010a021c7cb87510faa1d3c3ca8089105a15347f088291ea22092035c0850112222c45e88b110ca0e4c74a874f0ea21e543ea854d1c6a456c45785611ea222aa032c085010e142440a401f80ca007c2b08019010a00cc01d8815101a044c812403b8032206200fc019105a006441b8087007602cc00f8083187e069c67f806b111607d43f78343075221841c68d4680d702cc043803b010a01ac3388eb30682021c0cb406b810e02cc01d801f010630fc0d58c8b00d622ac7c988a70262065e1d488650726351a098c3370686210c09087f280d700641c5806a82270214043882d1032205441b81f51d661f9c3398343102102ce00c8837105a15944148489103501ae042808706be1d2c3ad916103ea0d4c3f34065803220da01dc01f003218343078065007607242b481af0cbe1a5c350403b803218340358065105a007c0418c7518d6133c317863318e6311c8b882c11f96005c303860304ae356c01d88be80cb01ac307860d003e12dc2b6808318ea0064114819701ea311c3188c730166138c03284ea8167020c0c984630d16249a035c60f00321834114801f00d602cc0898131032f48f40c989270c3a24ca0c9c67b161504c625b860f0c1a08a432f8257026219ec2f686010632232a098c2570c1e36a4306865f0262424c0d18fcf0cba19f4165880705fd04c612b860f0452197c4bc836b0cfa201c34a83cc822702cc035860f0032007c32f811322e23f2c11782570cba19ec493861d106d044e00c8da90106044c3198c448227020c2a88c4a816701ac3078019003e06ac0d3856d105a072405981a71a2218cc84840b38c1e18340e4859301660d0c84883a9076a35d2059c5930fb61f9c0b68bff111215a2035c0190c1a007c416806b034e15b468c85931b6101ae306808318e1019605b90931ab5007e00f860d003e006404280830c1e019460f8cf30ada33b40e4863319bd019600f860f003220b440d883721261594414401f810a021c66d401980ca020c0448c6104d202cc00c80650cbe020c00f80cb0192130c25f83ad0262044c0d18fcf04ae120c307865d00d619fc33d82ff124e36f4194868a803f09a4059801900ca007c098889f0106021c0408967186e066c1e390331952064c0cb419b810e020c44f81a3181e30fc2a0806b187214ac1234197890e270a098c065113e02cc1c281311d720a9a098c06504d2066c499401f84d202cc00c80650106183400f867d0cfe19ec1d48927100e36f4089868b03460a8200fc0b30032183432f801f1f0a044c7e7825723bd044e13480b30032019404280890106307c6108c1b05961a8c15788bd1146246447a83891ebe221c3cb87510d720cdc42e401f84d202cc3068065070a020404280832482183c0fe8127232e007c60f8c21037e306c35181190022065a00fc3850cbe049c92080b30032)) (q (ReplayFast.packedGroup 6 0x2f600691fd16f62d7c0f48b2c816300dc325861b0c2608a405e80b1056a0012058cb1716322c4c0018b14800b02c403886cb0d9e2df40028b8d16ca12d40cd400580b212cc002819703ae2da205ec00d16e22dcc5aa800316c102c600680db01a22c8a049c00d04fd00c6020800d0cbe128c25c84d500ce18240f08b1f16f22dfc5cf803101aa016415981d70d6d023e325808f017a3dca020c69f0cc2198c25d8041016202ec05e832b11b901065cd8053012600dc32f86090882010412d8b1b16fa2d3c06d80710da61cd416c425b801a2dd2020c00d16ea197c30484631716014c049825b006f00dc58b80411625096e0298b591016168432f86090882024c0f48b270ada2c6c5c28b9101b601c41e186cb0a4a1d8c6928545210d07a632f86090882025436c86cf11ee2c6a049c65f1736119c304405383d209ac32482770c96014c04985f102aa08463258c510c2107a60068b750c6e07a2101c5c7160907a60f4820308c62e6a101c1e904ee11d20f4c27700ce07a40f28b1e83d32e1403381e388a62c6a0aac66107c2124c20740938cc21174767400d801a09e458d400d83d200340aa8df104060964726910903d200340aa8df104060964726849b0126078a101c27b0cc2003420381e500cd07a613d8b9b001a019c2268b8a83c700340aa81e31172019c13d81e5970a114c5cd4037806e00d45ab41e384f20034033827b03c304a47688a3d02b305645c18b1882b311142268b1682532cac592844d1619003614d800c80eb19243278eda801b09ec13c8b1b001a2d3c03a800d0252055434f816b02da05640dd810d165d056603a800d025205ac0aa8b430d3e1984331810d115104a65cd865f12fe068477e82e11285003607880750c961924327865f04da0f2c1aa8129040245cc0068822825303c4324864f23f6464c15781dd0665003650082e91ee617bc7c2800c80eb01d406480b90196192c09488ff1c4504a606480b90c9630ca03ac34d0c9605641088a5502b201f432586490c9e1a7c34d82db1952080c4a7882b03d207940c4826d04e601d40de812924523f2401791071ee5056632f8159195226fc0aa86610651056619f834d00fa05940aa864d04da09cc0ac875303d6078c2ad886b03d611045a88b1d16d22d6c76580350da105660b2815502b22df405a80c70c9e1a7c4c9868706de2c745b48fbf10f22d145e18b5082b30554326856122ba21aa0aac155067209b412d864b0c920f340aa864f0d3e056417388c482b30ec413c825b0c9617dc85f8067066a48f45ca84551635055613d825b0c96055413690be82ab05545cd80670cbe17fc4df415585b6056412d864b0c92193413d826d04e609e477e878d0be242fc0f0843519523a8491e81550a7a019c12d84350cc220bc5ea8bf703110566161815904b61924327864d04c632046c842c384b6192c32483a3017a032c13d82c28747096c32586490d3e198433183a301e2098c19f8cbd019a0f3621a827b0be10e8e1d181a1076309ec5cd43a384b6098c747806704b6192c324869f0cbe198456b827b04f229442f8878d0f5a284c5ea43358d36386c742425b84f6096a173d1810761096e32f825b17622e6c173865f04b62c1414d86490c9e1a7c326839b1efe0cd413682791dfa36fc6f183371952055429e8cb90b0615d45078b630b8a2e0219bc65f137d0cd619a82db05c60b9c14d86490c9e193419b80cd02b23d9c81e857523490cde32f839b04f236fa19ac65f04b626fa173c29b0cbe19345cd839b05ce3bf4910833505c60b6c47743358cbe0e6c32591730d36379419a42e78cbe2e6c1cd864b00fa3a841088dbf1072378c309425b85360e8c5cd864b22e6198432f839b04b60b9c1c886350c523a846fe8867172d0b9e325825b0c2211ec8b981a10cc6197c7bf81451c1e3e9457f833718de1ee43e18af91b9206a449b82e71541096e32591730342197c7bf8e0f07361a6c3138fb7098603247a9904915f2096c57f43a38bf22e6a12dc25b066d0a6e32590088497019c38585fd1b9a29241c68aa083c31a7c8059094801b42043278f6b067e092c006826d0c9e3dac32591730c921a7c33086630666041486e82e303c20f32006d0810636192c8b986490c9e1a6c32f8661036208041068823034a128c1d18f73053609b4199800d02f209ec626839b16fe2c7c5ae8b6b16562d240688a5684970cfc840864f1ed6192c8b9869f04960804106882307463dcc14f81bf04da0f36324864f066616e449b810c8747192413d8a008497420432591730c92193c34f869b03823ee40dd8b89053e3dcc131824b074623642bf85ac876b19c41c98e20803f159400f43ad871a34c204ec09d01462ad417d83a51f2245b40cc806287033aac0f78380871337c432185b721c90e0e27985650dd90e061c5887086d70b5c0d4436180761eec39c898d1d3a26821afc30118050cde851868e86573ff465e43298db626b2007c61f001d0c66328865500720a3c6fc916d19510bfe6d58db50a8e33c217ac2f50d1d0bde53b906d15d50bd63dd8e6713190b7630290be85973b9420642c79f5e4892160cfef15da0a861508410855f450c6ed40bf817602fc2c642a7956627d20d4cd230e1e12d41c682ed0ec21cfc36383b707723abc70080df039606a2150cd2d106909a61bd880e8497) (ReplayFast.packedGroup 6 0x33da05ecafb0342290c0208a9b14422bf2058c3851486010454d8afd05a60b5c0d489f280832bf40588a75137202f401989f315ea0bbc57d80cf034217fc2fc8a4300ce2be41c985b70082389c12682dd15d1033e57d8ea7198e44ec3dd8119046a1d2c5368ad0817b02f419c8a42817b083c0588a75006627cc57d8afd0cce0dfc1c98a0d1c8d02c64dc82e1051e40cc56840ad86f60bec1d2836d1b860e6204cc4d51ff102561bd81ff1a15024e30d861d026102263dc87c31b921d847298da480fb0e2c6e68ab10c5a0642006c00d1d4d01d60018f7680e300cc4ed40698066273202cc7370e7237243ad8d970d4d014e1d58cc72276188401e872a808342dc0e387430c3628b2006c6670bf218dc31490631b4a276c50e8a5d0f9e0bb43a581c70d820d6a001c053001a2dd40018b9d0c622e6a004c1eb126a2552001c0090082000c006805304de2dd45cd805908ca18ec5ca405996ce2e6c32586490cbe2e2c2f8820280a709f4001400980a6000c038800d0d3e01a41a6833f04de0a8c0c2817f02ca01645a78b7516862d9c0048b7d1f7a2452038c275000501a6020833680a7014c02cc0410006061c13a8043001a1a7c15583368083000c02081ef030e01640388661000601a433181a115ca26044fe8a4d024205d43808e9a80b301c430d8dcd070e000c020818701da003434d865f03423bf402c807503622cdc3de8817000d01d61d9800d16ea32945934059800609d45ac40418006016403a80410006003484081a100f6202403e808880eb019c2ff80718006016613e8b9a80a7000c34f86610cc60e7a020c05300b201c433080030c921a7c331864d0082041c59b81ab02f2156c29e89ea80e3000c34f86610cc60e7c0c28b3680b3014c330861b0006192c324869f0cc6193402c839f02fe0d345cc827d04de0cfc29e8b9b10d6092c2ac848f20a50166220869f023206ec0298661001a198c02c8b75169e2e645ca80e3039612a43bd8adf13ea04840fc87130efa134a02cc44100061924326846d08ca11a429c8b9b03423efc5a18b8b169e2e645c2852b05ca12c437c40538d3616aa020c07d0007000c5ca863904b500de7578a4a800b05941aa4003963600345ba80750882014c0018b59000a2e443188b9d0c1a35a45b6400580a600145c28075088200dc06d80710d9a1d941eb83f6800b0014020809300b22e42049cebb0926024a02cc07508822c6c0068b7500a62d6401a81f70d961d9c22e8b8b000a000c1ec8abb1f82170402c8b9c81271a7c33083e102aa3a345fa842303810106168804080eb000c2fb8053001a192c32f8067073609fc03a81650126078c5c28493093218442f4812901322c6a049c0030bee014c006865f00ea0d3413f839b04c6019c325864f0d3e1a6c33084e3080e22b43d484b90bd2238c27380eb0556184c3088229209e3ea203ac0030cbe0e6c029800d0bee09fc12f826300ce198477e807509c6101c3d484b90bd2024c273407580a6003400185f70cbe09fc1cd82631dfa019c7f686490d3e1a6c33086630c9a025425e85e902b200548f48499150a01d415587f117921b7465140958006019c2fb864b1636184424981e48127003432580eb178a28ac3094075966a1134587405985a231f2020c64b0592184a002c0030bee014c0494003963601d4220800500a62e6c5ac846708c62e1404a8041006a00345ba81f70d961d9c5c583d50d9e036c02c86490c9a0ac419e800303460c6c5ce80f91e4a2e6429c84b102c605f4795814d168501d658d805316b2197c0298b9b0c12170403a85df0bb200345ba8b9d16ce26a46db871f164e1ddc45d8e4d17223f545c240759736019c006866100ea2d62047c5e90e2200b421c403183d60eba002c00500a6023c018860516b900c60028031011e025622085c1001a2e6c58d8b751716119c01a80db170a01c41ea86cb0ece39bc21084b3173a176c5b382170159023e01880050b82014c006866100ce2d645cd8b1b00eb2dd45c58447170a101c24c8b271b6e01061388b668063014c5ac800d000a2e6c23185d90bbe170458d8b7516fa2e745b3805901b60acc82a8db70e3e1c8472f8b270eee22ec7268b91170a0f5c257847d033605f412385451732070c5a185371dad0016020808f000a2e6c34d864900a6003432f864d0c12118c22084e90a7216ac01b8b1b16fa00c45ad8b77171a0acc04a81c303a6073c26c8b45168e3efc086826100e902560068b7701b601c436781af095a12cc5c98ba10c1a35a45b74031801a075c5ba8b8b01b60acc25881ae800b0104029803109c625e42208c7d01aa2c6c02984e308ce00dc231897918fa1104108856d16fa2e7415f8271000900c6029800d0d3e00c40cb82aa80631a6c02080530d3e00c405887e523fa02f422080d508ce00dc58d800d16ea036c03886cd0daa2df45ce82b3019e2d6c04a8b29032f15b410840d5801a2c7c5bc8b5d16fe2e7c5d180db006a0acc067c1d7096a06ba05ec04100a6003432f84eb0c12033c0758b1f16f22d745bf8b9f16562e8c02c80350566075c3ee40b18062192c32f91ff152e124c05880670c123f4c51e40b18c9600c48ff856d00a6003422080b1163e2de45ae8b2b12ae0252058c4410c96010401891ff0ada124c029800d08c602c405e8b7516b207a45868d691641)))) (q (q (q (ReplayFast.packedGroup 6 0x27d433a913f054e1cec39b8a9f025e286a07ac69d205606f40c580f481f3175c53b40f5875201042a787931c2605cc18783c91a65038602683ff1e5a3f943fb91cb1baa06c40d581ed133d031603d87470c0e01c402683ff1e5a3f943fb8fab0b0a40ac28080411df209d41378805064202b42328f2e815b0ea41608a070272240c2b18d40814b19e41934099a2fa09fc15480f480f70ffc03d85228103152c7f4859680f70ffc7f2804d06aa01ec09e811907fe01c40268f2d013202041ff807b137e02660168025015225745994081a2420bd203dc3ff234e2bda038c07100f60ffc49291a706f6013429084f70cae140c0408b39013209a41af88c711023772040c3ff0a42196c492837b1fca244c05290fd09aa06fc0ca8879042a0a54476407b87fe469c57b813b07fe24948d3837b009a00b404c8269052e0d7c440888c80e30dec1ff91cb09b6473c096835903560d7a026c3ff234e43a40268aa900aa442459c812d12c9013602684d509ba0ffc8d380ad00660ffc19c8071009a136c265803b0f821e6c3dd8739226e05cc0ab8f83134901361ff849b09060134001803307fe469c302868304c6126c8be85b7090e120c0388925015a3b4c489851706ee08d41b0407187fe0d048d38af7155226fa026c01d07fe3cb421f88cd02bd00861ff8f2d00f613740708a5e8033096425c9076802b3dbc65d82091fca2cec7fe8ee30cae48440268ed10376185c68085a9052e0a0a002c015003200840028a9500022692002c01500422874336806700e22a7434787b9003200144af81350102010415d8a5d06d22a92040c5631c090016344800480e3005401089a5003200543448ee306a9014e0018f170dbd00860108053138101a606d87b90f8637243a0805a80a7014c01980210cda019c4c685ff0d1a1ee43e18dc906d5014e4cd8021802a00cc00c806700020e1406d87bb0f721ce43a58dc90f1200844e68a4d147617fc1c08a0b0d9201048a7905b0fc62922010c0670bfe00640009121070a0054019868d0f761ee43e18dc90ec2014c7ba81ef00420edc16a806900e227f45068a7e80e338d41d585610ad6186c1b1804080d327bc5068a7080431a343dc8dc90d92010403489fd004227ba034c7290e661b0a029c019002a00cc1c38993071a3dac4fe865b06020c0c85283c10b4500862b58e34803300540338021006605940348a91116628744ed8aa505da036c47d87bb0f72047409187390e961e043a080531326297485b85351b9a401415e821f03aa0062029c0db0f7237243dd80531349006638482130ad60fd400c406982ca01a442789cd13fa0e346e28fe30a6a37343dd87b90f8615840e584b50e9637243b0912701be0ad41338fe10aca27bc0208feb1f5a1bc44ea406982ca01a406d87b90f8637243a0899b1382016e47d8e71007a0bb433686bb0ec237ec6e5838d0a6a40140d491271c0212d415a81cb0b92093c06f817d00b61e62034c38500d2264c06d87bb0f721f0c39c874b1b921d8454783b7046a0b5415182811e3e282c1b58a7e80d3036c3dd87b90f8637240298a3506d62b92029c6c900820a3c279851315b228bc659863d0f31008600a80211a9600540108069002a008403880db071a0222010c0db0f721d043dd8739018a014c0108a351b022a42029c0db0f861ee46e4895106d6257a010c0db01661eea00ac053002a0d340108080818b29344c08d2915c902064a180db0f7602cc4d8402186a200544cd806700a6005401080410102036c3e0879b0f721d046e487bb0f2219b417686bb137627042b287cd0aca46a4647859b1f3e0e5c1ca880109a207f405787791cea3b9c2a6854b09f611fa040c0db0f761ce46b88e3b11f601045228a0b20d615941ba864505d63c4a010c01500a6008406d87bb0e72020471d88fb141603144d6408181b61eec3a5801502323e64040837f219a062c0ce80f91381036e71f91748103008480e80808043014c3588be50042036c3dd8739092e398a07cc99b1d2a2682071c0031515036e0339121197d00860019042802b014c06a837d05c2036c054834d0776403c2be8235048a038c811801505c248fc53b401581520df41a2802109963b4c8a58edf07c221f400a40219c7e1f043cd86670b36380c2ce80410ac2159c0f7918f0042000453840e39ce2293206dcad900ce17fc06a84e300ce03541708edd069a2b4c06d862d1ab1036e3eb8acd00020e4206ac0031bed014e001834500ce014c6fb89cd0cda27f44fa8e050ac2159c2b289ef008214147c689e480a70d144c6404180a601048158a9a80a700cc02989f2819f000c6eb405380a60d4c02040bd8bf6019a029cafd019e26e406a8001017a014c52140d580820d0406780d515ce26e41c28afd12ee0ecc520811505da02f40a5901b0e861b1c3a287490e721f543ae8e251a460edc1dc81190c6607bc2918baf0dca332206acafd12ee035457481f50ace239452140d586820102067c9b9000601043568dd6817b02f44bb838d1c661d646e48d230c5602aa05ec38d12162b7c4ba842921f6048439b8739120a37243ad8d230e1e0edc1dc82bd039612d4058c0df045d014e57e89b900a629d41c5834f15a1014e488806080832bf401989f31222010454d80bd15f63a9c3dc87c31b9226e40298a7500c202c2029c38b00a6) (ReplayFast.packedGroup 6 0x196003805b0d121acc067405b803e0032003c339001a03f4003807d15b1001e0068069000244841a6868f0f761ce4170805b06ea00cc3449081051e00e4892823500ca35bc0a28007061901f6006806900020354170805b06ea403c066886b03f6179485a4069867201a202dc33900b601a600680fd1359016e0068339000a03f40119121069a035434787b91b921d044b6805b14d22b3456c915b145d016e3aa82f7148900360068137067e0594034834d0c32003434487d901b604643dc87c3015e37243a08a2f15b2003402d8a8c80d30d345488165067e2b940068069146900fe01d87c30ec23ad43168d62801b00cc6aa8d4b10aa00344fa807d07660dfc01f89ef011227940408041018638fc3e0879b0b2a132c09540819c7e1f043cd87bb0f221e040404089806627d471f87c10f361eec3c8878113ca067c0bc407d9a961a2435980f50066276c03e89d4801b352c019818f13aa06644ed838b011216cc0064199806603544c6418f806635546a5818f041e0ce400289cd05be0d344f789491b8e13c43dd87b90f021e2428a8e0d023205ea0c7c03310aa26340cd89e482f30e0c0204081a03e15942798119010105664898a2504d1051e461806681fb008400240e990260102071c4ff0a02195c21983a081bf220c14685790af632a415140c192d60132057cfb9040e0e140548158814306540cc80a9070a40cc2be8286812b15640204093863a010201bc31b140629aa00fc0211359004600f801101c5007e0e7801f006e06aa00fc9bf012a0104580801f15c60044551904715ad007e584801f15ad00de0608011154600dc06a89be806f26fc5808041006e2c2400081d715ad00de4df803313f62bbc0088aa30672292c17680c101aa01041478b090ce22c0401b861b0c2a11ec7b685b10f4900de27a8e451fba1f3c0c587910f961baa008c1cf015e0c1c58483b3125e0dec01b8093137e00040088ad701521dac03a81bf0b4a08242508d6d23d2100442d8f90813b086c0e44037937e2c240508b0915de19c404a8f0d0d521f3c3ea87390ec20edc16a80af125e00e491f8235013a00da057ca7d07660c440ea89be812b26fc057803313f6025455183851612024c8918a7d0dae2b5a057cb0915de03a405780c114f902be3388095154600cc4fd835707160bbc05786a90f9e1f543a5876106ba0ee40f781d2815f00cc4fd82ef012a2a8c1c585450ae202bc39c874b06160c248a4835d01fa00f410c818f0e0e1c6411c40af8ae215bc04a8aa307161644338803313f624a43ad87cf07720edc35380df056a099c0578e7502f2175c090814715c505e62b8803313f60bbc04a8aa3071619c42a2818f038a13e4116830b05021cdc31e86be81d302540748aa2812b26fc56b834501aa02540e5833b02f1072e0d589fa812b2c2405480d516020ef404a40c1937e030456b41ab95ae26fc53e82ef12fe02a40d58e3b0e7a1e143cd81cb00022b8c80b851917c601020e5cad7137e2c044978aef05f2008403384cf15ee16542df828d0ac6470c02041ab81520e144bf81190242302457140e381c62a8a049c03301420ecc0498ad682f72eac02040e9960202845778e9f0faa1d841db8b0115de3a7c3e9879b0ace18e42ca40a1937e0ecc0748310812727ec0498a7d0d6603d2049caa3069e26fa008cad71546066449780a9161203a4147923f0bce024c16a80a113f609240e580110481051e58484ff1f3a1e0c2e9811913f6051c39b8e3b14fa0dec0ce900d06be21120a3c78313f61db40a38aef224646142bb8a7d03163e242558aa2828f3e746e4867102f613fc0a380710ffa12247c6859f035612720bdc37b06fe06b4188817a828f24bc27f85d31f3a04b403186710eda37243c189fb1f4e051c5f78b4b1e9e29f42b0855f0d4a062c30d8a271ed1051e3c189fb230625fc27f85d3125e23c40a38a7d033a0d7a0a3c7411b920bbc1da8a4b020e2c1489c8c9f1caa2a8a066c19d051e1b2483a9125058a220204ac0f5125e075c0548041012a0674149820b0ed603341e28481028d075e00f8ae281d30e1c1c68ab514950286147892f076e418c3ad86410ce639ec39c830914960284311823505f62ad40748f3483ab0d3c56b41d394fa1ce471d8119031647444df41cf806627ea050c623156a48fc05083a483970de479c41c38a362fda0d7c185109106a65dc854717cd068e540847100cd026604c8f4c833702a414791d7247e01842f3824505b6216c41041979cae2bb2001c003122d064e001838e8323000c5e8417f800647e20bec003134505e600183d082eb000c67341738006161a0b1c003167d057e0018b5282b3000c1f44155800610220a6c00307e104e600186de8263000c197412f8006343a094c00323cd048e00191e4823b000c44c411580064512086c00321c1041e0018ab681eb000c7ef40e1800608aa062c0031fe102660018e9280f7000c6f0407180061a82026c0030cb90086019802100f61d1c32990ee804301ec81587470ca60ffc7f286070d3242bc03d87470ca6013481583ff1fca181c280802100e20ea479687f71f56161432d865709de472c08c8af7018a097c2dd819301c2119404c849f036206ac0f688168133132c30d825f0d321a74815804108f6125430680991aa608d407a81ef020e21ac5f48598820f)) (q (ReplayFast.packedGroup 6 0x346a108c0030d5a1fe2107c6ab0c561662105c1450155081e1a08002817702ec27140598ac2159402c41a98cde19c4576415f8c0e000a048c6e501de17d2035c06b13e9001e00381c902be06a40a68091177506a66c4854719c9057e0c7815f035107260e4818f02be2fb20e4cc01029a363a003c1c9063e06640034203819a03f2100d02b000507ee0fd8e6112f507ee2b581fa83ff35946b5819d17c107f600186010b9d07ee2b2896e83f3180c00141f78006181c13e86030876068a0f6cc9d129a35f20f4c0030d5a218c45681d283cb37c404a41e3800201a407c876f01f20252087c06904850256034809481bf13c433886be81b703a406a80db10ce03e40748aad01bd034e0f5812a817715842b280e8811b37c460340198032138a037c06f021e056a02cc0cd0081014e07c849a8003000402c40239e9a1472003ccef1b66151c6d340019f2619f400380231c562af47a2802709fa174c00e851d000e19f47158abd004640ac046853d1dea02ec06380b50192000443e82e900fe3bfc029825f0c0609fa046c01d01a613f42e9851d000e19f47158abd004613148b1808d0c061a6434e800110fa24e4029825f1fe6429c37a8f3103a2484407c81bd03c3077c09540d3800e19f47158abd00461ab42538d2b14a502465fc854718010236046809101a5008e011801e81a702ec77740078682034c00341d78a66068a0eac029005a16fc0ea41d383a616aa0eac02f052e365430b84c30571074e2ee8130839f36746d6819b180901ce03980408117022c76c40c3800a010406182fc8397030402080df81b6037c46e4085810a11ca0e4cc0b175a2efa0e3c1cf0006071c0e585f7001a19ec0e484a7210222e422e8e731c62000457b8aaf044a41820e7c1c70396003484084130006071c0e585f7001a19ec25390810be2038443e83fb07fa138a0e5c00d000619ec84085f709fa1fd445c85ba83930d4c37241c78bee000c006867b094e100c20284e280b30004003400d80b200341cd41b78ace0e3420a41b5a25a3614275405980b206d40108341145d06d602c80bd0682292202cc1b5099606dc05e8aff017a00cc4fc902b160e2a84339838d00b2389408c851f024a01a20dbc1b50b1206da0e1c119037301a428f41b7a05600843d88a8d00422b5401085f712f231f418d83dd20560ebc1768ad90c3a0e340e3824d054106d62c481b7037206d40e141c5806627720e1c0210f6106d600685f70e4a046481586ad038a334c2fb872520561ab437b8dc903860b5c64f8a950ac215ac0da85aa83870c6c2fb87250ff62bc41a981c3130107165508ca1160d070e0a582ed0e822b1405241b9836e06e41a0800d804200320dcc021145d06de1cd8353073640ac2fb87c700661c94253867f0ff61bcc3328589017a2bb40e181b7149e06e44c141b7823206dc4a489531c4a0e3402c41b795da16240db814b1491070e4b08a1f0373052c0dbccc302f22eda0dac5a10357069404941a183be035a033c45900cd067e22d8066833b111c033419b8896019a0ccc45100cd063e22a806682f31134033415f889e019a0a6c45300cd05162678066826f106c03341318a8a163a095c5450b15045e2a28dce8083156c02040fd8abe010207cc4890081037e2c0804081b7160c02040d58aee0102066c19d0081030e28580408183141402040a1811a0282057d193055d023e1f181c28113131c047403b86f600ea040c37b1dc101f66d0807d0b86099203ecd370b8a367a032c46f0892019a030c34b00cd016e0bf843880ab05fc397403f81f227d201dc30306e5005608b8062802316d4020400380060042006c00315ad001e00189be800b44d40204003807e000c328805b001a015400286830ca629e402086890c12001c80483fd08ae1a14202803b0f721e240d080670a3e367c08c8131066209a46be8ccf00ca0adc2948f5b04ca390c53d400380b6003401f83fd080a0154002800700c2195c32d850309fa070c80480031552097403e80150102124c24c814d09ae137c30886170d3a47f404488171cfe06e2040c00d00aa016c1fe81c3002a001412e8657201213f42818405000e020404485a9038226ac0dd40898cae0804106815d036a23cc14b8f848103195c804800d09fa140c02a8005000e1a741bd92450b5e057410681b51f0a23ca03ec00d00c213f402a80050cb6016c01f84050cae4024281800304ba2aa41fe84ff00fa094c435904123b6270203ec00d00c213f402a84ff000a068434486090b0a21ac6da406180b6003402a800502be420457b403f801a3d1401f806100b601f424f847b001a015428e84ff008213bc002803b0f761e44435854880fb00340db852280c301c40038f0e807f018402d800d007e0eec76991a705b6135c411891a807f20cc02a800d000a00ec3dc89b5007e0bec4e0808100fa26f2040c05b001a0154002803b0f721e24033914f123a010201fc007134a015400289a1007e270203ec68304c6030483f806989fe0102032c055000a00ec3dc8dc9000e00cc4ed89ef13fa14b44ea406180b600348d380611c122572030c235001a0154002803b0f761ce42e89137061d016e56c805b000e01540028a69007e2a3202dc00700360154002806113590156006806500b601541c2802101c6147428f908107f604b447889c301bd) (ReplayFast.packedGroup 6 0x702098c65b05061a7405c81bb037a03ac04f8155034610dc299924f01e3001c06040e7828a2c0a063c5630ad62c0a03fc0f301da00b405c807f000210dc1a5806104ce00b403f80b9000210dc07680f30696018410380c704ee09c482b851f019706cc03840c7857602d400081110696296407980ed034607bc05c823104c60124062851b00d204c417380cf01ea184423d80c70eaa43d417d40c7a28e250a03fc0e701e603b407880b9016e00b40148025002e44540d184391bea10dc0fc825f04fe12844e18223027232c484f4031a22a00b400b834904a609741a2803104920b940ff80c705d60b24106807e818f0d24014818c806300b41a48253068a097412d865504ca44540148025002e0dec063823700620e640ca80cd03a60834411820900fe032c0d1403184ca0aec17e8031107a16aa063c34904ba096c32a82650052031c1488c93043606342d34349800600b4132828303f20d241a2c2651e8e0d121a4c265040e0924141827d222a0b940ff418d84c60632151c0cb09d603bc88a802d031a07e47a3923d016e099c10380f5048607fc6518017006601240a0815b175e0b7a0c6c0cb222a00b4151834909d648c465180ef01d6051c12f825304fe0a0c0248eb703190d26016801704ca012426f828700fe0d2c0a342a389c61c5c132814704a60a0a065c4b90976032405c80cb002e44541a484e30546081c03f824103fe000c1724349897a12dc88a801722120d221a5c25303f216ea1a4c9e10c210d168b185a68627068c0eb851c824747a4189812283af131432d81d702510d0e12482e51ae90d062628201800210fc7848e088063080401841ed840207b20dac2010369071610081c4806f080401b40ad840202b219fc201085d000e88c8002867b0d0c001433b84021f2219cc2010691044e1008112866f08048c943358cd2000a199c20111210cc61008c26865f08048ca432d84020efa195c20115e50ca6100888c864f08047e840138006080400943258402434a190c20119210c7e100894a863b08045de431784023212188c2011bd50c3e1008c28861b080441040a78402029a184c20121bd0c061008a8c85fb08046c242fb8402281a11bc201046d0be61008ddc85ef080450140818402020217ac2011bc90bbe100885885d71f8400142e98e4a000a173d20f00050b96100899285c3080448142df8402253216ec20112b50b661008a1685ab080485742d3a366000a168c2011d810b3e10088408593218c00142c5894e000a161c7c700050afe1008f108577080489642b78402450a15ad11b00050ace1008a60855f395c00142ada0ce000a153cd3500050a8e3b8800285371bdc00142959de2000a149ce0700050a1e3d7800285071a6400142678d2e000a132c6ad0005098e34a800284c31a4c001425d8cfe000a12dc67d0005094e33d8002849f080454a424d84022a42125c20113b1092610083a8848f080454e424384020e9a120c201075d08561008214846b08044af422f8402277a112c201154107ae100899483cf08044e34197840228720b4c201134d054e100893c824b080451140ff84022a92069c0030dee0c5a055c2011a3901be00187c7032d013e578856515d5006e84180028013080401989db006600241c689cc801335d4100800300120cb40f383a906f60d4c0374009800603fc01980090036013c1a082010006062c1c38591075236144e580cd0aca034c8d491010f9e27a43c8867d0a7a13bc2a5404f80060d4c4a4804f044a3322027c0030402062c2ce87a10f224004066812480930d4c001401b8402000c1c38009006603fc2c8801b12920c94027804901560104530837b024b0d041d440ab8402252406080ab152901262c8856501a60122027c20100060d046c2404984023264665816702d2344c7288c008037000c1008387001200cc07f859102ca0d0c1d48d8506ae006c2b280d3199633b4192871c8037080400183430752006c1bd8d85225a164459e81bf0376209c7d481870076196c180804101fa0124483804b1cf2028c4c44049800608046c2811303d63bbc33e80c10a7e0f9c4aa4009800600cc11a80030402012408c803301fe16440b28d6d068204941d4912d1b0a03341bd801b0452478c86e8cad00120012024c003068200cc024821f1ae9012610080330482059407f8119024a439c6b6859106ae0dec00d8885009e01241178295019a0e648f1865b03de450c02c80410b3a081441787a10f461e7c29287810dfa37240b78d75039a145431f86a5057e349c6348ceb1ab2054c1c68730824b315c4e581cd0ce60492117c201006609041bd811901fe08bc1b88c57034a2a440e681f51a0909060018033046b0d4c4a4422f86f603341b840af840203c4057422b9aea356469d8c9717fe396c664422984023d2207fc03301fd08960b38c9681ff03fc4fa421f8402485c4e940ff8402000c10f834101fe271c1c59119138901ce1bd80cd00e5087e07f838d043b08044ed41cd84022a441c689ca81ff000c07f834110c63d746ba40ff8402000c1a083530d5a35d443185a7248a22841d4912d1b0a20f4018821b19920d5c6a682ad059e0c041b38d3b19d608740e680ff1e0d086e10083a91b0a0dec657402380d2008c0dc41e580023d8c0f24219800244ac76242138006395c30380b909c2))) (q (q (ReplayFast.packedGroup 6 0x98408482cd021a00c200dc049002f005c20183fb000a00ac016831d000206e415b830900420c9400d81dd03b609a40d08005040e057c905826f0159006e0108325059e006a016c0170a3e194c0af82c480570fec0008005087e117c17482b6802f0fec00080050306005c21f85891e860b9c15b401787f600040bb81830a36100c002802b08d211ac13a826f01da081c0d2802d036604b402882e7066608a400b831d0159014600082a71a9100b6000809301fa1304102892b05260b1442286550f4d00ae009802107f6057c8268183004201e41924013800200140c0801300c2099c0d99018803f0b9c06381ce8027007c28d81830926071c16881a501fa004c17f401f830606cc00f807b0675007e000800503020184009c267019500160fc8004800f094c79140058092007c00280070a3e004c05480e2800f0014129828304ca0b5400f869d036204ec09680070666270c1b24007800a094c1418265025a04ec0d282b70002081400f803305aa081c016801d000e23c41138190800b007c019807f04a60a0c13282d5040e01f415b869d00a200140d881a51ada3a3401580651ada439c12985b7051604540978305103a013409481d701e100ae0198d6d04a616dc08a89c320b20ce2002c2530506007c103826500fa01fc02882d501160adc19b869d00b20e7410a887903be06fc051802b01020ae40028041005e196c283408184a60a0c1328337056e007c103807d011601fc0288059073a21e410a81df0d3a06fc05182d5068e00ac20780650066427c3088fc90bd209fc021815501ed00ae129801f014600cc103802d0056001c483832d0239001e03f82530506099416a8207003e0194215817f07ce053400380c280b3094c141826505aa09d4122823d12c6101c0328059010200ac1f3810280b30d0c14c814f01ce451c1c98a2e80a3099434e825301523b4c8a583e100a20cc40df83bb0596076405082570b6e05d2028c03300a2016203fc2530506099416a82b7066e007c34e8321064a03cc01080a910f206fc0198d6d00fe0aac1e3826d00b210048be910880b3094c02c814080ff094c4e180598b6e045200fc20700b2094c1418265009201fc09e8001056e081400f808880ff094c141826500b2012403e8001056e0814044869d065e148c28f813909ee004c0108405086e09a40218ed100fd02260d581b8803f094c141826500b2012403e8001056e081434e832f003e0c840a68087143226b2043c16300fd007e00f805984a60a0c13282070112012415b815b0116055402c893f136609344cb81b7135d0166129828304ca022402482b7040e022c0aa803302b607bc02c8087128e24ec0998940810f021c0a989990a1e26120a9c1330106262a043c99d136e10a44c8405984a60a0c132808900920adc103808b02aa056c03e869d03de01640438cb5049e052c7d981248117099434e808a810f01240a9405982a607ac03e82b702d20b740f780cd06de196c043805902aa0814842824e819b062c21280cc82b7094c141826513750556218809a8113094c141826501120124190408984a60a0c1328049066e0bd40a6808902a90536132804303020c5a044c63904a60a0c132820700920cdc17a82530506099403e82b71b5e2ffc2b4814d02f236346cc85b707be2fdc8d08089032608aa0aacbd91ab2063c6ae41398a46147c86681a7002504d615b81e0826301d44cd40e1a0ba038207bc0f715a504ae05c80c90711045e059875b02171e84083d0bd0c723e0a07cca370242273a07bc96d01de03dc5188ac908522b3a07bca2f01ee093c854824c81ef06dc56640ef93c6279c4e481b7049503ae5228ca715d5039617e843c81c307d412640dd8ac2035e13285aa818b04d415b409f8002037204dc25b0a7e14ec0f080c081171c8c177407f804a073c06382fa80fb0aec114407983660a9a031d037110900c6124807c804b00946ba4029843e45dc117402597c2066c6b54017805a009400b82688047008c01880e501de00cc05c802d005206bc03c8a1500ca10dc14382c3062d008e031803101de01fc164802d0172078c011407d85820b8417d807d1a81018e05c803101de01fc16480b50002035c0168437016e00a4031827d030a09d40ae834b040e09bc2f986270159018e01880e500fe02d48f8851e806300c414b8017004a00a4031808b016e3dca018c049011600c404d8061005a051c15f807f016a00a40ae9115001a081c0f6409b805a00c4045814700024452018c207017200b4045843900fe005c01880010136102c01181a303d2138a04dc07f0136137c164409b813e01fc01880290116026c062827b01ed031644980c48137027c24e80b5000245ec04a811707b6026a062c4cb013e00c400080b5016e090c05c802d011610e40ff851d00d2127c3aa82fb08f6361a018c0b9005a022c21c8029222a068c01882a2806f00dc17b8a30811707e40128029002e0bcc129807f017202d405b802d05061a7413280eb020e038406290531aae3cc408587b50256074407c81bd011626b2085c0b50092056a075c0b9005a03ac21b834a81d700b403f8253004a00a400b82f302620a0c132869d016a000406081170066042c27180eb0382050414b833d0651042e05a8029022e094c141869d004a005c14b81d50652027c727833d0216) (ReplayFast.packedGroup 6 0x3612d8a830e1e050c6b340079e4e2bc2000c001000e3032000c207000200342c8801105ca012415b82050026005c0028001035207bc04485651f61004e010801b0025005e008800d0b22012400082b7040a31b41728005049210f47f7800d002200cc024800105ca00140f7824f15da25cc51f8a7313e238cc17886771c5e2d343ad873b04a2047c3a5872b06b5004e002815f04023d5c03240118026007c00b8001002600342c880111a9206e43fd8249008e012400c82351a66043c0114019801a092400c81f51a0d006600680130022000412485911a9206e43fd8017008e012408c80690ba602fc00382950066057c230828301a60a0432a865104ea09bc11988f0802f004c000800d0b2200446a481b90ff6001c14a83410042092412782fb15da005c0248968802f34cc0fa810f04de342468185c719f10046009800d049200440af801c80230044003800d00020bec2b1801903710046009800d0492000400881651c2a009c84780171a65009e009801f804200da008c249002235ea00ec03f211d005e003846d08d244bc1414013801a1644003800100260a0c32982530a3e08643fd801700c2061413791b1016e02e43ef86270061005e00380130506094c10c86530a3a092400081c71afa0cfc6cf4013800200342c88249002e004c00e8d49211e009c00f8049000238543728baf12e1007e00b800d0b22004c1248001003a35248478007004e1fec13e851b1a663dbc69c8940803b00342c88249000e000403481b903ca09f40128043003301c40d680928027005c0008019037207943fd827d0025006613e800d00020bec2b185911a92005c68a80191936098c0198249180a05b416f81891f7e044405a80c9010e1da4272401980021fec13e8ccd180a05ac008401784c600342c882490002147432d806904fa352400b82fb0ac630146c98199033a36b40b98d9c802f423c0b981fe80270bec02481f904f609c416f82e1067e237c0408d0d1986106469b400d85ca0032008c04905bd00361248011002e003400c85a1002606e4291851f0aba00746b98d7b0a8e338a00ec1d92331004e00282190026007a00bc0110492005c00680d7005e007400f81c7005a35f2017c2e9005e148a00bc017001b00040068aea8023000400680210022011400b8aca808b001c000801b0a3a194c28081f705050046124815f007d00361248007000200340088045008e1fec291851f08ce0ab2023c021000200fc23187ab1fdd01160068249004e00fa021c4bb22f6435c3b7403f800e0a0c329851d038e35f2013c2490002098c013851d0a46196c0b9801e804f000400882491172012470a8de71fdd00461248011004e071c6be802d005f035c28f8657037215740fc823e805b0004233803304c6092408c87fb0de634cc024827b04ee11840be828109320a944a140278492004406b801d000e148c28e86530506057c00fc6f303fd007600380011172382419a4011800a168404f8fef09720802006c249001a004400cc005000e169c1a08051000a001c2d3834105d2019401680128023003412480050002027c008801b04323fbc01287df030e401a008c005000214742918069018a35241008fee801b005c0b0801704920c1c008800d160615ac6bd400d802e024c0dc818b0232003200bc0070b5d00460008d490ac20c1c58186710d521f3c39c81c302ad001e10380190492007400380490022005c0008e150042099c00f896d004734cc13c8ff4803f081c0038021006e006600c827904ea001c0108bdc80330074003801107f6100c02482070d3a099c132826108ee006417e8201003e0cac42d85b70099007e003801107f6100c010869d0cb6140c034918103aa00ba00cc00700220fec201869d00310076003801107f6100c02480170002081c70a80210d3a099c13283dd12f21b940e38241193a35f416f8019a13609a2008c0070a3a008407189ac801b423c01f400784ca012400680430022024400340118092003418a804304de0004133821904b23a4402280272362008c3864007801a0124021831504de00041038e1504ce09941308065200e011c05b80b905761f7c01187f50e36001c01880110d3a007424e813f10ad00461338049001a401c0118315008e081c15d840b07ca018a006c001040e012470a80a10066099c1328261001a006404680ab034602545d7817d1e9e023c04c85eb14ca099400081cf0022007c02740958156068c1328001053202b40e7809503f63d3c0dc40ad8156068c000820704ca044c6a4802500d206e416f8f4f040502ae00082071c2a09941308df101560a6404a8f63062502561328001012a07ec6d640ab8142099c132826100022ebc64e80270a3a0c4c03481c9018e013a046c01900020994801808d015604ac8d040ab84ca400c006826704c202aa046c265011a068a00cc00d0002099c132826109c6006480180ab8b762bda006c001040e012470a80a104ce099403081b509c600740a3800d193a0c446be40a184ce0994000800500920c840a6806080db07d40368f82810304dc5f9407f81aa03a203dc56502f501e601c8a671eda0a3c19386591bf1016617687cf0fa21f5439c87450ec20c2c8db8a8280a3057c13e80248057006c00282b7063a02bc055802b1dd64634198402b88020fe4067802f0662)) (q (ReplayFast.packedGroup 6 0x1c090824d0236047c0048013058600540b3816d03e207cc00d82ed00b2348c3398a831c6a12941b58621096a1d143b9875d076e18c43198067033e005c02f852707aa0274323401b80020b4c4cb401780020b4c4d740158002001c0028121049a000c0048013058639f41dc875d0e8a08440008121049a03e471b8aec80270004105806a801300040018165000a001c090824d001201ac71981f50eb21d7c6e4879b041e15842b28017004100260008003000a001c090824d04ca0b0c157821300120bb402c82d7075a2bb2004c00104ca09340b2886f01f2187473e88a103de059c06b8cb510123342001c001000a001c090824d05b20e3400180010242093400d806a800b004c0048005040e007c0148007070e0b0c4fa837b023205941778015019a352a00ac37b07320acc3c3401380120b0c4fa8005040e007c0b2800700520dec08c81ef02ce07d40bd822f03ce1594339829b24a20bbc0c58ccf20021e442764009800a001c004820713ea0e1c08c8029003e004c00a89f1071a093a00ac165061227d42788015045e159c83284cb028a0564125401593ea05940fa802b13ee0adc102807280270dec4e881e703ea03341b8828f130900260028207000600a2002c027000a0c6c004800304910026004800502ca004c013831b005a31b40f78cb5029600744f88e7d00dd00160b28013004e0c6c0168005000e27d403e831d004635f400a8d7e805b004c002800902ca009c18d800702320b0c14d807d056e0c74045809b228e119413c856880270024009829b0d3a0b0c4fa8165004e0c6c003811924a20bbc5d7826f03fa00b411781f51a2e341c00a82f91a3100b60b2811906361a74177925113ea19cc0168167063e32d430e82f919a100b66838fb100f60922009c027000e004c4fa80010636046401181f5005627c44f481531f7203ba015c1f5036e2ed44fb817b13ad008e000824d045e008c1274013804e0c6c003811902ca099400988a1175d004e0048077058a194415a82af04ca001c08c85ab0202177474491fe8013002400982d31321004e013802b0296002400980dd010900ae00482c313dd004e0b280090586009c18d8c6d000a004c4ff89f1017a052c09b8cb701ca330a009c02700120b0c00280130c3a0b4c4c74013800a07bc009911d0389004e0b2831b18da07bc0098e7d049d004e0a580128013009c18d816513ea00ac002807d063a0c840008145001235e46bb8015045d00ae4fa8027000e00ac01681f51a2d00b600089f5063609341178023028a19cc1278009017637b2015c9f502ca0c3c4fa8027000e04640a2859d0f3e372401580bd038a27fc00a8d22805727d40a2859d0f3e37240158057045d00ae000825313ea051418d8673001246a435384e302f6186c7dc823a804f081c4e64023990e059c7d9401f800207344f640158c6218bc0364007800e00cc4f28001000e00cc1038023049200a40158015003e42040b283bb2066033c054826b048a08f4144826118b6001415b8027063a022c150812700b610fc06d813504ea0b348a3402b85a6007a00ac01f05a6007c171827304da0b6c13c82070066001c0118029049242040b289f5002a0a74146829f00560c3c67c8bc1184633d401a80d10eae1c6436c8096805700044fa8029049207bc00282b710f20c741988d6d00e2098401382a100b610fc01581cb08f2132c1638d4a804f00144fc4015800e00cc4fa8273003e0b6c8408165070a0aa40518027000a02bc0d381b1002a3dca013c001003e09cc1c282a9014609e41038033000e008c014824902ca009c0a081051a65009e1038033000e008c014824918fe07d410e40238002007c8408033040e0594147802305b609b4139830d014e475c03c83190cb20c0c8b691c51ee6436c38d80050f6605ea011c01f05a6007c01c8275247e012c14790810076270c08183e107ce15b40d140218002093451a81b715b5007e019800713190076019820703ce052c12740138b82187405e813719aa251466140078026001c10381968027007c00e80130042081c075402185a6001c103899a8027000400e801f0026001c56f8207000228cc338800300020b64502822d1c760a0439b8dc90d4e230430d8d43146d007e161801d000e081c522401d800e006e000820700361d6c0598a34803700041038a350166042a009c001000e006c1618013040e28e408b8a4680370004003801b040e28e200dc013000e006400d820704ca404c4ce80751421006e0038207147d006605987a10eb6041c5814013800e081c0924007800e03fc0008007049a004c39b90fa802f03040084013800219cc003824d05da1d043c480130586093c06f814b2036029427887ed0a5e0e5c1ca82210a621bec2b785cb02de05c406c815080270004003824d05da02cc3578ec90a321e8412783f3060203a402985610996165412340079c4a1ce43ad87371b923c9c00080070026389439c875b0e7a1e6c56e82c3020e2b7a009c0011c4a1cf43c286ff0e6e1d040a58323150605bc53780e106f60a9c56f400d9c4a1ce43ad87370e82372454189050e1e348c1c68149096a0af41db80b10771001e712873d0f0a1ce43ad87371b9241740038e250e6e372439e879b0f0a407c77484ef0e82059418d82c3001a00442b092091605004612d891f0081) (ReplayFast.packedGroup 4 0xcc00180050002081c024800700120014006892312fa292409080830d5e002a006c005160d00060008ae08017329c0064009800a0894001c1f90005001600182070092002c4a8800b001218742fb82070092001c11a83110009002e007800b00022b1a007c00104ee09ec00583bb1361002e00380090c3a099c005820701661f3c89c8d230262282a005c001040e09340cb90fb00020934090820700921cdc39e8dc90f0a327c82e8ee9203e158412784ef0021002607f800115ca081c003800b0012293409084290d5e2b6403f8af0801700040038ae5003200260248980800b39f40028e28800f000c0fc800b131e00040048d4b040e00a4001827d04922f84024894903f2087413180070c3a3f1c6bf87d500aa1d840ff83b902463582005c0091a96081c014800304e2092469782771a3e085c13d8d51056209f45f081f904c6001c3ab87150e4e39bc12a861d1afe0154012828518fa0a246a240098006099c07a400782be000a002c38d0c3a002c460805d042e1f3c3e887390e8a1e747128a83007a03ec11c800f0e2a107437740038092000c11a8001000e0014019800312920024054898115822564147803b067100260018942800f000c1698942800b25b4001c033040e0004003800502422b940008003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27803 : (runProg 6 (evenMask 217) (s27803,get4 s27803 0) p27803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h84 h92 h108 h110 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27803 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4022,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u78 Z788 78),Z5419,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1751,Z6875,Z1751,Z1751⟩,Z2700⟩,⟨⟨Z194,Z4350,Z194,Z194⟩,⟨Z1023,(R Z5580 u127 127),Z1023,Z1023⟩,⟨Z1899,Z7074,Z1899,Z1899⟩,(R u121 Z3058 121)⟩,⟨⟨(R u1 Z401 1),(R (R Z4599 u50 50) u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1279 121),(R (R Z5841 u50 50) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),(R (R Z7440 u44 44) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3439⟩,⟨⟨Z583,(R (R (R Z4893 u50 50) u114 114) u127 127),Z583,Z583⟩,⟨(R u126 Z1544 126),Z6598,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2438,Z7796,Z2438,Z2438⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4216 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z827 1),Z5441,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1788,Z6931,Z1788,Z1788⟩,(R u56 Z2834 56)⟩,⟨⟨Z289,(R Z4418 u127 127),Z289,Z289⟩,⟨Z1108,(R (R Z5638 u50 50) u114 114),Z1108,Z1108⟩,⟨(R (R Z1976 u110 110) u118 118),Z7181,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩,⟨⟨Z456,(R Z4671 u127 127),Z456,Z456⟩,⟨Z1361,Z6054,Z1361,Z1361⟩,⟨(R Z2187 u110 110),Z7537,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3501⟩,⟨⟨Z644,(R (R (R Z5229 u22 22) u50 50) u114 114),Z644,Z644⟩,⟨Z1582,Z6706,Z1582,Z1582⟩,⟨Z2489,(R (R Z7829 u44 44) u108 108),Z2489,Z2489⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4262,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z895,Z5481,Z895,Z895⟩,⟨Z1818,Z6980,Z1818,Z1818⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z327 71),Z4474,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R (R Z5693 u50 50) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),Z7273,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3326⟩,⟨⟨Z490,(R Z4775 u22 22),Z490,Z490⟩,⟨(R u92 (R u84 Z1429 84) 92),Z6210,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2240 u108 108),Z7630,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3572⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R (R (R Z5302 u22 22) u50 50) u114 114) u127 127),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1635,Z6784,Z1635,Z1635⟩,Z2613,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4315,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z948 84),Z5519,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1848,(R (R Z7023 u44 44) u108 108),Z1848,Z1848⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z343 7),(R (R Z4551 u38 38) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1219 84),(R (R Z5774 u50 50) u114 114),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2074,Z7365,Z2074,Z2074⟩,Z3384⟩,⟨⟨Z544,Z4833,Z544,Z544⟩,⟨(R (R Z1472 u30 30) u61 61),Z6406,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,Z7769,Z2401,Z2401⟩,Z3619⟩,⟨⟨(R u71 Z742 71),(R (R Z5357 u50 50) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R (R Z6852 u44 44) u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2651,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4042,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u78 Z797 78),Z5424,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1760,(R (R Z6880 u44 44) u108 108),Z1760,Z1760⟩,(R (R Z2713 u114 114) u120 120)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4370,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1053 117),Z5596,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),(R (R Z7103 u44 44) u108 108),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3071⟩,⟨⟨(R u65 Z421 65),(R Z4619 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5862 u50 50) u114 114) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z7459,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3446⟩,⟨⟨(R Z594 u108 108),(R (R Z5197 u22 22) u38 38),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1554,Z6634,Z1554,Z1554⟩,⟨(R Z2450 u127 127),Z7803,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4223 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R (R Z5448 u50 50) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1793,(R (R Z6955 u44 44) u108 108),Z1793,Z1793⟩,(R u56 (R u54 Z2879 54) 56)⟩,⟨⟨(R u78 Z293 78),Z4434,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1127 u118 118),(R Z5652 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1986 7),Z7218,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u78 Z467 78),(R (R Z4685 u50 50) u114 114),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u92 Z1368 92),Z6090,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2204,(R (R Z7561 u44 44) u108 108),Z2204,Z2204⟩,Z3519⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5252 u22 22) u50 50) u114 114),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1601 u127 127),Z6740,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z7837 u44 44) u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4278,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,(R (R Z5494 u50 50) u114 114),Z907,Z907⟩,⟨Z1824,Z7002,Z1824,Z1824⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z4492 u50 50) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R (R Z5716 u38 38) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R (R Z7283 u44 44) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3341⟩,⟨⟨Z499,(R (R Z4793 u50 50) u114 114),Z499,Z499⟩,⟨(R u92 (R u84 Z1435 84) 92),Z6286,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7663 u44 44) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3589⟩,⟨⟨(R u7 Z713 7),(R Z5316 u38 38),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u92 Z1644 92),(R (R Z6789 u44 44) u108 108),(R u92 Z1644 92),(R u92 Z1644 92)⟩,Z2626,Z3875⟩⟩,⟨⟨⟨Z141,(R Z4326 u38 38),Z141,Z141⟩,⟨(R u84 Z997 84),(R (R (R Z5536 u38 38) u50 50) u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1857,(R (R Z7027 u44 44) u108 108),Z1857,Z1857⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z363 71),(R (R Z4566 u50 50) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1232 u120 120),(R (R Z5790 u50 50) u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2080 u120 120),(R (R Z7379 u44 44) u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3390⟩,⟨⟨Z548,(R Z4850 u38 38),Z548,Z548⟩,⟨Z1487,Z6438,Z1487,Z1487⟩,⟨Z2412,Z7777,Z2412,Z2412⟩,Z3645⟩,⟨⟨(R u71 Z749 71),Z5373,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z6858,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2658,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4195 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z802,(R Z5430 u127 127),Z802,Z802⟩,⟨(R Z1764 u114 114),Z6908,(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4382,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,(R (R Z5611 u50 50) u114 114),Z1060,Z1060⟩,⟨Z1919,(R (R Z7141 u44 44) u108 108),Z1919,Z1919⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z4628 u50 50) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 Z1316 92),Z5962,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2136,(R (R Z7479 u44 44) u108 108),Z2136,Z2136⟩,Z3472⟩,⟨⟨Z625,(R (R Z5207 u22 22) u127 127),Z625,Z625⟩,⟨Z1563,(R (R Z6658 u44 44) u108 108),Z1563,Z1563⟩,⟨Z2454,Z7810,Z2454,Z2454⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4231 u22 22) u50 50) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R (R Z5463 u38 38) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1799,Z6968,Z1799,Z1799⟩,(R u56 Z2885 56)⟩,⟨⟨(R u71 Z318 71),Z4443,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),Z5673,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),(R (R Z7244 u44 44) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u78 Z477 78),(R (R (R Z4690 u50 50) u114 114) u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u92 Z1377 92),Z6110,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R Z2213 u44 44),Z7603,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3546⟩,⟨⟨(R u78 Z689 78),(R (R (R Z5271 u22 22) u50 50) u114 114),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1605 u127 127),Z6756,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2507,(R (R Z7845 u44 44) u108 108),Z2507,Z2507⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4290 u50 50) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z935,(R Z5508 u127 127),Z935,Z935⟩,⟨Z1831,Z7007,Z1831,Z1831⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z335 7),(R Z4518 u38 38),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5726 u38 38) u50 50) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2048,(R (R Z7289 u44 44) u108 108),Z2048,Z2048⟩,Z3355⟩,⟨⟨Z515,(R (R Z4807 u50 50) u114 114),Z515,Z515⟩,⟨(R u92 Z1439 92),Z6338,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R Z2321 u61 61),(R (R Z7701 u44 44) u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3596⟩,⟨⟨(R u7 Z720 7),(R Z5326 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1652,(R (R Z6814 u44 44) u108 108),Z1652,Z1652⟩,Z2634,Z3883⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4334,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z5553 u50 50) u114 114),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R Z1866 u108 108),(R (R Z7033 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z368 71),Z4582,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5806 u50 50) u114 114) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),(R (R Z7393 u44 44) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3424⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4870 u50 50) u114 114),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1497 u125 125),Z6502,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2420,Z7781,Z2420,Z2420⟩,Z3653⟩,⟨⟨Z764,(R Z5389 u127 127),Z764,Z764⟩,⟨Z1706,Z6864,Z1706,Z1706⟩,Z2663,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4203 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z5434,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,Z6920,Z1771,Z1771⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4394,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1070,Z5625,Z1070,Z1070⟩,⟨Z1963,Z7164,Z1963,Z1963⟩,(R Z3118 u108 108)⟩,⟨⟨Z440,(R Z4647 u127 127),Z440,Z440⟩,⟨Z1339,Z6002,Z1339,Z1339⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z7485 u44 44) u108 108),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3491⟩,⟨⟨(R u78 Z631 78),(R Z5213 u22 22),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1574,(R (R Z6690 u44 44) u108 108),Z1574,Z1574⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7823 u44 44) u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4254,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5472 u127 127),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1814,Z6975,Z1814,Z1814⟩,(R u56 (R u54 Z2894 54) 56)⟩,⟨⟨(R u71 Z322 71),Z4462,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R Z5681 u50 50) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),Z7264,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3319⟩,⟨⟨(R u78 Z483 78),(R Z4730 u127 127),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z6174,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2236 u108 108),Z7615,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3564⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R (R Z5286 u22 22) u50 50) u114 114),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6771,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z7852,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4306,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,Z5512,Z943,Z943⟩,⟨(R Z1843 u44 44),Z7019,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4530 u38 38) u50 50) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R (R (R Z5742 u38 38) u50 50) u114 114) u127 127),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2061,Z7338,Z2061,Z2061⟩,Z3375⟩,⟨⟨Z538,(R (R Z4820 u50 50) u114 114),Z538,Z538⟩,⟨Z1461,(R (R Z6386 u44 44) u108 108),Z1461,Z1461⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7723 u44 44) u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3614⟩,⟨⟨(R u71 Z733 71),(R Z5341 u38 38),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R (R Z6835 u44 44) u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2645,Z3915⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4342,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z5571 u127 127),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R Z1870 u108 108),Z7045,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u57 Z3034 57)⟩,⟨⟨Z387,Z4591,Z387,Z387⟩,⟨(R u121 Z1271 121),(R (R Z5823 u50 50) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2099 57),Z7414,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3430⟩,⟨⟨Z574,(R (R Z4883 u50 50) u114 114),Z574,Z574⟩,⟨(R u126 Z1535 126),Z6526,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2429,Z7790,Z2429,Z2429⟩,Z3670⟩,⟨⟨(R Z780 u14 14),(R (R Z5403 u50 50) u114 114),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1739,Z6869,Z1739,Z1739⟩,(R u56 Z2671 56),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4023,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z791,(R Z5420 u38 38),Z791,Z791⟩,⟨Z1753,Z6876,Z1753,Z1753⟩,(R u84 Z2701 84)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4362,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1044 u22 22),(R Z5586 u127 127),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u117 Z1900 117),Z7075,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z402 1),Z4602,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z5842 u50 50) u114 114) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),Z7454,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3441⟩,⟨⟨(R u92 Z584 92),(R Z4897 u127 127),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z6602,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2440,Z7798,Z2440,Z2440⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4218 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z5442 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1790,Z6937,Z1790,Z1790⟩,(R u117 Z2863 117)⟩,⟨⟨(R u78 Z290 78),(R Z4419 u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1124 u118 118),(R (R Z5641 u50 50) u114 114),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1977,(R (R Z7184 u44 44) u108 108),Z1977,Z1977⟩,Z3231⟩,⟨⟨Z460,(R (R Z4673 u50 50) u114 114),Z460,Z460⟩,⟨(R Z1363 u28 28),Z6058,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2188 u108 108) u110 110),(R (R Z7542 u44 44) u108 108),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3503⟩,⟨⟨Z651,(R (R Z5234 u22 22) u127 127),Z651,Z651⟩,⟨Z1590,Z6710,Z1590,Z1590⟩,⟨Z2490,Z7830,Z2490,Z2490⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4263,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z901 84),(R (R Z5482 u50 50) u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1819,Z6981,Z1819,Z1819⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z328 71),Z4478,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R (R Z5696 u50 50) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R (R Z7274 u44 44) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3333⟩,⟨⟨Z493,(R (R (R Z4778 u22 22) u50 50) u114 114),Z493,Z493⟩,⟨(R u92 Z1430 92),(R (R Z6218 u44 44) u108 108),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2241,Z7631,Z2241,Z2241⟩,Z3574⟩,⟨⟨Z705,(R (R Z5312 u22 22) u127 127),Z705,Z705⟩,⟨(R u92 Z1638 92),Z6785,(R u92 Z1638 92),(R u92 Z1638 92)⟩,Z2619,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4318,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z952 84),(R Z5521 u38 38),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1850,Z7024,Z1850,Z1850⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z344 7),Z4554,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1220 84),(R (R Z5777 u50 50) u114 114),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2077 u120 120),(R (R Z7366 u44 44) u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3385⟩,⟨⟨Z545,(R Z4837 u127 127),Z545,Z545⟩,⟨(R Z1473 u61 61),Z6414,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2402,Z7771,Z2402,Z2402⟩,Z3620⟩,⟨⟨(R u71 Z745 71),(R Z5364 u38 38),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z6854,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2652,(R Z3971 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4046 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u78 Z798 78),(R (R Z5425 u50 50) u114 114),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1761 u114 114),Z6881,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u117 Z2758 117)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4371,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,(R Z5597 u127 127),Z1054,Z1054⟩,⟨(R u117 Z1909 117),Z7115,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4621,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5868 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),(R (R Z7464 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3447⟩,⟨⟨Z599,(R Z5199 u22 22),Z599,Z599⟩,⟨Z1557,(R (R Z6638 u44 44) u108 108),Z1557,Z1557⟩,⟨(R Z2451 u127 127),Z7806,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4224 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),Z5452,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,Z6959,Z1794,Z1794⟩,(R u56 (R u54 Z2881 54) 56)⟩,⟨⟨Z296,Z4435,Z296,Z296⟩,⟨(R Z1128 u118 118),(R (R (R Z5657 u38 38) u50 50) u114 114),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1987 7),(R (R Z7223 u44 44) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u78 Z472 78),(R (R Z4686 u50 50) u114 114),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u92 Z1370 92),Z6094,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2207,(R (R Z7562 u44 44) u108 108),Z2207,Z2207⟩,Z3521⟩,⟨⟨(R u78 Z683 78),(R Z5256 u22 22),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1602 u127 127),Z6741,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z7838 u44 44) u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4279,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z915 u114 114),(R (R Z5497 u50 50) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1825,Z7004,Z1825,Z1825⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z332 71),Z4506,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R Z5718 u38 38),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,Z7284,Z2030,Z2030⟩,Z3351⟩,⟨⟨Z503,Z4794,Z503,Z503⟩,⟨(R u92 Z1436 92),Z6298,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7669 u44 44) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3591⟩,⟨⟨(R u7 Z714 7),Z5317,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u92 Z1649 92),Z6790,(R u92 Z1649 92),(R u92 Z1649 92)⟩,Z2629,Z3880⟩⟩,⟨⟨⟨Z156,Z4330,Z156,Z156⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z5541 u38 38) u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1860,Z7028,Z1860,Z1860⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z4567 u50 50) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,(R (R Z5796 u50 50) u114 114),Z1235,Z1235⟩,⟨(R Z2081 u120 120),(R (R Z7388 u44 44) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3413⟩,⟨⟨Z551,(R Z4852 u38 38),Z551,Z551⟩,⟨Z1490,Z6442,Z1490,Z1490⟩,⟨Z2413,(R (R Z7778 u44 44) u108 108),Z2413,Z2413⟩,Z3647⟩,⟨⟨(R u71 Z751 71),(R (R Z5376 u50 50) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),(R (R Z6859 u44 44) u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2660,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4196 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z803,Z5431,Z803,Z803⟩,⟨Z1765,Z6911,Z1765,Z1765⟩,(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨⟨Z247,Z4386,Z247,Z247⟩,⟨(R u117 Z1062 117),(R Z5616 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1951,(R (R Z7148 u44 44) u108 108),Z1951,Z1951⟩,(R u92 Z3104 92)⟩,⟨⟨(R u65 Z430 65),Z4630,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 Z1317 92),Z5974,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7480,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3475⟩,⟨⟨(R u78 Z626 78),(R Z5208 u22 22),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1566,Z6662,Z1566,Z1566⟩,⟨Z2463,(R (R Z7812 u44 44) u108 108),Z2463,Z2463⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4232 u22 22) u50 50) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z859,Z5464,Z859,Z859⟩,⟨Z1805,Z6969,Z1805,Z1805⟩,(R u56 Z2888 56)⟩,⟨⟨(R u71 Z319 71),(R (R Z4445 u50 50) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R (R Z5674 u50 50) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z7258,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4691 u50 50) u114 114) u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1393,Z6138,Z1393,Z1393⟩,⟨Z2226,Z7604,Z2226,Z2226⟩,Z3547⟩,⟨⟨(R u78 Z690 78),(R (R Z5276 u22 22) u127 127),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1606,Z6757,Z1606,Z1606⟩,⟨(R u57 Z2521 57),Z7846,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4291 u50 50) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),Z5509,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1834,(R (R Z7012 u44 44) u108 108),Z1834,Z1834⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z336 7),(R Z4519 u38 38),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5732 u38 38) u50 50) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2052 u38 38),Z7290,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3357⟩,⟨⟨Z519,Z4808,Z519,Z519⟩,⟨(R u92 (R u84 Z1440 84) 92),Z6350,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2334,Z7703,Z2334,Z2334⟩,Z3610⟩,⟨⟨(R u7 Z722 7),Z5327,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1656,Z6815,Z1656,Z1656⟩,Z2635,Z3885⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4335,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5558 u127 127),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1867,Z7034,Z1867,Z1867⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z369 71),(R Z4586 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1253 57),(R Z5810 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2089 57),Z7396,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3425⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4875 u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1498 u125 125),Z6506,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2423,(R (R Z7783 u44 44) u108 108),Z2423,Z2423⟩,Z3660⟩,⟨⟨Z775,(R (R Z5391 u50 50) u114 114),Z775,Z775⟩,⟨Z1712,(R (R Z6865 u44 44) u108 108),Z1712,Z1712⟩,Z2664,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4211 u22 22) u38 38),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z821 1),Z5436,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1773,Z6923,Z1773,Z1773⟩,Z2825⟩,⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),(R (R Z4399 u50 50) u114 114),(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨Z1103,(R (R Z5626 u50 50) u114 114),Z1103,Z1103⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z7167 u44 44) u108 108),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u126 Z3200 126)⟩,⟨⟨Z443,(R (R Z4650 u50 50) u114 114),Z443,Z443⟩,⟨Z1341,(R (R Z6014 u44 44) u108 108),Z1341,Z1341⟩,⟨Z2171,(R (R Z7497 u44 44) u108 108),Z2171,Z2171⟩,Z3495⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5216 u22 22) u50 50) u114 114),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1579,(R (R Z6694 u44 44) u108 108),Z1579,Z1579⟩,⟨(R (R Z2479 u44 44) u64 64),Z7825,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4255,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z889 u22 22) u50 50),(R (R Z5475 u50 50) u114 114),(R (R Z889 u22 22) u50 50),(R (R Z889 u22 22) u50 50)⟩,⟨Z1815,Z6976,Z1815,Z1815⟩,(R u56 Z2897 56)⟩,⟨⟨(R u71 Z324 71),(R Z4466 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R Z5686 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),Z7265,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3321⟩,⟨⟨(R u78 Z484 78),(R Z4769 u22 22),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u92 Z1426 92),Z6182,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R Z2237 u108 108),(R (R Z7623 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3566⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R (R Z5292 u22 22) u50 50) u114 114),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6774,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u121 Z2548 121),Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4310 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z944 84),Z5514,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1844 u44 44),Z7020,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4531 u38 38) u50 50) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),(R (R Z5755 u50 50) u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2067,(R (R Z7339 u44 44) u108 108),Z2067,Z2067⟩,Z3376⟩,⟨⟨Z540,(R Z4825 u127 127),Z540,Z540⟩,⟨(R (R Z1469 u30 30) u61 61),Z6390,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7727 u44 44) u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3615⟩,⟨⟨(R u71 Z736 71),(R (R Z5346 u50 50) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1674 1),Z6848,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2646,Z3923⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4343,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R (R Z5572 u50 50) u114 114),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z1871,Z7046,Z1871,Z1871⟩,(R u121 Z3046 121)⟩,⟨⟨(R u1 Z389 1),Z4594,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),(R (R Z5826 u50 50) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),(R (R Z7419 u44 44) u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3433⟩,⟨⟨(R u92 Z575 92),(R Z4888 u127 127),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z6530,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2431,(R (R Z7791 u44 44) u108 108),Z2431,Z2431⟩,Z3691⟩,⟨⟨Z783,(R (R Z5406 u50 50) u114 114),Z783,Z783⟩,⟨Z1740,(R (R Z6870 u44 44) u108 108),Z1740,Z1740⟩,(R u56 Z2672 56),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4026 u50 50) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u78 Z795 78),Z5421,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1756,(R (R Z6878 u44 44) u108 108),Z1756,Z1756⟩,(R u84 Z2702 84)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4366 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1046 u22 22) u53 53),Z5589,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1902,(R (R Z7078 u44 44) u108 108),Z1902,Z1902⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z415 65),Z4614,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1282,(R (R Z5855 u50 50) u114 114),Z1282,Z1282⟩,⟨(R u121 Z2121 121),Z7456,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3443⟩,⟨⟨(R u92 Z586 92),(R Z5193 u22 22),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z6614 u44 44) u108 108),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2448 u127 127),(R (R Z7799 u44 44) u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4219 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),Z5445,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,Z6940,Z1791,Z1791⟩,(R u117 Z2864 117)⟩,⟨⟨(R u78 Z291 78),(R Z4427 u38 38),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1125 u118 118),(R (R (R Z5642 u50 50) u114 114) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1981 7),(R (R Z7198 u44 44) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z461 u14 14),(R (R Z4674 u50 50) u114 114),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1364 u28 28),Z6074,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2189,(R (R Z7548 u44 44) u108 108),Z2189,Z2189⟩,Z3505⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5241 u22 22) u50 50) u114 114),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1591,Z6725,Z1591,Z1591⟩,⟨Z2500,Z7831,Z2500,Z2500⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4266,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z902 84),(R (R Z5488 u50 50) u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1821,(R (R Z6988 u44 44) u108 108),Z1821,Z1821⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z329 71),Z4482,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5697 u50 50) u114 114) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),Z7275,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3337⟩,⟨⟨Z496,(R Z4782 u22 22),Z496,Z496⟩,⟨(R u92 (R u84 Z1431 84) 92),Z6222,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2295,(R (R Z7656 u44 44) u108 108),Z2295,Z2295⟩,Z3575⟩,⟨⟨(R u7 Z707 7),Z5313,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1642,Z6786,Z1642,Z1642⟩,Z2620,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4319,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,(R (R Z5526 u50 50) u114 114),Z958,Z958⟩,⟨Z1851,Z7025,Z1851,Z1851⟩,Z3018⟩,⟨⟨(R u71 Z361 71),Z4558,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,(R (R (R Z5778 u50 50) u114 114) u127 127),Z1222,Z1222⟩,⟨Z2078,Z7372,Z2078,Z2078⟩,Z3386⟩,⟨⟨Z546,(R Z4838 u38 38),Z546,Z546⟩,⟨Z1476,Z6422,Z1476,Z1476⟩,⟨Z2404,(R (R Z7772 u44 44) u108 108),Z2404,Z2404⟩,Z3633⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5367 u38 38) u50 50) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),Z6856,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2656,(R Z3982 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4191 u22 22),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u78 Z799 78),Z5426,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1762 u114 114),Z6883,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u117 Z2761 117)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4374,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1056 117),(R (R (R Z5602 u38 38) u50 50) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1911 117),(R (R Z7124 u44 44) u108 108),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4623,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5954,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2128 121),(R (R Z7470 u44 44) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3469⟩,⟨⟨(R Z620 u14 14),(R (R (R Z5202 u22 22) u50 50) u114 114),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1560,Z6642,Z1560,Z1560⟩,⟨(R Z2452 u127 127),(R (R Z7808 u44 44) u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4227 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R Z5453 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1796,Z6964,Z1796,Z1796⟩,(R u56 (R u54 Z2882 54) 56)⟩,⟨⟨(R u7 Z316 7),Z4438,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R (R Z5666 u50 50) u114 114),Z1129,Z1129⟩,⟨(R u7 Z1990 7),Z7224,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u78 Z473 78),(R (R Z4687 u50 50) u114 114),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u92 Z1373 92),Z6098,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2210 u44 44),Z7598,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3522⟩,⟨⟨(R u78 Z684 78),(R (R (R (R Z5262 u22 22) u38 38) u50 50) u114 114),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1603 u127 127),Z6743,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2504 u110 110),(R (R Z7843 u44 44) u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4283,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,(R (R (R Z5498 u50 50) u114 114) u127 127),Z917,Z917⟩,⟨Z1828,(R (R Z7005 u44 44) u108 108),Z1828,Z1828⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z333 71),Z4508,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5719 u38 38) u50 50) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2036 56),(R (R Z7287 u44 44) u108 108),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3352⟩,⟨⟨Z512,Z4799,Z512,Z512⟩,⟨(R u92 (R u84 Z1437 84) 92),Z6314,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7678 u44 44) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3593⟩,⟨⟨(R u7 Z716 7),(R (R Z5321 u50 50) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u92 Z1650 92),(R (R Z6802 u44 44) u108 108),(R u92 Z1650 92),(R u92 Z1650 92)⟩,Z2632,Z3881⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4331,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z5545 u50 50) u114 114),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1863,(R (R Z7031 u44 44) u108 108),Z1863,Z1863⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z365 71),(R (R Z4568 u50 50) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),(R (R Z5802 u50 50) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2082 u120 120),Z7389,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3415⟩,⟨⟨Z557,(R (R (R Z4853 u38 38) u50 50) u114 114),Z557,Z557⟩,⟨(R Z1495 u125 125),(R (R Z6478 u44 44) u108 108),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2415,Z7779,Z2415,Z2415⟩,Z3649⟩,⟨⟨Z754,(R Z5381 u127 127),Z754,Z754⟩,⟨(R u65 Z1703 65),Z6860,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2661,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4199 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z809,(R Z5432 u38 38),Z809,Z809⟩,⟨Z1768,(R (R Z6913 u44 44) u108 108),Z1768,Z1768⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4387,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u117 Z1064 117),(R (R Z5619 u50 50) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1954,(R (R Z7154 u44 44) u108 108),Z1954,Z1954⟩,(R u92 Z3106 92)⟩,⟨⟨(R u65 Z431 65),Z4642,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1326 92),Z5978,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z7483 u44 44) u108 108),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3488⟩,⟨⟨(R u78 Z628 78),(R Z5209 u22 22),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1571,(R (R Z6674 u44 44) u108 108),Z1571,Z1571⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7813 u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4248 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,(R (R Z5467 u50 50) u114 114),Z864,Z864⟩,⟨Z1808,Z6970,Z1808,Z1808⟩,(R u56 (R u54 Z2890 54) 56)⟩,⟨⟨(R u71 Z320 71),(R (R Z4446 u50 50) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z5679 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),(R (R Z7261 u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3317⟩,⟨⟨(R u78 Z479 78),Z4702,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z6142,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2232,(R (R Z7608 u44 44) u108 108),Z2232,Z2232⟩,Z3550⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5279 u22 22) u50 50) u114 114),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1614,Z6759,Z1614,Z1614⟩,⟨(R u57 Z2522 57),(R (R Z7849 u44 44) u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3841⟩⟩,⟨⟨⟨Z87,(R (R Z4292 u50 50) u114 114),Z87,Z87⟩,⟨(R Z940 u20 20),(R Z5510 u38 38),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1837,Z7016,Z1837,Z1837⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z337 7),(R Z4523 u38 38),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R (R (R Z5738 u38 38) u50 50) u114 114),Z1182,Z1182⟩,⟨Z2057,Z7292,Z2057,Z2057⟩,Z3372⟩,⟨⟨Z526,(R Z4812 u127 127),Z526,Z526⟩,⟨(R u92 Z1443 92),Z6358,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2336,(R (R Z7708 u44 44) u108 108),Z2336,Z2336⟩,Z3611⟩,⟨⟨(R u7 Z723 7),(R (R Z5334 u50 50) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z6817,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2640,Z3886⟩⟩,⟨⟨⟨Z182,Z4338,Z182,Z182⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z5560 u50 50) u114 114),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R Z1868 u108 108),Z7035,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z370 71),(R Z4587 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1268 121),(R (R Z5817 u50 50) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z7402,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3427⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4876,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u126 Z1530 126),(R (R Z6518 u44 44) u108 108),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2426,(R (R Z7787 u44 44) u108 108),Z2426,Z2426⟩,Z3661⟩,⟨⟨Z777,(R (R Z5397 u50 50) u114 114),Z777,Z777⟩,⟨Z1714,Z6867,Z1714,Z1714⟩,Z2665,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4214 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R (R Z5437 u50 50) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1779,Z6926,Z1779,Z1779⟩,(R u56 Z2830 56)⟩,⟨⟨(R u78 Z287 78),Z4402,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1104,(R (R Z5632 u50 50) u114 114),Z1104,Z1104⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z7168 u44 44) u108 108),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u126 Z3203 126)⟩,⟨⟨Z450,Z4666,Z450,Z450⟩,⟨Z1355,Z6018,Z1355,Z1355⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z7518 u44 44) u108 108),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3498⟩,⟨⟨(R u78 Z635 78),(R (R Z5221 u22 22) u127 127),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1580,(R (R Z6698 u44 44) u108 108),Z1580,Z1580⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7827 u44 44) u108 108),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4258,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z891 84),Z5476,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1816,(R (R Z6978 u44 44) u108 108),Z1816,Z1816⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z325 71),(R Z4467 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R (R Z5687 u50 50) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),Z7267,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3323⟩,⟨⟨(R u78 Z485 78),(R Z4771 u22 22),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u92 Z1427 92),Z6198,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2238 u108 108),(R (R Z7627 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3569⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R (R Z5298 u22 22) u50 50) u114 114),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6775 u44 44) u108 108),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 (R u117 Z2550 117) 121),Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4311 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z5515 u50 50) u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1845,Z7021,Z1845,Z1845⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z341 7),(R Z4546 u38 38),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,(R Z5760 u127 127),Z1210,Z1210⟩,⟨Z2069,Z7340,Z2069,Z2069⟩,Z3378⟩,⟨⟨Z541,Z4826,Z541,Z541⟩,⟨(R (R Z1470 u30 30) u61 61),Z6394,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7728 u44 44) u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3616⟩,⟨⟨(R u71 Z739 71),Z5347,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1675 1),Z6849,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2647,Z3939⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4346 u50 50) u114 114),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R Z5575 u50 50) u114 114),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R Z1893 u38 38),(R (R Z7049 u44 44) u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u1 Z392 1),Z4595,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R (R (R Z5827 u50 50) u114 114) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2112 121),Z7420,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3434⟩,⟨⟨(R u92 Z578 92),(R (R Z4889 u50 50) u114 114),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u126 Z1541 126),(R (R Z6586 u44 44) u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2432,(R (R Z7792 u44 44) u108 108),Z2432,Z2432⟩,Z3696⟩,⟨⟨(R u78 Z785 78),(R (R (R Z5407 u50 50) u114 114) u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1743,Z6872,Z1743,Z1743⟩,Z2674,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4030,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u78 Z796 78),Z5422,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R Z1759 u114 114),(R (R Z6879 u44 44) u108 108),(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u84 Z2712 84)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4367 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,(R (R Z5592 u50 50) u114 114),Z1051,Z1051⟩,⟨(R u117 Z1903 117),Z7098,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u65 Z418 65),(R Z4618 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,(R (R (R Z5856 u50 50) u114 114) u127 127),Z1288,Z1288⟩,⟨(R u121 Z2123 121),(R (R Z7457 u44 44) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3445⟩,⟨⟨(R u92 Z589 92),(R Z5194 u22 22),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1553,Z6622,Z1553,Z1553⟩,⟨Z2449,Z7801,Z2449,Z2449⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4222 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),Z5446,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1792,(R (R Z6942 u44 44) u108 108),Z1792,Z1792⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z292,Z4431,Z292,Z292⟩,⟨(R Z1126 u118 118),(R Z5646 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1984 7),(R (R Z7211 u44 44) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z462 u14 14),(R (R Z4675 u50 50) u114 114),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1365 u28 28),(R (R Z6086 u44 44) u108 108),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2200,(R (R Z7557 u44 44) u108 108),Z2200,Z2200⟩,Z3517⟩,⟨⟨(R u78 Z680 78),(R (R Z5246 u22 22) u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1600,(R (R Z6727 u44 44) u108 108),Z1600,Z1600⟩,⟨(R (R Z2501 u108 108) u110 110),Z7835,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4271 u38 38),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),(R Z5493 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1822,Z6989,Z1822,Z1822⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z330 71),(R (R Z4490 u50 50) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5711 u38 38) u50 50) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),(R (R Z7279 u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3339⟩,⟨⟨Z497,(R (R Z4783 u22 22) u127 127),Z497,Z497⟩,⟨(R u92 (R u84 Z1434 84) 92),Z6282,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2310,Z7657,Z2310,Z2310⟩,Z3579⟩,⟨⟨(R u7 Z710 7),Z5314,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u92 Z1643 92),Z6788,(R u92 Z1643 92),(R u92 Z1643 92)⟩,Z2623,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4322,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R Z5531 u127 127),Z969,Z969⟩,⟨Z1856,Z7026,Z1856,Z1856⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z362 71),Z4559,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1225 84),Z5789,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2079 u120 120),Z7375,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3388⟩,⟨⟨Z547,(R (R Z4843 u50 50) u114 114),Z547,Z547⟩,⟨Z1485,(R (R Z6434 u44 44) u108 108),Z1485,Z1485⟩,⟨Z2407,Z7774,Z2407,Z2407⟩,Z3642⟩,⟨⟨(R u71 Z748 71),(R (R Z5372 u38 38) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z6857,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2657,(R Z3983 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4192 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u78 Z800 78),Z5429,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R Z1763 u114 114),Z6905,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u117 Z2764 117)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4379 u38 38),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1058 117),(R (R Z5607 u38 38) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z7138,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z4627 u50 50) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5958,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2131,Z7471,Z2131,Z2131⟩,Z3471⟩,⟨⟨(R Z621 u14 14),(R Z5203 u22 22),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1562,Z6646,Z1562,Z1562⟩,⟨(R Z2453 u127 127),Z7809,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4230 u22 22) u50 50) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5458 u38 38) u50 50) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1797,Z6965,Z1797,Z1797⟩,(R u56 Z2884 56)⟩,⟨⟨(R u7 Z317 7),Z4439,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),Z5672,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R (R Z7234 u44 44) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3303 126)⟩,⟨⟨Z476,(R (R Z4688 u50 50) u114 114),Z476,Z476⟩,⟨(R u92 Z1374 92),Z6102,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R Z2212 u44 44),(R (R Z7601 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3524⟩,⟨⟨(R u78 Z686 78),(R Z5268 u22 22),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1604 u127 127),(R (R Z6744 u44 44) u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z7844 u44 44) u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4289 u50 50) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z932,(R Z5502 u127 127),Z932,Z932⟩,⟨Z1830,Z7006,Z1830,Z1830⟩,(R u121 Z2953 121)⟩,⟨⟨Z334,(R Z4510 u127 127),Z334,Z334⟩,⟨(R u71 Z1172 71),(R (R Z5724 u38 38) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2047 56),(R (R Z7288 u44 44) u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3353⟩,⟨⟨Z514,Z4800,Z514,Z514⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z6334 u44 44) u108 108),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7682 u44 44) u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3595⟩,⟨⟨(R u7 Z719 7),Z5322,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u92 Z1651 92),Z6811,(R u92 Z1651 92),(R u92 Z1651 92)⟩,Z2633,Z3882⟩⟩,⟨⟨⟨Z163,Z4332,Z163,Z163⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5550 u127 127),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R Z1865 u108 108),(R (R Z7032 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z367 71),Z4570,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),(R (R Z5805 u50 50) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z7390,Z2083,Z2083⟩,Z3422⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4869,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1496 u125 125),Z6482,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2418,Z7780,Z2418,Z2418⟩,Z3651⟩,⟨⟨Z758,(R (R Z5384 u50 50) u114 114),Z758,Z758⟩,⟨(R u65 Z1704 65),Z6861,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2662,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4200 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z5433,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,Z6916,Z1770,Z1770⟩,(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4391,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u117 Z1067 117),(R Z5624 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,(R (R Z7163 u44 44) u108 108),Z1957,Z1957⟩,(R u92 Z3115 92)⟩,⟨⟨Z436,(R Z4646 u127 127),Z436,Z436⟩,⟨(R u92 Z1328 92),Z5998,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z7484 u44 44) u108 108),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3489⟩,⟨⟨(R u78 Z629 78),(R Z5212 u22 22),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1572,Z6686,Z1572,Z1572⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7815,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4251 u22 22) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z885 u20 20) u22 22),Z5468,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1813,Z6973,Z1813,Z1813⟩,(R u56 (R u54 Z2891 54) 56)⟩,⟨⟨(R u71 Z321 71),(R (R Z4447 u50 50) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5680,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z7263,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3318⟩,⟨⟨Z482,(R Z4706 u127 127),Z482,Z482⟩,⟨(R u92 Z1424 92),(R (R Z6154 u44 44) u108 108),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2233,(R (R Z7614 u44 44) u108 108),Z2233,Z2233⟩,Z3563⟩,⟨⟨(R u78 Z695 78),(R (R Z5284 u22 22) u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6760 u44 44) u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7851 u44 44) u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3854⟩⟩,⟨⟨⟨Z88,Z4294,Z88,Z88⟩,⟨(R Z942 u20 20),Z5511,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1839 u44 44),(R (R Z7018 u44 44) u108 108),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z338 7),(R Z4527 u38 38),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 Z1202 56),(R (R (R Z5741 u38 38) u50 50) u114 114),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2058,Z7295,Z2058,Z2058⟩,Z3373⟩,⟨⟨Z529,Z4813,Z529,Z529⟩,⟨Z1447,Z6370,Z1447,Z1447⟩,⟨Z2339,(R (R Z7714 u44 44) u108 108),Z2339,Z2339⟩,Z3613⟩,⟨⟨(R u7 Z725 7),(R Z5339 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R (R Z6825 u44 44) u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2644,Z3895⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4339,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R (R Z5566 u50 50) u114 114),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R Z1869 u108 108),Z7036,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u57 Z3033 57)⟩,⟨⟨Z386,Z4590,Z386,Z386⟩,⟨(R u121 Z1270 121),(R Z5822 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2097 57),(R (R Z7407 u44 44) u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3428⟩,⟨⟨Z573,(R (R Z4877 u50 50) u114 114),Z573,Z573⟩,⟨(R u126 Z1533 126),Z6522,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2428,Z7789,Z2428,Z2428⟩,Z3663⟩,⟨⟨(R Z779 u14 14),Z5398,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R Z1735 u38 38) u50 50),Z6868,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,Z2666,(R Z4006 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4215 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z825 1),Z5438,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1787,Z6929,Z1787,Z1787⟩,(R u56 Z2833 56)⟩,⟨⟨(R u78 Z288 78),Z4414,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1105,(R Z5637 u127 127),Z1105,Z1105⟩,⟨(R (R Z1975 u110 110) u118 118),Z7172,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u126 Z3206 126)⟩,⟨⟨Z454,(R Z4670 u127 127),Z454,Z454⟩,⟨Z1358,Z6022,Z1358,Z1358⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R Z7535 u44 44) u108 108),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3500⟩,⟨⟨Z641,(R Z5222 u22 22),Z641,Z641⟩,⟨Z1581,Z6702,Z1581,Z1581⟩,⟨Z2488,(R (R Z7828 u44 44) u108 108),Z2488,Z2488⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4259,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),(R Z5480 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1817,Z6979,Z1817,Z1817⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z326 71),(R Z4471 u38 38),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R Z5692 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),(R (R Z7268 u44 44) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3325⟩,⟨⟨Z486,(R Z4774 u22 22),Z486,Z486⟩,⟨(R u92 (R u84 Z1428 84) 92),Z6206,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R Z2239 u108 108),(R (R Z7628 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3570⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R (R Z5301 u22 22) u50 50) u114 114),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u92 Z1633 92),Z6777,(R u92 Z1633 92),(R u92 Z1633 92)⟩,(R u121 (R u117 Z2551 117) 121),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4314,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),Z5516,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1847,Z7022,Z1847,Z1847⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z342 7),(R (R Z4550 u38 38) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1213 84),(R (R Z5768 u50 50) u114 114),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2071,Z7350,Z2071,Z2071⟩,Z3382⟩,⟨⟨Z543,(R (R Z4832 u50 50) u114 114),Z543,Z543⟩,⟨(R (R Z1471 u30 30) u61 61),Z6398,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7729 u44 44) u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3618⟩,⟨⟨(R u71 Z740 71),(R Z5351 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),Z6851,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2649,Z3947⟩⟩,⟨⟨⟨Z189,(R (R Z4347 u50 50) u114 114),Z189,Z189⟩,⟨(R u84 Z1019 84),(R (R (R Z5576 u50 50) u114 114) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1894 u38 38) u53 53),Z7073,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4598 u50 50) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R (R Z5838 u50 50) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2115 121),Z7431,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3437⟩,⟨⟨(R u92 Z580 92),(R (R Z4892 u50 50) u114 114),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6594,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2434,(R (R Z7793 u44 44) u108 108),Z2434,Z2434⟩,Z3707⟩,⟨⟨(R u78 Z787 78),(R Z5411 u127 127),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1749,(R (R Z6874 u44 44) u108 108),Z1749,Z1749⟩,(R u56 Z2683 56),Z4019⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27803 ok27803)
