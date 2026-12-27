import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s33000 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490121) (lf 1044957166320730182) (lf 57349)) (node (lf 10846928735012479320070) (lf 100067638165556) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1613893) (lf 9150566961834990714964) (lf 1613893) (lf 1613893)) (node (lf 131407277777123) (lf 6494001592850987663380) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 614411) (lf 3416479) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 136354072559706) (lf 4228243499) (lf 4228243499)) (node (lf 5436448837) (lf 134703328313412) (lf 5436448837) (lf 5436448837)) (node (lf 7584210993) (lf 7231916392896497319958) (lf 7584210993) (lf 7584210993))) (node (node (lf 3422724115) (lf 136347495137291) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503578646) (lf 8412634126500250615852) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916739) (lf 101164197134344) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563509310) (lf 882806692772347936) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214846487) (lf 116554004594699) (lf 2214846487) (lf 2214846487)) (node (lf 69823216705583) (lf 9150449853951027707962) (lf 69823216705583) (lf 69823216705583)) (node (lf 105785658228184424664121374) (lf 7231844329804901122060) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440925) (lf 855780690921766960) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 12416508041) (lf 139650191573046) (lf 12416508041) (lf 12416508041)) (node (lf 954875284410613892) (lf 1144039658134208598) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66528037642343) (lf 8560081965106489327636) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918828891447050372) (lf 11543085067) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416622125) (lf 1026919677798285340) (lf 35737416622125) (lf 35737416622125)) (node (lf 990906280989720716) (lf 6272559592575707807752) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007219) (lf 8560172038198548529174) (lf 2007219) (lf 2007219))) (node (node (lf 46732801187861) (lf 954862082686615563) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 1035926877187407924) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641470487) (lf 936823494653034504) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249018049) (lf 1044923081460072480) (lf 17249018049) (lf 17249018049))) (node (node (lf 12819095703) (lf 1008926169741606923) (lf 12819095703) (lf 12819095703)) (node (lf 140200551866551) (lf 8412670166292385923136) (lf 140200551866551) (lf 140200551866551)) (node (lf 193520556818512) (lf 7231916387398939181068) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195179) (lf 936853188446388286) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 15033172040) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453701) (lf 1117018059967430756) (lf 44535120453701) (lf 44535120453701)) (node (lf 15973761226) (lf 8560172037099036901396) (lf 15973761226) (lf 15973761226))) (node (node (lf 1302663) (lf 14630838362) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 7516897308) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714443) (lf 7010438362724686807048) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 7674566195271317061658) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777044239291965446) (lf 864793387331960843) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1414164371814629402) (lf 1026919678603984948) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224209946) (lf 6272559594774731063308) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293449) (lf 1071957877524906022) (lf 3293449) (lf 3293449))) (node (node (lf 123156108132496) (lf 126453166243942) (lf 123156108132496) (lf 123156108132496)) (node (lf 106115691421873) (lf 1117004865827602504) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345375905) (lf 7674755338759085572108) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408183) (lf 999913478834339920) (lf 3408183) (lf 3408183)))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (node (lf 103915728511147) (lf 125358553464916) (lf 103915728511147) (lf 103915728511147)) (node (lf 12175202411205714526218) (lf 134699570216972) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 69826572574767) (lf 7453178242589612261398) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5436088337) (lf 17046683659) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 8043600165833586163756) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461298454544) (lf 7674566185375712411656) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 25233924214) (lf 909811792090808346) (lf 25233924214) (lf 25233924214))) (node (node (lf 120407194820755) (lf 105560632983563) (lf 120407194820755) (lf 120407194820755)) (node (lf 855786745484361882) (lf 9150503894947532996662) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305045) (lf 675616914617319436) (lf 15101305045) (lf 15101305045)) (node (lf 3227925) (lf 909828291207708714) (lf 3227925) (lf 3227925))) (node (node (lf 12013887651) (lf 917532) (lf 12013887651) (lf 12013887651)) (node (lf 9445602264933595545760) (lf 1117019159478976584) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108474425541) (lf 828747003763834900) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440961) (lf 8191291221909447508030) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548869) (lf 3260747) (lf 548869) (lf 548869)) (node (lf 12282290339) (lf 126455917625396) (lf 12282290339) (lf 12282290339)) (node (lf 55531042054213) (lf 1026937270790029396) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 7453232284685629177876) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 3441023) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 15033303136) (lf 7449600047) (lf 7449600047)) (node (lf 121510062301387) (lf 5460866824533992112136) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584161841) (lf 101165136658454) (lf 7584161841) (lf 7584161841))) (node (node (lf 5570224147) (lf 864785690750451723) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091751) (lf 1116987273641639980) (lf 105015777091751) (lf 105015777091751)) (node (lf 981901281160872082) (lf 1044936277747367944) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140204310388927) (lf 999900283084193824) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4228112411) (lf 116555749425163) (lf 4228112411) (lf 4228112411)) (node (lf 96114251522628260181950494) (lf 918836586081779770) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862863) (lf 8560009903114404757516) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211553) (lf 7674728336952530599984) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 1450121) (lf 12483166266) (lf 1450121) (lf 1450121)) (node (lf 1026937276964839556) (lf 8412724223781565628506) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129454227529) (lf 909828289731313684) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 253963) (lf 12483354682) (lf 253963) (lf 253963)) (node (lf 62126769446957) (lf 112155286896668) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376005711) (lf 7231790284410349322248) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 1044917583901933590) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283283) (lf 98963563118603) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526455) (lf 8486421107193269551156) (lf 12953526455) (lf 12953526455)) (node (lf 65426780905495) (lf 7674755336560062316552) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 8560226086891635212320) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 1144034160575987723) (lf 1318945) (lf 1318945)) (node (lf 7084410014100092207262) (lf 9150566950839874437184) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025212113) (lf 101164465569804) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178801) (lf 909834889216999492) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (node (lf 102816082665643) (lf 16643981384) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120453641) (lf 9372063008604333998182) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857051963562) (lf 1044916484390305812) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695903) (lf 15301927012) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 125351842578460) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412365) (lf 7674521149379438624776) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986798679) (lf 7453232287984164061210) (lf 7986798679) (lf 7986798679))) (node (node (lf 86871553228934) (lf 1026922976333217803) (lf 86871553228934) (lf 86871553228934)) (node (lf 105016045559979) (lf 7084387493895012302902) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066955) (lf 7231790286609372577804) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 8191237165519779430438) (lf 3244301) (lf 3244301))) (node (node (lf 123158188531856) (lf 12080021532) (lf 123158188531856) (lf 123158188531856)) (node (lf 141300197744825) (lf 125351037157448) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913024067) (lf 6493929535256949604372) (lf 6913024067) (lf 6913024067)) (node (lf 3391803) (lf 1071978769453793374) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3506547) (lf 1122313) (lf 1122313)) (node (lf 103915460059277) (lf 139652204838996) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893214411) (lf 1103489670912180246) (lf 13893214411) (lf 13893214411)) (node (lf 13503584177088541343790) (lf 7010483406417541988374) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 11879456909) (lf 102258473926667) (lf 11879456909) (lf 11879456909)) (node (lf 12148170901) (lf 837764093523214380) (lf 12148170901) (lf 12148170901)) (node (lf 1008921229322190992) (lf 7231871349203642138632) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018041) (lf 8560199061995336056858) (lf 17249018041) (lf 17249018041))) (node (node (lf 981871590588432522) (lf 9329049672) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953559221) (lf 981884781841825846) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 6272586616372495335436) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 7453367404769078444074) (lf 3227927) (lf 3227927))) (node (node (lf 1876131) (lf 100067101294636) (lf 1876131) (lf 1876131)) (node (lf 1597507) (lf 9150539935839179931724) (lf 1597507) (lf 1597507)) (node (lf 1099005867797004484) (lf 7453178241490100633620) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3457347) (lf 936856480001867844) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 286739) (lf 3244369) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 102266795671606) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289283) (lf 1026940568519524438) (lf 117111747289283) (lf 117111747289283)) (node (lf 1071984270166999206) (lf 8781397857995132813332) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 81000833945388945089052676) (lf 1105931) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 136354743648356) (lf 16040468655) (lf 16040468655)) (node (lf 121510062301381) (lf 6272523563778688778248) (lf 121510062301381) (lf 121510062301381)) (node (lf 974899) (lf 1044936278686892054) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 1008900880973791243) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 1035922479812231212) (lf 135802102669463) (lf 135802102669463)) (node (lf 186922681532436) (lf 7674701293364533772296) (lf 186922681532436) (lf 186922681532436)) (node (lf 1153061708850118846) (lf 8560145022098342395936) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 6375858207) (lf 125351037157387) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117051) (lf 1026922977138868282) (lf 140200686117051) (lf 140200686117051)) (node (lf 1144037465621479630) (lf 7453232280287582666764) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326241) (lf 1044931877553094704) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 1908873) (lf 12885606464) (lf 1908873) (lf 1908873)) (node (lf 47834058006599) (lf 9371981937213971415130) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257893) (lf 1071957876316946452) (lf 15638257893) (lf 15638257893))) (node (node (lf 81605370723245044590002182) (lf 1105992) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124835161333678096) (lf 126450682888220) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449731147) (lf 8191020976244990836744) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 8781559988681230073878) (lf 2040053) (lf 2040053))) (node (node (lf 116560313360530) (lf 864791188308672523) (lf 116560313360530) (lf 116560313360530)) (node (lf 136902151184565) (lf 1026919677798563892) (lf 136902151184565) (lf 136902151184565)) (node (lf 1835220) (lf 8191291192222633558024) (lf 1835220) (lf 1835220)) (node (lf 3449251) (lf 7453277330577507614758) (lf 3449251) (lf 3449251))) (node (node (lf 10625612834976808796176) (lf 1144037459110920203) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9371810785588483047582) (lf 1035933474928508992) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 141302345490641) (lf 1044936278015803404) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309873) (lf 1071964475802632260) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221601413) (lf 3457381) (lf 13221601413) (lf 13221601413)) (node (lf 12550758563) (lf 123158993305676) (lf 12550758563) (lf 12550758563)) (node (lf 57729259970569) (lf 1103473177297993736) (lf 57729259970569) (lf 57729259970569)) (node (lf 827469) (lf 8191291198819703324692) (lf 827469) (lf 827469))) (node (node (lf 1140957193) (lf 15435874315) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 810742495758942252) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192783) (lf 828747002958528520) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130743) (lf 882806692369694746) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 1144016568389681163) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 9150422830154240180278) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253867210) (lf 8191020978444014092300) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162383) (lf 7674755353052736733222) (lf 3162383) (lf 3162383))) (node (node (lf 6644097059) (lf 589852) (lf 6644097059) (lf 6644097059)) (node (lf 106115557171377) (lf 119854284357704) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789635) (lf 675621312663830548) (lf 15369789635) (lf 15369789635)) (node (lf 3162431) (lf 8191237178713918963774) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1188989884648439812) (lf 3408249) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12684992653) (lf 15435874390) (lf 12684992653) (lf 12684992653)) (node (lf 14698537163) (lf 134700912394272) (lf 14698537163) (lf 14698537163)) (node (lf 16040911023) (lf 8191075027137100775446) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940553) (lf 116553869918219) (lf 14026940553) (lf 14026940553)) (node (lf 12685058197) (lf 7822284272944942678060) (lf 12685058197) (lf 12685058197)) (node (lf 123159329734800) (lf 6494019600652427411464) (lf 123159329734800) (lf 123159329734800)) (node (lf 2105533) (lf 747685503771656224) (lf 2105533) (lf 2105533))) (node (node (lf 18143888236565) (lf 1008918473160097803) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 8486529194683838267446) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 7231817308207136849932) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162395) (lf 8191264189316566958122) (lf 3162395) (lf 3162395))) (node (node (lf 1876141) (lf 112161729380396) (lf 1876141) (lf 1876141)) (node (lf 5570617411) (lf 9150593979034708475980) (lf 5570617411) (lf 5570617411)) (node (lf 57731273252903) (lf 828750302298767380) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342661) (lf 8560226106682844512324) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 1106053) (lf 1106053)) (node (lf 1908903) (lf 123157516910646) (lf 1908903) (lf 1908903)) (node (lf 117111747289221) (lf 1035951066443415638) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 7010555462912068419604) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 229383) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819226791) (lf 139653412798566) (lf 12819226791) (lf 12819226791)) (node (lf 990906280989769924) (lf 5534689829625983565832) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1666396739890462770) (lf 8560145016600784257046) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013756563) (lf 819754091852234763) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 8412553066105004310580) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832803989) (lf 7674728314962298044424) (lf 14832803989) (lf 14832803989)) (node (lf 17249067257) (lf 8560172043696106668064) (lf 17249067257) (lf 17249067257))) (node (node (lf 14966595743) (lf 136348502523990) (lf 14966595743) (lf 14966595743)) (node (lf 140200686117039) (lf 918839882200711232) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144037465621381278) (lf 765688907164893196) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3260711) (lf 8781560002974881234992) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3244383) (lf 872488965) (lf 872488965)) (node (lf 15637880969) (lf 12885819456) (lf 15637880969) (lf 15637880969)) (node (lf 56630687948871) (lf 1117015860944175200) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040878283) (lf 8191210134026410508308) (lf 16040878283) (lf 16040878283))) (node (node (lf 1433745) (lf 14228185172) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 112157702848540) (lf 12953460909) (lf 12953460909)) (node (lf 14027448523) (lf 5903633718300100444168) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 7010483408616565243930) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 981884780365135883) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 9150566944242804670516) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 5534689831825006821388) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 909828290939273254) (lf 3178761) (lf 3178761))) (node (node (lf 10625756967207516209168) (lf 1117018060974129252) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 175926223028272) (lf 112155958018120) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709890896033) (lf 909804095509413900) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473717) (lf 127555697705030) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 3288703019) (lf 136353133035596) (lf 3288703019) (lf 3288703019)) (node (lf 12101532530700077023240) (lf 1103496267042521096) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 69826572574823) (lf 5903651740395191353366) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731785) (lf 1138800) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 810742498443296812) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192777) (lf 7010483398720960593928) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144050661371723958) (lf 1044936278955327514) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 85231410240267290920763402) (lf 105558888153099) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844221098) (lf 9150449851752004452406) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999919527894007962) (lf 6124994649384040972300) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293455) (lf 8560226090190170095654) (lf 3293455) (lf 3293455))) (node (node (lf 1859747) (lf 14630469660) (lf 1859747) (lf 1859747)) (node (lf 141300197695665) (lf 1035953265466703944) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859779) (lf 8559964871516177481748) (lf 1859779) (lf 1859779)) (node (lf 3309887) (lf 1044939574134489150) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 123159932829786) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921925) (lf 16443179078) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773452463) (lf 747680006213517334) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7674638256168252833928) (lf 125351036682251) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307581975) (lf 1026915279751938092) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107619411) (lf 792708305905909768) (lf 6107619411) (lf 6107619411)) (node (lf 2089087) (lf 7453250305681208459296) (lf 2089087) (lf 2089087))) (node (node (lf 1279039888305635340) (lf 112157702848523) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 69823350956087) (lf 9372062982216054931510) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451407) (lf 8559982881516640485388) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293467) (lf 101166881488944) (lf 3293467) (lf 3293467))) (node (node (lf 15369347205) (lf 125355869110316) (lf 15369347205) (lf 15369347205)) (node (lf 14161584323) (lf 9371972922318135263308) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 7453205263087864905748) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 1044946171204288582) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 1071984262045827142) (lf 90117)) (node (lf 10847144907794593103878) (lf 12080185396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 46734412128323) (lf 8412724220483030745172) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108608643239) (lf 828753600833699860) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1155211) (lf 3359103) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 139652607492186) (lf 7449468971) (lf 7449468971)) (node (lf 44535388872717) (lf 134704133701702) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913457) (lf 792716002487304214) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5570207763) (lf 810742494416699403) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544503480342) (lf 918828889500385324) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14295916691) (lf 909828288926007304) (lf 14295916691) (lf 14295916691)) (node (lf 141304358953199) (lf 101165807747104) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 4228128799) (lf 981901273039798283) (lf 4228128799) (lf 4228128799)) (node (lf 96111964126363120197550110) (lf 918836583665827898) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658228184424395685918) (lf 720652910891106316) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3490077) (lf 7453340386469849055280) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (node (lf 15637880999) (lf 105565599039546) (lf 15637880999) (lf 15637880999)) (node (lf 1026932878448541828) (lf 126451354222678) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454243913) (lf 855785094202769428) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 253969) (lf 11543863340) (lf 253969) (lf 253969)) (node (lf 62125695688749) (lf 864791188308672540) (lf 62125695688749) (lf 62125695688749)) (node (lf 1695823) (lf 6493920521460625080328) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 909809593067552790) (lf 2023651) (lf 2023651))) (node (node (lf 10182836931262867980292) (lf 98961818288139) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651826838) (lf 98963563282484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 999873890375745544) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248821441) (lf 7674755349754201849888) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966579351) (lf 1026940568519524363) (lf 14966579351) (lf 14966579351)) (node (lf 140200551866543) (lf 954868681635692608) (lf 140200551866543) (lf 140200551866543)) (node (lf 193520556818464) (lf 792710504929165324) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244331) (lf 999903583229689918) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 10994466657705893576714) (lf 15301640264) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729259987013) (lf 1144039658134306916) (lf 57729259987013) (lf 57729259987013)) (node (lf 15973761194) (lf 909808493555925012) (lf 15973761194) (lf 15973761194))) (node (node (lf 1433735) (lf 14630469643) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 136347495612444) (lf 1466419) (lf 1466419)) (node (lf 16040845519) (lf 7231799291609604079624) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 8560009910810986151962) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546408279781031942) (lf 918836583665713163) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814563866) (lf 9371972909123995729972) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558295504352788506) (lf 6493920523659648335884) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326217) (lf 7453340380972290916390) (lf 3326217) (lf 3326217))) (node (node (lf 123158188531870) (lf 136347495825419) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115691421857) (lf 116555749425224) (lf 106115691421857) (lf 106115691421857)) (node (lf 9445746397716005126304) (lf 8560199054298754662412) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3424567) (lf 1044949475108126800) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122439) (lf 3391859) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 126458065109076) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175256455500821782538) (lf 1103475377126588436) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 69826438291535) (lf 6125039690877872898070) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219409) (lf 94560953008139) (lf 5436219409) (lf 5436219409)) (node (lf 20669964338) (lf 819749697698054188) (lf 20669964338) (lf 20669964338)) (node (lf 123709085573325) (lf 8191075019440519381000) (lf 123709085573325) (lf 123709085573325)) (node (lf 25233924200) (lf 936833390257684506) (lf 25233924200) (lf 25233924200))) (node (node (lf 120409073901723) (lf 1144019866924613643) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559227) (lf 8412670160794827784246) (lf 12953559227) (lf 12953559227)) (node (lf 15101305037) (lf 7453160222693544607756) (lf 15101305037) (lf 15101305037)) (node (lf 3277077) (lf 936849888971980842) (lf 3277077) (lf 3277077))) (node (node (lf 15235113123) (lf 16643981340) (lf 15235113123) (lf 15235113123)) (node (lf 9445602264933595480224) (lf 136347495825480) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15638241507) (lf 7010456383720266088468) (lf 15638241507) (lf 15638241507)) (node (lf 3506497) (lf 8560226103384309628990) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3342667) (lf 155659) (lf 155659)) (node (lf 12282355879) (lf 12080513076) (lf 12282355879) (lf 12282355879)) (node (lf 55531042086981) (lf 9371972926716181774420) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941351) (lf 7674593213570546450452) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 139653010145376) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082829) (lf 5534653800828964536328) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454063665) (lf 909828289865531414) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 918828887084204043) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 1026915280557473836) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 1071957875511640072) (lf 1744981) (lf 1744981)) (node (lf 140204310257855) (lf 1044936279357980704) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375596059) (lf 1117009263874179083) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405495) (lf 954865383100809274) (lf 106115691405495) (lf 106115691405495)) (node (lf 140202833862815) (lf 6272640659568023879692) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244321) (lf 8191237171017337569328) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 1908913) (lf 139650460008506) (lf 1908913) (lf 1908913)) (node (lf 43435608825923) (lf 8486511200076538052698) (lf 43435608825923) (lf 43435608825923)) (node (lf 66527500738633) (lf 936849887495585812) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385055) (lf 12482723851) (lf 385055) (lf 385055)) (node (lf 11215908654132681342992) (lf 5771952156) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449747535) (lf 666607516339306504) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 7674755344256643710998) (lf 1859763) (lf 1859763))) (node (node (lf 117110136283269) (lf 1116991671687872523) (lf 117110136283269) (lf 117110136283269)) (node (lf 136902151184567) (lf 918833287546896436) (lf 136902151184567) (lf 136902151184567)) (node (lf 12618104422856248672326) (lf 8191264170624869285896) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227907) (lf 828755801064947750) (lf 3227907) (lf 3227907))) (node (node (lf 35736342749213) (lf 1026943867054456843) (lf 35736342749213) (lf 35736342749213)) (node (lf 9371810785588751548590) (lf 9371954901322555981888) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15101321425) (lf 909828289194442764) (lf 15101321425) (lf 15101321425)) (node (lf 3211569) (lf 936856486981271620) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 17046683720) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 1144050653250650224) (lf 57729259986953) (lf 57729259986953)) (node (lf 925797) (lf 7674755343157132083220) (lf 925797) (lf 925797))) (node (node (lf 1695919) (lf 15301640203) (lf 1695919) (lf 1695919)) (node (lf 3691405347) (lf 1144039658134208540) (lf 3691405347) (lf 3691405347)) (node (lf 62127843434573) (lf 8191029983444245594120) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986798647) (lf 7453250302382673575962) (lf 7986798647) (lf 7986798647))) (node (node (lf 100065692762246) (lf 102262098051083) (lf 100065692762246) (lf 100065692762246)) (node (lf 105016045559963) (lf 8043618185729653817398) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066907) (lf 666609715362562060) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 909818389160575014) (lf 3260685) (lf 3260685))) (node (node (lf 1335331) (lf 12214255644) (lf 1335331) (lf 1335331)) (node (lf 106115691323553) (lf 7516897352) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913024035) (lf 828744804740546580) (lf 6913024035) (lf 6913024035)) (node (lf 3440955) (lf 1071984267011932264) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1188959098322862084) (lf 3539315) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12685025453) (lf 14630469718) (lf 12685025453) (lf 12685025453)) (node (lf 120410282221763) (lf 134700241305622) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503584176538181550126) (lf 7231844335302459260950) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14026940557) (lf 105557411463179) (lf 14026940557) (lf 14026940557)) (node (lf 12685090997) (lf 7527109346167288709164) (lf 12685090997) (lf 12685090997)) (node (lf 114912791199888) (lf 747672309632122888) (lf 114912791199888) (lf 114912791199888)) (node (lf 16712016057) (lf 8191291202118238208026) (lf 16712016057) (lf 16712016057))) (node (node (lf 981886983952621706) (lf 954875276826345483) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12953559213) (lf 9150566945342316298294) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034775) (lf 6493947545257412608012) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 909820588183830570) (lf 3277079) (lf 3277079))) (node (node (lf 15369347235) (lf 102266124582956) (lf 15369347235) (lf 15369347235)) (node (lf 4765294659) (lf 1117004865827684428) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 7674539170375017906196) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 999906875724578884) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548883) (lf 3260753) (lf 548883) (lf 548883)) (node (lf 1450151) (lf 105565330604086) (lf 1450151) (lf 1450151)) (node (lf 125907840311491) (lf 1035947767908483158) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108013067185963174) (lf 828755799856988180) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 81000834017446539126980612) (lf 100064618266635) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 139653278580836) (lf 11745452199) (lf 11745452199)) (node (lf 114912724033677) (lf 828739306377019400) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 1071957876451164182) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 1026915279751708683) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 9150620983040286703660) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916741) (lf 8191210127429340741640) (lf 14295916741) (lf 14295916741)) (node (lf 1153061708849987774) (lf 882793492593016864) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10805829787) (lf 125353654517846) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372719) (lf 9371972912422530613306) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008928926708908190) (lf 8560036924712169029644) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162407) (lf 7674755358550294872112) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3539291) (lf 1597603) (lf 1597603)) (node (lf 12416589961) (lf 123158187999296) (lf 12416589961) (lf 12416589961)) (node (lf 56630151028807) (lf 1144034160576168026) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712016103) (lf 855765297758978068) (lf 16712016103) (lf 16712016103))) (node (node (lf 1187979) (lf 589835) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 1008918473160097820) (lf 11879702701) (lf 11879702701)) (node (lf 6375989319) (lf 8559955857719852957704) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 8560226081394077073430) (lf 2007269) (lf 2007269))) (node (node (lf 954862087049461892) (lf 918834384642424843) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711622837) (lf 98963563397172) (lf 16711622837) (lf 16711622837)) (node (lf 2031828) (lf 8560226073697495678984) (lf 2031828) (lf 2031828)) (node (lf 3514795) (lf 855785095410728998) (lf 3514795) (lf 3514795))) (node (node (lf 10625756950164884652048) (lf 1035953267949748324) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9371806279240076607646) (lf 1116998268758130752) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123710025113761) (lf 855760899712466956) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375413) (lf 111063023042630) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1220741) (lf 3457383) (lf 1220741) (lf 1220741)) (node (lf 6862972516324592599178) (lf 125358016593996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729796874249) (lf 134702523547656) (lf 57729796874249) (lf 57729796874249)) (node (lf 827437) (lf 8560226080294565445652) (lf 827437) (lf 827437))) (node (node (lf 2214731789) (lf 917511) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 7527082324569524437036) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 693629114103578632) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783975) (lf 101165405093914) (lf 17114783975) (lf 17114783975))) (node (node (lf 32437673631771) (lf 105557948629003) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276699) (lf 8043645207327418089526) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867162) (lf 8559955859918876213260) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211535) (lf 8191264187117543702566) (lf 3211535) (lf 3211535))) (node (node (lf 1368227) (lf 13690830876) (lf 1368227) (lf 1368227)) (node (lf 106115557171361) (lf 1144034160575987784) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892579) (lf 7453160227091591118868) (lf 1892579) (lf 1892579)) (node (lf 3211583) (lf 909831583300108350) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1188989885118226438) (lf 3424633) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 846773498580123788) (lf 917590) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698504387) (lf 1103492970118201376) (lf 14698504387) (lf 14698504387)) (node (lf 17114718415) (lf 8560009908611962896406) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879587985) (lf 5771591691) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 864785693971841068) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 828755799051681800) (lf 5839167571) (lf 5839167571)) (node (lf 2007229) (lf 7453232291282698944544) (lf 2007229) (lf 2007229))) (node (node (lf 18143888236557) (lf 1026932871938015243) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244535) (lf 1026920778115612726) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701855) (lf 693631313126834188) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195163) (lf 8560199070791429079082) (lf 3195163) (lf 3195163))) (node (node (lf 1482885) (lf 116559775957036) (lf 1482885) (lf 1482885)) (node (lf 6644359235) (lf 8486529206778466173004) (lf 6644359235) (lf 6644359235)) (node (lf 61029808365639) (lf 7010483405318030360596) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162439) (lf 8560289157077627813956) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 1138821) (lf 1138821)) (node (lf 12416589991) (lf 125356540198966) (lf 12416589991) (lf 12416589991)) (node (lf 125907840311429) (lf 123152819290198) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243941) (lf 792714902975676436) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 918813498284261508) (lf 1105948) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040452263) (lf 16643981424) (lf 16040452263) (lf 16040452263)) (node (lf 8117504253868195217548) (lf 5682263782215928414216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023669) (lf 882787995034877974) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 837768490630152203) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 864790089333997620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295802005) (lf 8191237149027105013768) (lf 14295802005) (lf 14295802005)) (node (lf 17249067233) (lf 909815090625691680) (lf 17249067233) (lf 17249067233))) (node (node (lf 10671579287) (lf 136347495612427) (lf 10671579287) (lf 10671579287)) (node (lf 140200686117023) (lf 8412634137495366893632) (lf 140200686117023) (lf 140200686117023)) (node (lf 1144036915530023070) (lf 7453250294686092181516) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3309863) (lf 882809992917844030) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3277151) (lf 1409359877) (lf 1409359877)) (node (lf 1044936280432230536) (lf 139650862661696) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 98530627489893313900199942) (lf 1144037459111051360) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040878251) (lf 8560145015501272629268) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695889) (lf 14227767307) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 1026937269984591900) (lf 11879686289) (lf 11879686289)) (node (lf 14966989007) (lf 6124994647185017716744) (lf 14966989007) (lf 14966989007)) (node (lf 8523817079) (lf 7231844337501482516506) (lf 8523817079) (lf 8523817079))) (node (node (lf 47832446984211) (lf 1026920777309929483) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638576050203) (lf 8412724202890844700724) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 5682263784414951669772) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 936849888703545382) (lf 3211529) (lf 3211529))) (node (node (lf 123708011454623) (lf 1117018059967332363) (lf 123708011454623) (lf 123708011454623)) (node (lf 175926223028256) (lf 981896874993221704) (lf 175926223028256) (lf 175926223028256)) (node (lf 17248821457) (lf 936825693676290060) (lf 17248821457) (lf 17248821457)) (node (lf 3506485) (lf 130854232637510) (lf 3506485) (lf 3506485)))) (node (node (node (lf 73735) (lf 3309935) (lf 73735) (lf 73735)) (node (lf 3020251149) (lf 139651667968076) (lf 3020251149) (lf 3020251149)) (node (lf 12101532530700077006856) (lf 1103503963624030216) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 62129856897103) (lf 828747003898052630) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3288473609) (lf 16644104312) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 6863008545114027376684) (lf 12550824099) (lf 12550824099)) (node (lf 101553310987325458780586000) (lf 7231844327605877866504) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2039929) (lf 7453340374375221149722) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 981890277923356683) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855787295844221082) (lf 8412634131997808754742) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101305051) (lf 6493929530858903093260) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 792726997603581994) (lf 3326223) (lf 3326223))) (node (node (lf 11476983971) (lf 15033171996) (lf 11476983971) (lf 11476983971)) (node (lf 141300197630113) (lf 125351842578504) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859747) (lf 6125012668180596998164) (lf 1859747) (lf 1859747)) (node (lf 3350935) (lf 7674755366246876266558) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106507) (lf 3539321) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 125358956118106) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921869) (lf 134703731900490) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144045712428351662) (lf 7453232285785140805654) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1204243) (lf 125353654517788) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 1035922479140896812) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151123) (lf 7453277314084833198088) (lf 5839151123) (lf 5839151123)) (node (lf 69826438225983) (lf 7231916398394055458848) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1279038238836817932) (lf 1117004865827602443) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823350956079) (lf 8265006138411358617658) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451359) (lf 8781343810401557757964) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326235) (lf 909828291610361904) (lf 3326235) (lf 3326235))) (node (node (lf 1026919682631024772) (lf 11543642156) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 15235326147) (lf 1035940071998275660) (lf 15235326147) (lf 15235326147)) (node (lf 65427854647335) (lf 7674566191972782178324) (lf 65427854647335) (lf 65427854647335)) (node (lf 3293511) (lf 999913472794427462) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 8560289163674697580624) (lf 155653)) (node (lf 10847144912193109417990) (lf 12080300084) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 46734412161093) (lf 1008922872280514644) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726957799) (lf 7010510426915794632724) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 125359358771296) (lf 4228243495) (lf 4228243495)) (node (lf 5436448781) (lf 134705744511046) (lf 5436448781) (lf 5436448781)) (node (lf 62129856716849) (lf 7453277321781414592534) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812127763) (lf 819749693805658123) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 8265096202707324796972) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569923) (lf 936849886690279432) (lf 14698569923) (lf 14698569923)) (node (lf 141304358887615) (lf 909828290536620064) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6375612447) (lf 1026937269984591883) (lf 6375612447) (lf 6375612447)) (node (lf 96114251527134608856825886) (lf 102262098165818) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105785658223678075989245982) (lf 7453205258689818394636) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522845) (lf 882802288686039088) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 15637733513) (lf 123157785346106) (lf 15637733513) (lf 15637733513)) (node (lf 1026937276495052932) (lf 1144040757645852758) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500755017) (lf 882806691967041556) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385041) (lf 12080701492) (lf 385041) (lf 385041)) (node (lf 62126769446959) (lf 1144014369366392860) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465227) (lf 828743704423596040) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 936831191234428950) (lf 2023635) (lf 2023635))) (node (node (lf 10182981046450943836164) (lf 981883680853491723) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 1116991671688036404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65427317907527) (lf 1044909887320539144) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162371) (lf 8191264183819008819232) (lf 3162371) (lf 3162371))) (node (node (lf 14966841503) (lf 119854284357643) (lf 14966841503) (lf 14966841503)) (node (lf 140200551833775) (lf 105560633163840) (lf 140200551833775) (lf 140200551833775)) (node (lf 193520556703776) (lf 7453277316283856453644) (lf 193520556703776) (lf 193520556703776)) (node (lf 3260715) (lf 1044939579503476798) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 10994520702001000833034) (lf 15435874376) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 40136939708425) (lf 1117019159479058534) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973564586) (lf 936830091722801172) (lf 15973564586) (lf 15973564586))) (node (node (lf 1695879) (lf 15033491552) (lf 1695879) (lf 1695879)) (node (lf 3691421747) (lf 123152819290140) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 675614715594063880) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 828753601236353050) (lf 8523800663) (lf 8523800663))) (node (node (lf 100615985488019) (lf 954865381221548043) (lf 100615985488019) (lf 100615985488019)) (node (lf 1414162721943142426) (lf 1035926877858742324) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12765570287405265141786) (lf 828743704692031500) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178765) (lf 7453367402570055188518) (lf 3178765) (lf 3178765))) (node (node (lf 1008911880453079184) (lf 139646433361931) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691389105) (lf 119852807929928) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 8781695091172493295628) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 1071971072872398928) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1237127) (lf 3424627) (lf 1237127) (lf 1237127)) (node (lf 12684992683) (lf 14227996756) (lf 12684992683) (lf 12684992683)) (node (lf 12175256455500754599946) (lf 134700107087892) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 69826438291503) (lf 6493974572352735019030) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9731940489) (lf 98959536390155) (lf 9731940489) (lf 9731940489)) (node (lf 169328347856916) (lf 9371765739143089799212) (lf 169328347856916) (lf 169328347856916)) (node (lf 123709085556881) (lf 8560009900915381501960) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130793) (lf 1044919782925189146) (lf 16712130793) (lf 16712130793))) (node (node (lf 120409073868947) (lf 125353654517832) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107381) (lf 100063075024950) (lf 12685107381) (lf 12685107381)) (node (lf 14832804045) (lf 8191029985643268849676) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 1044936280029069354) (lf 3162391) (lf 3162391))) (node (node (lf 1417379) (lf 17046683676) (lf 1417379) (lf 1417379)) (node (lf 9445602264933327044768) (lf 139646433361992) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15369789637) (lf 7231817312605183361044) (lf 15369789637) (lf 15369789637)) (node (lf 3522881) (lf 8560289153779092930622) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286731) (lf 3178833) (lf 286731) (lf 286731)) (node (lf 15503581351) (lf 136351522422836) (lf 15503581351) (lf 15503581351)) (node (lf 97926090784102505085681668) (lf 1035944470044786772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365787996386) (lf 8191102047635353419796) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 126459138850916) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849541) (lf 5682227753418909384712) (lf 121509793849541) (lf 121509793849541)) (node (lf 974947) (lf 936849887629803542) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 954857684640038923) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 9150611975841031946284) (lf 101717107859607) (lf 101717107859607)) (node (lf 186922681647172) (lf 855758700689211400) (lf 186922681647172) (lf 186922681647172)) (node (lf 140203773386943) (lf 855771894828744736) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228112407) (lf 1144030862041055243) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405487) (lf 102262098280506) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202699612367) (lf 828753600296828940) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277089) (lf 909823886718713904) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 1515657) (lf 12885491776) (lf 1515657) (lf 1515657)) (node (lf 47833655337027) (lf 1008926170815397978) (lf 47833655337027) (lf 47833655337027)) (node (lf 66528037642313) (lf 999900282278887444) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 647199) (lf 12886007872) (lf 647199) (lf 647199)) (node (lf 11216124826914795126800) (lf 119852807815196) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5302214727) (lf 7453151213295266594824) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 8191264178321450680342) (lf 1728691) (lf 1728691))) (node (node (lf 98966046916740) (lf 1144013269854748683) (lf 98966046916740) (lf 98966046916740)) (node (lf 16711622839) (lf 9150503893848021368884) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856248672278) (lf 8560199052099731406856) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3252619) (lf 7453250308979743342630) (lf 3252619) (lf 3252619))) (node (node (lf 53328528777233) (lf 123154362925152) (lf 53328528777233) (lf 53328528777233)) (node (lf 9371810785588751548574) (lf 1026926275673751616) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 17248821471) (lf 936849886958714892) (lf 17248821471) (lf 17248821471)) (node (lf 3244337) (lf 999906881764573252) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 3375461) (lf 10000375941) (lf 10000375941)) (node (lf 11611234467) (lf 116561923440716) (lf 11611234467) (lf 11611234467)) (node (lf 57729796874309) (lf 1103463281693196296) (lf 57729796874309) (lf 57729796874309)) (node (lf 925773) (lf 8560199058696801173524) (lf 925773) (lf 925773))) (node (node (lf 7600842271574581133446) (lf 15301959780) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282405043) (lf 126451354222620) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 8559964864919107715080) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114800375) (lf 792718201510559770) (lf 17114800375) (lf 17114800375))) (node (node (lf 100066162565254) (lf 102263910432826) (lf 100066162565254) (lf 100066162565254)) (node (lf 103916399648923) (lf 8264979114614571089974) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245001371) (lf 7453151215494289850380) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 936839987327451174) (lf 3293453) (lf 3293453))) (node (node (lf 2886000675) (lf 12482723868) (lf 2886000675) (lf 2886000675)) (node (lf 141300197744817) (lf 139646433149000) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504023779) (lf 7010438369321756573716) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 882809985267433534) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205138888510980100) (lf 3252619) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879686285) (lf 15033172054) (lf 11879686285) (lf 11879686285)) (node (lf 13758980291) (lf 134700509741082) (lf 13758980291) (lf 13758980291)) (node (lf 17114718439) (lf 720658408449245206) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715081) (lf 9328721948) (lf 10805715081) (lf 10805715081)) (node (lf 103916265447573) (lf 837764096207568940) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008921229322190992) (lf 7453232278088559411208) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9445854497302812360888) (lf 828753601639006240) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 981886983751221386) (lf 112159246434380) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685058221) (lf 9371927874227233570870) (lf 12685058221) (lf 12685058221)) (node (lf 53332690034767) (lf 828747003226963980) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293463) (lf 936842186350706730) (lf 3293463) (lf 3293463))) (node (node (lf 1482925) (lf 105564659515436) (lf 1482925) (lf 1482925)) (node (lf 5033730115) (lf 8486484170782192386124) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 8191048004439824875540) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195205) (lf 1044942872669372484) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548899) (lf 3293521) (lf 548899) (lf 548899)) (node (lf 1515687) (lf 116560447045686) (lf 1515687) (lf 1515687)) (node (lf 125908377182403) (lf 119854284357718) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365787996326) (lf 7453250299084138692628) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 81000834017453136398098442) (lf 9060401163) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226795) (lf 15435956326) (lf 12819226795) (lf 12819226795)) (node (lf 121510062301325) (lf 630578719320277000) (lf 121510062301325) (lf 121510062301325)) (node (lf 811059) (lf 855766397270605846) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 1116987273641295883) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 1116987273641852972) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916693) (lf 8560145008904202862600) (lf 14295916693) (lf 14295916693)) (node (lf 1153061708313116862) (lf 7674728328156437577760) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10805829783) (lf 9060614230) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372703) (lf 1116994970223247418) (lf 106115691372703) (lf 106115691372703)) (node (lf 1144037465621479582) (lf 8781397853597086302220) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211559) (lf 8191264192615101841456) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3162463) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881009) (lf 125357211287616) (lf 15637881009) (lf 15637881009)) (node (lf 56630687899719) (lf 9371972933313251541088) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712016101) (lf 7453340371076686266388) (lf 16712016101) (lf 16712016101))) (node (node (lf 1187975) (lf 13691314252) (lf 1187975) (lf 1187975)) (node (lf 106114751783085) (lf 1026932871938015260) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731143) (lf 8781316786604770230280) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 8560289131788860375062) (lf 2007253) (lf 2007253))) (node (node (lf 954862087049461892) (lf 954863182198259723) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711688377) (lf 8412697181293080428596) (lf 16711688377) (lf 16711688377)) (node (lf 2031840) (lf 8560289124092278980616) (lf 2031840) (lf 2031840)) (node (lf 3547567) (lf 882806693175001126) (lf 3547567) (lf 3547567))) (node (node (lf 87046201075363972919820304) (lf 125351842578443) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1581121) (lf 1144019866925006912) (lf 1581121) (lf 1581121)) (node (lf 15101305041) (lf 7453340366678639755276) (lf 15101305041) (lf 15101305041)) (node (lf 3391797) (lf 114361557975110) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221666949) (lf 3539303) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 126457528238156) (lf 1417261) (lf 1417261)) (node (lf 12101532530700077023300) (lf 134699301781512) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 630829) (lf 8781587009179482718228) (lf 630829) (lf 630829))) (node (node (lf 3288473613) (lf 1106032) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 8264952087519248678956) (lf 12550856883) (lf 12550856883)) (node (lf 62127843418185) (lf 7453178234893030866952) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114783927) (lf 909828290133966874) (lf 17114783927) (lf 17114783927))) (node (node (lf 50031738724379) (lf 918839882200645643) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 8265006136212335362102) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253801626) (lf 8781316788803793485836) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244303) (lf 8560199068592405823526) (lf 3244303) (lf 3244303))) (node (node (lf 1400995) (lf 14227767324) (lf 1400995) (lf 1400995)) (node (lf 106115557105825) (lf 1117015860944044104) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007363) (lf 7674521155976508391444) (lf 15504007363) (lf 15504007363)) (node (lf 3244351) (lf 936853181466984510) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9731907717) (lf 3449251) (lf 9731907717) (lf 9731907717)) (node (lf 1433647) (lf 16643981398) (lf 1433647) (lf 1433647)) (node (lf 8043708269824413548682) (lf 134702523793446) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718383) (lf 828753600967917590) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027071633) (lf 119852807454731) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 9371810775139363586092) (lf 1499191) (lf 1499191)) (node (lf 6107603027) (lf 7453250292487068925960) (lf 6107603027) (lf 6107603027)) (node (lf 1810621) (lf 7674593220167616217120) (lf 1810621) (lf 1810621))) (node (node (lf 15944730714125) (lf 1026932874555457612) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956091) (lf 9371972910223507357750) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909938767) (lf 7453178237092054122508) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244315) (lf 8781559999676346351658) (lf 3244315) (lf 3244315))) (node (node (lf 1876149) (lf 119858310889516) (lf 1876149) (lf 1876149)) (node (lf 97322144410151951708749891) (lf 1026932872743518284) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 61029808365607) (lf 7231844334202947633172) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211591) (lf 936859778536783942) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 11879637129) (lf 126456051843126) (lf 11879637129) (lf 11879637129)) (node (lf 125908377182341) (lf 1035953265466703958) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 7453277320681902964756) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046280383705464964) (lf 229387) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 17046683760) (lf 16040583343) (lf 16040583343)) (node (lf 990906280989769868) (lf 5903624711100845686792) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007267) (lf 7674728322658879438870) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 864790088797028363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 918833285130944564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 8560172030501967134728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249067201) (lf 936836688792567840) (lf 17249067201) (lf 17249067201))) (node (node (lf 12819095707) (lf 139647037456470) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309487) (lf 8486421113790339317824) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 8560054939110678544396) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 104465953243198) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 13690830920) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 1035953266137808996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040681643) (lf 882786895523250196) (lf 16040681643) (lf 16040681643))) (node (node (lf 1302667) (lf 1106006) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 116555749425180) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040730831) (lf 6493929528659879837704) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 720660607472500762) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632915856606773254) (lf 100063074762763) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 32439015923739) (lf 1008905280094470196) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224275530) (lf 5903624713299868942348) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227913) (lf 999900283486847014) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454609) (lf 1144039658134208519) (lf 123708011454609) (lf 123708011454609)) (node (lf 175926222913568) (lf 1035940071326974024) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101206689) (lf 1044912086343794700) (lf 15101206689) (lf 15101206689)) (node (lf 3522869) (lf 936859785516154954) (lf 3522869) (lf 3522869)))) (node (node (node (lf 188423) (lf 3342703) (lf 188423) (lf 188423)) (node (lf 3288702989) (lf 14227783764) (lf 3288702989) (lf 3288702989)) (node (lf 1663051) (lf 1103463281961631756) (lf 1663051) (lf 1663051)) (node (lf 62129856897071) (lf 7231817313704694988822) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5435957257) (lf 16643981323) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 7084369473998944649260) (lf 12550824083) (lf 12550824083)) (node (lf 101553901283135817486237712) (lf 720650711867850760) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 206716307161192) (lf 882790194058133530) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85232590957989897410068490) (lf 1008911876090232843) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844155546) (lf 8486421108292781178934) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853205) (lf 828744804203675660) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 7453277332776530870314) (lf 3178773) (lf 3178773))) (node (node (lf 12013854883) (lf 15301640220) (lf 12013854883) (lf 12013854883)) (node (lf 7121298999747529801888) (lf 1117018059967332424) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1876069) (lf 6272586620770541846548) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 8191264200311683235902) (lf 3375425) (lf 3375425)))) (node (node (node (lf 221195) (lf 3187075) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 126458467762266) (lf 7449485359) (lf 7449485359)) (node (lf 42336231399437) (lf 134704134553680) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211049) (lf 7453250300183650320406) (lf 7584211049) (lf 7584211049))) (node (node (lf 1543675923) (lf 7516422155) (lf 1543675923) (lf 1543675923)) (node (lf 11437260579116744491030) (lf 94565516771372) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6107586627) (lf 855785093397463048) (lf 6107586627) (lf 6107586627)) (node (lf 1720444884563640414) (lf 792721500045443104) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302559) (lf 1117004867103031372) (lf 1302559) (lf 1302559)) (node (lf 34638576148527) (lf 8412580091001303466042) (lf 34638576148527) (lf 34638576148527)) (node (lf 105784551419033653416149022) (lf 828750301761896460) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375389) (lf 936849889374634032) (lf 3375389) (lf 3375389))) (node (node (lf 30239724199971) (lf 136350985551916) (lf 30239724199971) (lf 30239724199971)) (node (lf 14161633475) (lf 1117004865827897420) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 8191075026037589147668) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342663) (lf 1044949469739221062) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 8781695128555888640080) (lf 286725)) (node (lf 88859811120685952352403462) (lf 125356405981236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55530505183301) (lf 9150593983432754987092) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777063) (lf 747678906701889556) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1400971) (lf 3408255) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 126458870415456) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082885) (lf 1103509465611436106) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584161873) (lf 882806692101259286) (lf 7584161873) (lf 7584161873))) (node (node (lf 3422740499) (lf 837764092583575563) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957911) (lf 1035922479141011500) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569875) (lf 999900281473581064) (lf 14698569875) (lf 14698569875)) (node (lf 140204310388959) (lf 936849888300892192) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2080595991) (lf 116555749425159) (lf 2080595991) (lf 2080595991)) (node (lf 96114251527134608588390430) (lf 8412634134196832010298) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862875) (lf 7674566187574735667212) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178785) (lf 7453367408067613327408) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 1515697) (lf 125356808634426) (lf 1515697) (lf 1515697)) (node (lf 8412670172895966150788) (lf 139646433362006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642341) (lf 101165002440724) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 647185) (lf 12214919222) (lf 647185) (lf 647185)) (node (lf 35737416605713) (lf 1144019866924613660) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436465223) (lf 7010429355525432049672) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 999881586957139990) (lf 2023603) (lf 2023603))) (node (node (lf 10182981059645083369476) (lf 1026919677798285323) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115288719541) (lf 8412634130898297126964) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232641372183) (lf 1071931485487415304) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 8781559994178788212768) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627843104918) (lf 1117012562409111563) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551833759) (lf 8486484164185122619456) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321437) (lf 882806691430170636) (lf 15101321437) (lf 15101321437)) (node (lf 3309867) (lf 107764488126532) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 10994520702000933650442) (lf 917576) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57729796874311) (lf 1144040757645934694) (lf 57729796874311) (lf 57729796874311)) (node (lf 15168258218) (lf 999880487445512212) (lf 15168258218) (lf 15168258218))) (node (node (lf 1433759) (lf 15033171979) (lf 1433759) (lf 1433759)) (node (lf 3959857203) (lf 1035953265466703900) (lf 3959857203) (lf 3959857203)) (node (lf 44535523156041) (lf 7453160220494521352200) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523800631) (lf 747682205236772890) (lf 8523800631) (lf 8523800631))) (node (node (lf 819742003734659206) (lf 981886979388424203) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11584834533905444192282) (lf 1144013269855240244) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610379350171) (lf 7010429357724455305228) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 7674728331454972461094) (lf 3195149) (lf 3195149))) (node (node (lf 1008911880453079184) (lf 11543085084) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691389089) (lf 123151745466440) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913040483) (lf 5682272796012252938260) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 1044957171689521246) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1368199) (lf 3473779) (lf 1368199) (lf 1368199)) (node (lf 11611234445) (lf 136353669906516) (lf 11611234445) (lf 11611234445)) (node (lf 120410416455883) (lf 1103509461987557396) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503521126143398363182) (lf 828750302432985110) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10805715085) (lf 100059182235659) (lf 10805715085) (lf 10805715085)) (node (lf 20669964308) (lf 7084387488397454164012) (lf 20669964308) (lf 20669964308)) (node (lf 123159329751244) (lf 828753600028393480) (lf 123159329751244) (lf 123159329751244)) (node (lf 16712130745) (lf 7674755346455666966554) (lf 16712130745) (lf 16712130745))) (node (node (lf 837756402512576650) (lf 126453166161992) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12685107373) (lf 8486484158687564480566) (lf 12685107373) (lf 12685107373)) (node (lf 1008927827197329612) (lf 8559964867118130970636) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3211543) (lf 7453340383171314171946) (lf 3211543) (lf 3211543))) (node (node (lf 1482915) (lf 98967589650476) (lf 1482915) (lf 1482915)) (node (lf 9445602263833815416992) (lf 8486457149184428113996) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15638241477) (lf 693635711173345300) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 909834881834991684) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3211601) (lf 548875) (lf 548875)) (node (lf 15503646887) (lf 139650057355316) (lf 15503646887) (lf 15503646887)) (node (lf 97926681079912863791333380) (lf 1144030862041284692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 8560036929110215540756) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 15301738596) (lf 12819243183) (lf 12819243183)) (node (lf 112713566560397) (lf 5903588682303826657288) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 999900282413105174) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 981879282806915083) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 9371972904725949218860) (lf 135802102669479) (lf 135802102669479)) (node (lf 186922681647124) (lf 7453340364479616499720) (lf 186922681647124) (lf 186922681647124)) (node (lf 1153061708850118878) (lf 7453340377673756033056) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 6375596055) (lf 119855827861590) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405471) (lf 9371954898024021098554) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202699612319) (lf 747674508655378444) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293473) (lf 936845484885590064) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (node (lf 1908921) (lf 116561118134336) (lf 1908921) (lf 1908921)) (node (lf 56629748359235) (lf 9371972930014716657754) (lf 56629748359235) (lf 56629748359235)) (node (lf 136904835916005) (lf 1044936278552674324) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647215) (lf 12885426187) (lf 647215) (lf 647215)) (node (lf 91882494649641645491191824) (lf 123151745351708) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6375989323) (lf 7674512142180183867400) (lf 6375989323) (lf 6375989323)) (node (lf 1108019663920054450) (lf 8560199059796312801302) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 116558232961156) (lf 837769590141796363) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953526453) (lf 8412670159695316156468) (lf 12953526453) (lf 12953526453)) (node (lf 16711950549) (lf 8781559980984648679432) (lf 16711950549) (lf 16711950549)) (node (lf 3318163) (lf 828759099599880230) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293661) (lf 123152819290123) (lf 53330676293661) (lf 53330676293661)) (node (lf 9371810785588751483038) (lf 9371972915721065496640) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101321377) (lf 999900281742016524) (lf 15101321377) (lf 15101321377)) (node (lf 3260721) (lf 1044942878038360132) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1155205) (lf 3391845) (lf 1155205) (lf 1155205)) (node (lf 12550774955) (lf 13690912844) (lf 12550774955) (lf 12550774955)) (node (lf 44535120437257) (lf 1103464381204840456) (lf 44535120437257) (lf 44535120437257)) (node (lf 925741) (lf 8781559987581718446100) (lf 925741) (lf 925741))) (node (node (lf 1187857) (lf 15436144742) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 139646433361948) (lf 12550840499) (lf 12550840499)) (node (lf 62127843434569) (lf 5903651732698609958920) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130791) (lf 7453277323980437848090) (lf 16712130791) (lf 16712130791))) (node (node (lf 819742003734659206) (lf 1116994970222805003) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103916399583387) (lf 8412553067204515938358) (lf 103916399583387) (lf 103916399583387)) (node (lf 120410684874907) (lf 7674512144379207122956) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 1044926379994955814) (lf 3326221) (lf 3326221))) (node (node (lf 3422871587) (lf 12885426204) (lf 3422871587) (lf 3422871587)) (node (lf 141300197744801) (lf 1008926169741606984) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876195) (lf 7231799298206673846292) (lf 1876195) (lf 1876195)) (node (lf 3522875) (lf 7453367415764194721854) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205138888510980100) (lf 3375481) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511117) (lf 15301640278) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698520779) (lf 1103492969715548186) (lf 14698520779) (lf 14698520779)) (node (lf 16040911055) (lf 7453205264187376533526) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456905) (lf 112155286536203) (lf 11879456905) (lf 11879456905)) (node (lf 12416622741) (lf 9371783753541599313964) (lf 12416622741) (lf 12416622741)) (node (lf 123159329751184) (lf 7674593206973476683784) (lf 123159329751184) (lf 123159329751184)) (node (lf 2105565) (lf 7231871362397781671968) (lf 2105565) (lf 2105565))) (node (node (lf 8043618172539877081226) (lf 981896874993221643) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864795044787683500) (lf 9371954895824997842998) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 69825498701915) (lf 7010456379322219577356) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 7674755355251759988778) (lf 3326231) (lf 3326231))) (node (node (lf 1417349) (lf 11543314476) (lf 1417349) (lf 1417349)) (node (lf 5033746499) (lf 9150566957436944203852) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 8559982885914686996500) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227973) (lf 8191291225207982391364) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368201) (lf 12214517814) (lf 1368201) (lf 1368201)) (node (lf 125908377247941) (lf 1026943867054456918) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846502) (lf 828759098391920660) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112711552868493) (lf 123154362793995) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 136354877866086) (lf 16040452267) (lf 16040452267)) (node (lf 121509793800333) (lf 7453115184498247565320) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 7453340372176197894166) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 1144008871808172043) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322663) (lf 8412535051706494795828) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804037) (lf 882780298453483528) (lf 14832804037) (lf 14832804037)) (node (lf 1148553160883421374) (lf 8191237162221244547104) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12819112095) (lf 7516897291) (lf 12819112095) (lf 12819112095)) (node (lf 140200686117047) (lf 9372062984415078187066) (lf 140200686117047) (lf 140200686117047)) (node (lf 9371954918371161129118) (lf 828755799320117260) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227943) (lf 8560199074089963962416) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3211615) (lf 1089541) (lf 1089541)) (node (lf 15637815433) (lf 126456722931776) (lf 15637815433) (lf 15637815433)) (node (lf 56630151012419) (lf 9371981940512506298464) (lf 56630151012419) (lf 56630151012419)) (node (lf 136355080093924) (lf 7674701299961603538964) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1302673) (lf 13690830859) (lf 1302673) (lf 1302673)) (node (lf 12953460911) (lf 1035940071326973980) (lf 12953460911) (lf 12953460911)) (node (lf 7449862223) (lf 5682272789415183171592) (lf 7449862223) (lf 7449862223)) (node (lf 2007221) (lf 828750302701420570) (lf 2007221) (lf 2007221))) (node (node (lf 116560313360516) (lf 100061329932299) (lf 116560313360516) (lf 116560313360516)) (node (lf 1116998273120780468) (lf 8486484157588052852788) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16644833492) (lf 8781695088973470040072) (lf 16644833492) (lf 16644833492)) (node (lf 3383707) (lf 101166210400294) (lf 3383707) (lf 3383707))) (node (node (lf 10625756967207516225552) (lf 125353654616164) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356162593) (lf 9372062987713613070400) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101304993) (lf 8560172032700990390284) (lf 15101304993) (lf 15101304993)) (node (lf 3424565) (lf 122058139484230) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1613957) (lf 3260783) (lf 1613957) (lf 1613957)) (node (lf 26941055131661) (lf 13691125836) (lf 26941055131661) (lf 26941055131661)) (node (lf 12101532526851584983048) (lf 1103492968507588616) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1957999) (lf 8560289130689348747284) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 917515) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 8412526040109193527340) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192781) (lf 828750301493461000) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781943) (lf 936849887898239002) (lf 16577781943) (lf 16577781943))) (node (node (lf 32437673615379) (lf 954868679756480523) (lf 32437673615379) (lf 32437673615379)) (node (lf 102816351084699) (lf 8412580088802280210486) (lf 102816351084699) (lf 102816351084699)) (node (lf 990912328639266970) (lf 5903633720499123699724) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260687) (lf 8781559997477323096102) (lf 3260687) (lf 3260687))) (node (node (lf 1466531) (lf 704540) (lf 1466531) (lf 1466531)) (node (lf 106115288670369) (lf 1144037459110920264) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 8191029990041315360788) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 999903577189695550) (lf 3277119) (lf 3277119)))) (node (node (node (lf 79174032212100) (lf 3473785) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719403) (lf 17046683734) (lf 3288719403) (lf 3288719403)) (node (lf 1679437) (lf 1103492970789290026) (lf 1679437) (lf 1679437)) (node (lf 140203773452495) (lf 7231871356900223533078) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14027202705) (lf 123151744991243) (lf 14027202705) (lf 14027202705)) (node (lf 30239992635415) (lf 94563771940908) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933443) (lf 828759097586614280) (lf 5704933443) (lf 5704933443)) (node (lf 140753864720572) (lf 765699902281170976) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 18143888187405) (lf 1035940073810214988) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211759) (lf 1035927977370370102) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825364451415) (lf 7674539165976971395084) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 882806693846089776) (lf 3277083) (lf 3277083))) (node (node (lf 1876101) (lf 123156845821996) (lf 1876101) (lf 1876101)) (node (lf 13624713411) (lf 9150611993433217990732) (lf 13624713411) (lf 13624713411)) (node (lf 56631493189671) (lf 720657308937617428) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227975) (lf 999910174259494982) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (node (lf 15637815463) (lf 12214730806) (lf 15637815463) (lf 15637815463)) (node (lf 1026937276964839618) (lf 125351842578518) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 57731273498697) (lf 8191147083631627206676) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 918828891648401546) (lf 11543830572) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (node (lf 990904631520952460) (lf 6124985639985762959368) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007251) (lf 8191237156723686408214) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 918833285130780683) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 981883680853655604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641470535) (lf 909801896486158344) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249018081) (lf 999887084515278880) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966579355) (lf 139646433148939) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309471) (lf 9150503900445091135552) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332689952801) (lf 828759097855049740) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162411) (lf 909831590682116158) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3342687) (lf 1409392645) (lf 1409392645)) (node (lf 32438747504683) (lf 14227767368) (lf 32438747504683) (lf 32438747504683)) (node (lf 98531217821735768159698950) (lf 9150621013826612281444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15235375275) (lf 8191237155624174780436) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695883) (lf 704523) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 125351037157404) (lf 12953460881) (lf 12953460881)) (node (lf 14966972619) (lf 828744803935240200) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 7453205266386399789082) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777031044682629126) (lf 1116992771199516683) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414164371814629418) (lf 8486529193584326639668) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275482) (lf 6124985642184786214924) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260681) (lf 1044936279760633894) (lf 3260681) (lf 3260681))) (node (node (lf 105563922088080) (lf 1144039658134208523) (lf 105563922088080) (lf 105563922088080)) (node (lf 106115691421881) (lf 112157702848584) (lf 106115691421881) (lf 106115691421881)) (node (lf 17248821409) (lf 1071933684510670860) (lf 17248821409) (lf 17248821409)) (node (lf 3359031) (lf 1044946176573243466) (lf 3359031) (lf 3359031)))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 11879686315) (lf 123159530176596) (lf 11879686315) (lf 11879686315)) (node (lf 99739700883462732043010058) (lf 1103475376589717516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574799) (lf 693636810684973078) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288604689) (lf 17046757502) (lf 3288604689) (lf 3288604689)) (node (lf 6863008549520194945170) (lf 7527091331768779194412) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901350691461298487312) (lf 7453205256490795139080) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 206716307161192) (lf 7453367395972985421850) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 102815008776339) (lf 1026926274868150283) (lf 102815008776339) (lf 102815008776339)) (node (lf 846779546229620890) (lf 918834387058524214) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832853197) (lf 7231799293808627335180) (lf 14832853197) (lf 14832853197)) (node (lf 3195157) (lf 101166478835754) (lf 3195157) (lf 3195157))) (node (node (lf 15235080355) (lf 15435874332) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933595545776) (lf 126451354222664) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1603338648727339076) (lf 6493947549655459119124) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3408193) (lf 8560199081786545356862) (lf 3408193) (lf 3408193)))) (node (node (node (lf 352267) (lf 3219847) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 14630649946) (lf 3154468903) (lf 3154468903)) (node (lf 5167996941) (lf 134705745166440) (lf 5167996941) (lf 5167996941)) (node (lf 7584211025) (lf 828759098526138390) (lf 7584211025) (lf 7584211025))) (node (node (lf 1812111379) (lf 9329049628) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 1116987273641525292) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698586323) (lf 882806691161735176) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640382) (lf 7453277327278972731424) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214846491) (lf 1144026463994478603) (lf 2214846491) (lf 2214846491)) (node (lf 69823216705591) (lf 864793390553235514) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664186910) (lf 7010483400919983849484) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3391773) (lf 1044936280431722544) (lf 3391773) (lf 3391773))) (node (node (lf 56628540203047) (lf 139649520484396) (lf 56628540203047) (lf 56628540203047)) (node (lf 15235375299) (lf 1117009263874195540) (lf 15235375299) (lf 15235375299)) (node (lf 108203214755541699262988326) (lf 8560009907512451268628) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457353) (lf 1071971067906097222) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p33000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe404951afa23a1e8a396c0db095a1cb28d5c4a500b60fbc8d551ad80b646ae224843ca353036c25985f10e59469e40684dca34b032405b91948eb71d6c05851a38df60e228d0c0b10ea221f439c806ea33f016c09f519d86e606c22e0c59f0b81466e88e88108e5b112c02d872ca333096412251978ea202c2859d0b30405218e44088630d31455604791550f3546562de84eea327014c824519186760e0a8c7d11d0f59463606c918b80b601ca8c4c0d9230f09e485f518580b6434a8c1c05b007a11440365181876e0ac28bfc59f09c142fe02d90ed107a1e6c1008011000e42fa876c05b0e821db487650dda1ba08123ebc8590fad430e05890c3036d45f641e87a6a2f7032c277517980ca068c0a447ef90da1fba896c10b22591ff63ed87fca2ef1f648bac83d0ef11e4e3c980b0a2e71d4c05845c1816213842e08750a2e300ec02d80d902e201b43af8122a2df447c0d8516d80b60344047806d22d744743a45169820a04f2120c33b0481459e27c856b0a7d459603f8240a2c70dd41dc5161910e1f2644087c8a2bf43843c5515d90b21e928adc8170fb61d3a8acc08f22af1e9c8aac83d0e99454e35d856f0f89454604180e904da44228a7c8730fc1453642c87568e671ccc41044f189e2168a8a5c6bb0dbd4526443882d910220b28a3d0e10f4521ce43a88728eb31d64058481b9102206a8a2c2c705c9416e3cf905b0555450e0e69105a20a42c23eec3b90f8f1f743e3514184260c7289fd09b05c544f636285710e0144ee16382e2a2731ef43f3887b0dc144de164837f068144d607390d691072214441909c8ebf1d7c43f873aa2670d043e3888510de1b7a898c4bd019944be26185968e5f03943975087816e02f4843512d80ca06841858146a2570f1c894c0ed037d445e1639116a19302c486487a0a24f21f43cf5125876a0ac2891c1cd0bf2081a890c86d0f2d447e3c5911d90da1cf288dc1710361443602f910ca233017405890df0285445e17181df0681445644287c6a22709641215111a1361b7a874c7a121d20ab2887c047206d443601d806a8e8f21fc3a350ada15a0ab2885c0eb2213013c04c510780fe017c0e690f9220b090c881c795220321fc3d050dda1ba1e5a87fc05f21f143660bf8173016202443c9c75110fa1d12397c083008a0262393c7930f361c9c39787390ff6436287ec75501611cb605887510eaa1c9c39687390fee436686c806ea1f721b43fb50f9839a080a87bc3ef0a4e10fa87ac0f521e716f40e350f18b5e165a877c10521b543b60358005027943ae04782ab0e8e43a643f87aaa1cf0224872c4b90199438e86f80b0a1b7436c05850e190da1da286fc76921bb21b43aa50db8eae413409e47b18e5e1ec286cc0090879435e0419086a1ab21f43b250d380d642ae05890ab0e71434642c8776a19f061c09e50cd90fa1e4a865c87f0ee51fce43e87f2a19321fc3a950c787960eba404c77710b22022862c7870365430e855878682d702140b550c18216051a3b5c76b10b21e6285fc13d00d642f63b2887d0e7142ee0d8812321731e2485bc87f0ebd42d6397879aa1671e6c058872f0eb105be042816ea1630734100416f822605ba857c2ab215b02c43d490ab90fa1d42843c04d013141b680f86dca04302140b743ad8d7640821d5c3ad018e0eaa3e2c4d90c5a41b239ac7350f89077e84387c683bb07740ef86aea15313642d050a790421b84399c73310f1429635d909d0e6f1cdc44150a386821a5c29f50a18d7a189436e509f90420b1c39987bb05c9427635d8700a13721c43dac8810f69425635b90948e6f1cdc43786e0a13313cc28750978d9210d42955095859a0bca849c1a5075e032c2cc50918d2e0b92847c6bb0dc142360ec8034a11706bc2d147dd8e6e1f723dfc6c70e011ede44287be8e631edc1dd87310fc142264419087910a1eca842c2c505c9420e32c84351ffd21964328698a1031e0440ec875103920ae41588850ef941fe3668710a0fb20c442487cc9033206483dc885105541e634c882f10ea219283bc52b103220964428824a0eb21d43db5073852a094a838c565082e1262837c55f08de1262836c6dd108b1684278c87310ea2112273c4e7017613c22f4c6b30bd141ae38c86eca0d31b1c1bc82fea0cf13cc2865065803a00c4210506383ae07541af506183aa0994129505f87220d6a174c2e9021e04b282ec10b0259416e43e87a8a0b30d9c1af47d190fa1f4282bc71d20ab0dac37b5053817603240e0505181da01da827c7f9209b21643b5504b817e031401a41d983ae0764357504985de04b2823c6eb0a6d41160769043832a06fa820c4c3019940fe2b1849ca07b12ec81dc1990b2540e625284dea06f03b481ac06300ed40ce1778136906b21f441a50318ac612820e4c0b5018207120e1c1c9016e070a817c5b3205b12ec277502789b61fcc2e0c87d101916e6148867a8b6317042dc86f68b5316c42d486f68b2b02241fb90268b2316540648590a05706642d984bb0b2d40a603180f100ed409e24384b908e940960ed8252909f220442750238ac61bda810c6df0dfe407e437901d910a220a80dc11b02d1406636086e0a02f14042818034a02b1b84809c69105c540461648373067d403e0ed8293042140362b5900b89f214f25f8c4d509b22fc2804c43508a9) (ReplayFast.packedGroup 6 0x734828807722d235d475f82572333090c3d0887f0f56444a8b4c1cd04f608b46d58f0501aa095c0b99168a2ef03ec085879b22ee05cc0b88d4ca2ef36140ba8df8a2d301fc19d82470f4e20f43a6879b000a023a889c27b2225456678281711c51444e06f83b7055501de02280e500ca01da824c2430f4221fc3d5904905551e6e03f818906761e6c0ac477380fe1e343c4885910fe1e943b991b2a0a301940ca8147003a4142858d15904894146032905080e701cc8589109845a3e7a882c045206d42c68588ecf1e623d74742910380fa0cec14281cd048e1e8c3b4c86d0ed240aa858c20321da42c4878c22d1ec142c6858822d1d1542c617c81cd00fe017c13d90b11aea095c88250b185f2073403f805f04f60cec85850ed84f63cb47648e7b1b2201fc0c4833b020a095c12287a7107a1de40ac817302ea3bcc8878e08a07b011481a502b8312017c17c91689d6316cc81e42af845a3ce2101c04500c6039403b4073855e080c7a18f831db63d9c68780731d2d1d562f384228aeb1ce443e879f222501ce0c380db039a01f413c805f0aea441c12187a30f4221b443f873d0ea601cc05884331fa515d606d827900be020c12a804f013203ac7ed857510da1d5405884a71fa51dde019803103f641c409a457580be1cf403984491fa510ae041877684070abc1018f311e5a33b47648e7b04f601fc19d805b01b60624082876523d210ac0ae85391d623bcc1db85751ea640ac3d0887f0f121f4c0db83850b3a1be42c8502b81b6016c03f827b048e3aac00380eb1ea208bc0358f550e7a1a2c43687ad230115d6082807f0aea4662758c07f04f6039c7558eb107ca3d4a758c7a110fe1f4c3a991ee9d5701fc04182450eef095488445758f461e84436887f0ed21d4c2ba813e8857036c02d833b00fe09ec3ba877710da216439e87a508552da602d806a8ecb062406d805b067609ec8b4876510fa1ce402d807f21da20f43d3842ba392091a101c2af0106017c142842b23d20be47308e85198e39f403e818901b60cec0e682470f461e843d3886d10fe20f43cb87530f561f4c3bc8203016217ac2518b690a723aac756902b1cde0edc8c083850556197c37c82551d6219ec02780b9013140ae0c480e7033240ac824c3b5037d40ae0cc8285070a1be48784eab81b602c425191df0af23aac1c280eb076e46547374b6980fa057407d80ff1ba62b86026904888570a142158cd51d9e398406d818d217d10ae142805f00fa45dc0c482851eba39f45b48cf487cb06642d781c0855f10ac1f2853915c2440c7988f2d19da3b246c8827b00fe0cec02d80db031200e412b82450f421e9c43f883d0ea61eac3e9874d016246c404781731de647bc7a982af076a2d2a157c27b070a0abc37c84cb20563d428f7c0db00b609ec05891df0af23d441c283b523db16f40e1510385f247b47304ae188562b84215807d0312440c7988f2d19da39ec6c8827b0676016c12b82450f4621b43b49168a207062403e805f050a440c67d8f5d1d0a369419d81cd020a034401c82470f461e84436887f0e561e5c3a98017040e02c48c8c4371f19440e142805f00fa440c8bbc33b039a42c612387a310da1e5c85851438332166a881ce7d19ea06241428b6981b642fa5a9c0f509dd1f5687087d48aeb15d4058442b9e863e0c76d8f671a1e3a5c6da805f04f201f40e680db030e041401c825704861e8c3d0886d10fe1cac39e8753002e01bc058842b1fa50f968f883e515c33b247678d751d96017c142807b04ae450a1f2d1f100fa06248f7818900fa0a141f28f5d1d0a0cec0e6810502ba1e6e8ae824687cb0a140c483e5076a1e6c06d90bf15c12d2637585348f37062403e8cf5198e0cec8c8810522ee05721f2c18907ca1e6c5a48b6d15c246245a94b4999ea325c19d825716922b741b3835c8f370edc57081050f362d4e77c8b4b8b5e070a3cdc28500be062403e833b0f352b86142805f00fa39f46b1833b2162095c881824487cb0f945a58b5316d20aa4570864704e61a8c3788712a3e347c476482f91cc147c603e818923da47be7988f2d1cf6364413d833b020a095c0ae824522bb45743bb51ed80fa017c14282f91d0a331c73e8d6301b60cec0e68039048e1e8c436873d00d545d607a84ea8fb320f43ec4b6d850a017c0c4919116da42c23cdd0b102ba45d43cd51eb8dde1bd41ef4b6d8f2e21b43ea4b4b8ab2155435286ef0e250f961f2855516a62db41ba8b4b06c21aac32343e58dea191c1ae86a90ab22d2c5a9837516d90f761f286f107b947a679c82f91d15202e3ed880a8ee321f43b8515584f20354858825722a9479e07e813ca3cb02140cf91dca3c7065406650c9a192091a814c04b2051478602f8202a29b02c48a6883aa3bf038c25480b08eaf1d5c05851dd81ee476e25d80cca3b30adc066476390b21d8a8ebc44923ab1a1426e51d380fe44628e8c7f30e71473e86587f4a39b0954155515fa2be06da8e5c3ef08c94726003806aa1bb437405851c784fe42c28e1c0f7238547163fa880590fe20128e1c087051603328e0c0f3038146ee1eb81bea1bf02c486f813e8fef02c43a8875510fa21b439c87f7237610ea8dfc067051a03328dec44f09b546de0c4807d236d46ee004806ea3730be485f51b7820a46d617c9118a367091c0088158a363)) (q (ReplayFast.packedGroup 6 0x91c121833b04ae36d2058c38900de0bd43b98203071201bc0588ecb1ece33d403e81890fa63be41db906b1c2a0bd44328e7d02163d848bc8f711ed6430432d47d384f2036c3e98c77009e06548e650878b5e16f47b884a91edd3f762198f6a9d5701348e647d39ece062417a90bf1cf902c61c482790406017c03782f500fe1f4c0588d0f1db63c3c06d886502fe052c8308e971c6a42d43ac810b22f23f742598fd28163073413c82f520c21e54880824704860cec12a8cd51d7e02c44328de91cc2042c84381488fa70bd407381cd04f241843ca9101085710ac121477781fe1e6a3b9cf831d9e3d74140833b039a1d9612383238f464484100431b86361a9c191438980de0bd47648f431e5a3cc419d828103121d946c8825701aa09143d187a5220245f488e90e121a21f5c3d5874d071241cc1da83b71de61dcc676803910ba070c3bb8e7b032a06fc07a8f51055a13540364777820a050c0ae85770b5e3d4a3b9d04521d91d967648f4303123cb4140833b1e6201bc17a8083040633b406d87651cf6019487c8ef3076e0e0c3b987d31c124404026810b048e09140e58255006a3aac05080eb0eee0bbc79c50f99d921d9473d819503120cec0738281037e3aac1da87a50fae0e0a3b9c17f0ee515d613b85748eef00843bb50eb80f643aa87bc07b22a942ce02f90b2a1bb017c86e50d981a64362867c0e323ad1cb6040872ca18309e48d4472780c21c9a3cdc2810f35090603f8240a16303748de5033895245fa442c27b2301220604091ca90ff0a148db487d80c2448a43ac4af21ed21b607f917090d701ec8b648698302479a433c181233d21960c0918890bf129c8d6485d80f646c242dc27f220d2166029903280e3016c038406d80b601b20acc07d02b1080602f8200812701ec049424380fe090a0adc07d02b5057603e815c887b018421e408f80f6023a230c08108c110ee030843a887f018421f420780be081a102c05f0409050e02e8142827f017409f414180ba050209ec05d0279117e040845e88c70204231409180f6024204ac07b0129091e03f824688cb0204232424580fe0912424c87510c9209e43a88268f8721d43e1477f91021dfa00bc86d002d1d864368760900721f48cb472590fa1c923f3c87d10051f963f387e48f9f1f9c3e747bd8fce1ef23c2c7e70f09211e4248846906321244184829909220a2410c8491041200642488008f0721243c143f590be0fd2429c85f10a51ffe42f87fe90a3217c428472b910a1caa3edc7db10b920fe3ed883e902f1f6c40b47f18fb61fc241ec83d10b520ee42c883a8f1b21643c6472990fe1ca23f6c87f0fd91a66435869890c321a434c47e990ce1a62395c8610d310fd63f483f4802f1cac00b47298e52005a392c725002d01ae06c805b00d541ce19d818905020e0a835c05b02fe036c01d817100d5418602f91c6a0b7041402e90ce828f05fc0a35051832e44aa817c08720e54096358906a85d3014c174501b810e4182807c0f5205d11d604484748143020c050409d81060272108c0670421094e04382528f4f021c812414f80ca053a04dc083013502660418098813f020c04f414980ca052228ec6b50a390bce35b82f28ddb1ac437647a1810a406a0b4c08502d1059e042816682db02140b6473d809640da03bc067201d01ce38d86f680df01cc0378f431f063b6c7b3827900fa07347b98f0f01be01dc6da825702e6090c3d3883d0e9a023c01c91091a1d01de7c18f731e1e3b6c7b380771a1e052c3cb8e348aeb416c121414b81be073403e82790aea4432037c07320a201bc0a58ecf1e623d746d2807d03120a1419d81cd048e1e9c41e877922d246cc3d0414b84f63dcc0a58ec91aea3b2c75f807b04ae07348cc414b831242c40a5873d19e901ae8b7806a829709ec03281cd22ee052a858c07d04f63cb46768ef31b220cec06d81730072095c8584f73832a0536032814c9c9f32b40ba8c9695c3065403290c080df01cc0378ecf1e623d7403e818906760a140e682470f4e20f43bc91df0f433bfc0a387971c39051e03e80ff02e20562037d05100e601bc7658f2d19ea06240a3873d9df20edc39e87971c291e7e2ec80348f2f042c3a9c06502951d4624984ea8e7b036c0b8916f2219051e0ca8c7700ca051c00e91cc8cb708bc7b943858e7a21b43d682ab0c9e0ac2037d05100e647c48fa806f19aa3afc0588de91daa042c57040b1876e060c06d81cd00be01fc13d8083221a1ce439e887d10da1d443cf878b0f5a02c412181b723020954268910b1dcd01be032806f23e60e12037c27b00fe073419d82470f4621b43cb873d0e56017c07f879b02e2337c06d803b21f2005c037842f1e350e1613d807f039a0cec12387a110fe1f4c3d587530f4621b43cb818900be01946568df901b60edc05890f923020e1425185eb0cb61be4727867b0172031c8e48146a3eb09ec0328ced1d923bcc06d818906760edc3b98e0923e7042c0a5477382e21dcc0d851f1a3be01ca8f7c0db2219477e0ca8065028e00740738083013602640e081bf0e46158c1b586f70d3a191a8e6c0e70106026c04c81c1037e09c43919022a393007419d807f04f6020c12387a110fe02643d591cca0a341441168f7aa36701940ca8146a2d301f407d810b02b205d470e505180e60abc878827b00fe) (ReplayFast.packedGroup 6 0x1bc8b7877318de33542158de9225a398443282f51fb93ba61178ee88857073413b91ef0e72449c2154773a2de4624037849b009e08bc3b94c8784ee01fc12190e90f46440488e9173099e462a3b9c2772352467c6438772a35b1ac437b51a9a33e469e0a58e4ca33f1eb46fc516f80de02c48b78ebea33343543ae5189855e3b228c3c5270285431640190c4a2d3200c8d34d2f853a19ea694c02f03f5315e2d584ee893702c4157806f0936315c05b80bb01ca03ac694804d01be05fc0e6805f04ee01fc697875922fa3d141214d2f895212ac6958d2f0e1a166c2cc855b0aae044428a82ef0269449616782dd0259315e03782af0162126c8788c5704ee1dce02681cd01323f7412a82f50ee543c60269034a07b05fc3d2910121a21e348b9815b0366128c29c856d0b3a34ac0d285928cd320f4334449b82fe073413b849b01ca03ac6568d2902e203fc8ae8339016e02e406f817f00be09dc03f90f107520ecc1da81b10f0e40f44018685095234bc3868d2aa1e30bd41858861198d40f605b80b904ee1e3c3c38f4b8f6244948cb4d2da2d20ea224dc1cd04ee126c12c824298f7191c2e785db03f5126e06f817f039a017c13b807f0f461e94880912121a21e348b9820121fe0bd481e8cad02e203fc0a381b302b606c419c856d076a0eac695870d1a5e17bc87840b1855e073413b8d2d01b6126c0588f4b1b0902c624d8d2d055e01bc63d80b901ea036c0e682770162461a6e0cb69007236aa058c19701b609dc1e391970e722da48c59189007244b46b18dc110c2114c17782f50162370a8cbc1cd219a449c100824705ea464e19c83a8a313036c8f78b69007235328c3cdab1e97095c01c8f4aa093114c2de8dc09bf3036c0e6827710b6090c87487a30c4641aa63dc2af039a34b4037819718e6126c8b78daa98e7036c13b807f04ae41223d6c25501310f261e486e9066d1eae0d0814c893731ec69682af00de37e4782912d1cde218417a82ef18e602e405b80db0f560ba412a827106be126c3d64c7398e63f728aec15922ba091a8c0c33902b13f76177804f0f56026c174813704e20d7c2b28fdd0ded37e663d8d2d009e036c15781cd00be09dc03f806f1bf203fc8f7803b0e721cec86691270e4a42dc10090ff0486091c2e482f50d96095419e90f30672054c04c8803017202dc07583b31e4612ac2548f270e1a3c9263dc06f0712065c63d804f239945fe0ec81faa2ef447403650f3824643cc09251718bce08ea8b7c19722db0f1c0df510d8b7e1bda879d13b09ee1cac3d94d2d855e01bc8798d2d221a337a696cd2d01aa325c1168daa9a5b065c0e6807f220e325c12b857521d20ed4681822f1a5a1a2c87a8d28a20f03b4882c049206943ce879820319bd43ce037910701c644146948d0301ce065c1e390f2a2d30a7438751559f7e17c47d9510781ce01bc1579105009e455412a809d1a0611dc8858c5701ce065c1e381c70b6234a48838859198d441e2ce805f04ee01fc0c385af1a5612a4401880d220e137a8aad10b18ae039c0cb81cd00fe15d487483b5038e340c88385b11a5144ae1f5843ca247032c1d449f98c9627e2874c27721d2090a886c22d1e09442e02780e7221309c404c51078d1643c61178d2ca1db1c3414e83b0a1d700bc08a82f303f52186830876b20b520a62f384248ea320a4430449b876a0ea2157c49b1de6037c03782af19da1d446c8825702e600e404790719eaa1d223a8c7511e7113460db84d1056141ae88e918a8f5b09dc03f82ab0aea1eb40038f55a23a2da273dc17f02e200ec03547519cf638243a88f4584aa0bbc3d5c04d026e04b404c80a1005e03ac83881fa8ea3016c06f817f04ee01fc7aa8007007a090c7a287a3220244743d5917323160ab425184cf1ea203ac3a84f5584ee037c5b487410f620ab411786891ea93f761e483370e320eaa7a5c243235e2da273dc05b01be05fc13b807f02e203fc01d8b6900d61ce439f8741076a43543b888030f1a1ec473d814702b606cc19c856d07563d4c3868f570d02096415644c7811e455c121449b80de131c24d4e7b85ea0c2c82d8e7a8937364406a8257093638240ba803f011e1d2488e82af16d233b242cc30b0299126e79c8197078e44b473d81bf01ea3d441168ced1b2221640e185610a3616bc7a2849b1ea6113c2418f4b0a4e2ee27c1d0bd16d10fee1fd83f90d5d3d9e0c588028fa72da485e905a898f131c79c4765853a1c141d844c780de0e261e380e70647065c0df43078f6e1eca058c6eb066d01be037838901623b3c7ae8f83039a0a0419d82f50ec909760ba8776816302c41c4806f04ba0c8c7b383071ec10c4642385a0860f366c77c83b71d9605cc06a8c7704f20bd41168cf50072219483590eb1cfa385412a8311060e042c02982ef026614540ec86af0b9e07ea12ec06f07120c8c76580b11b3643b47b390f119ea3d8401c80d5031201f413c805f04ba1e5485a87470e821d6403684a30fa6024423b84c722ea3dba12ec18904f20bd410287d30072035403e827900be3f7412e91729fbb00e406a8fdd21f31cec12ec74704ba023a7eecfdd00d91f4e0ba87d31c2943b67b3831b1cfa0bd40c4822d19ea03548c347d38216464a191c389039a09e4058806f05ea0c8c6ba82570ee7090c3d1912120c10c8e0e682790646))) (q (q (ReplayFast.packedGroup 6 0x51c0df8cde9e87089c6814f31878a0c8a796c24304aa0b0277fc5cf0bd13be60d0828f078a0c2c1d44ef384de0b02737c17f030e39ba430c19707960a3c13f81cd030e04148ae833907520bd44304ecb9d963352774c05f10d21db485a90609d9708cc76a47d7811609fc0e681751d9e343c727833b048e1e8c3d290e10fae40ac7659043198d3b3e767827f039a0cec12387a30f4a44843eb8ee9208a0f5c7658e289dd308cc8f490608f373e7c0e6879b01fe38a2767c2331f3d3b2615c872e9d5f01948f14e7d8312061c74b4ced831205fc78747d1818e06fa12cc06f1d923cb412c8ced1c2a36443e88e7d01a200e45b4873b0e8e096c047477381a21dca73ec1731de603cc6fc4e09850643f23e8c25919da38546c880d11e5a3b247a18e7d1d923cb412c8ced1c2a3644068803900de2da40b98ef301e605d47048f4303120cec14080d100b601f439c8771224e1f444018247048a004412a815d0a723abc1608ecb876a0f5c83982f515c247a2757c4a305223d5c25584b71ea23d4c2d9903a9d5706941d44e858aca1bda73ece7d0e722da400280070f3539f619d82810ee2449c70e8011048d392e1e5828f01d209b41604e1d867606240ac4e15a2a201ba6fcc3cb0645096612c8f38871f0e3c0664da5851e06948ee4d9b834a0f2267dc04519eb03bc81a4c878cf631de2e9864698e70fac21d4259846601be12c806f1ef51f4e0d980910e8e1e22037c25900de3d823a6c3fb08490bbe26182ee89970fd43f443c9853a41021c4c5cf0c8d0abe3b087488163174c309406f84b23b5415781cd04f201bc12b824322fa1d3406a807f00be0964058817f02e60e243ac87d3012a01046818fa920523ef426590e880df096476a82591b5602c4157825900de080c1e48d028f5b0684268c10b029110e688f81b2879305fc06f83c9017202dc0758fbd0872462c2248fb28873037c03f827900be13421e4c3c9009a05fc77487ad190d0f260a58e2885df1c34697425980de09641778f311d9e3d746d2807d18e63bfc0bf80d3045a33ec01c84391c3a44b41e48e8498e73d74767807d1b4a0f1c8288cfb01a200e421c8e1d225a3a140c38105032e073413f805f038606fc2de85af01723e4c7ca919709521ce487e90b300da005c2178f8c90b3466409147d380720344263443982ea03fc01c80d1039a01f413f805f16d21ce439d90cd224e1c9485b906121fe091c36585c9067a43ca177c25900de0abc13c82ef01be10e47658d75039a095c12187a3223a08b466a877380722da221cc4390ee6366c01c817301be43e45b4433f858e0cfa3b9c279039a1dcc01c83888ee7052c6a6912d045e37e221cc439045a33d22b6c483012110e62b68439045a325c663803f225a32b22b6c1cd04f2017c116856c8cb736e42f88dc28adb041403e80df192e095c0b9903d048510e60e68279071208b464b438981be05cc12b84c685df0abc13c825900de0bbc7658d751d7e073412b80d5032e090c3d1917d223a1d348288cd5007201b442e90e909aa31cc07a8ee685df0abc12c806f0162366c77c905119ea065c06a827905de216473e42ef80722da439c83c7032e01f402f81870fa6200c17a82ef1ede03d484381c685df12ac2548f7521da3dc2157cec9055e3cb212cc06f040609647988ecf1eba33ec1c48eff05de10e47c9449b85c61ed43ef83b8887303ac06c817f00fa09fc0e6805f01060dc421c8b690e721cec3b890cd224e200c85b906121fe091c25182c90d96126c742830100ca068489687c1019a3874416829d01fe05c40928f990e4a056c27b84b70a79126e03e83c9820a0f2221cc0eb04fe073402f8037007a3e1c249809d04aa090c42d87a3220244748b9918b08663e321e4c27f039a017c5b48739219a200c392919121fd0bbe06c817f00fa0bbc39c918b08a608bc7cb42ef84fe017c40184a71f190966101806f04b23cb463b8ecb19ea017c13c807d01b615b470a912d1cfa061c08287731df2219417a849b1ede196c177804d085644b473e80db04f2017c63b8e4b0e721cec86a88030fda04fc21c81cb002a001c75583c909293aae075809d03f611dc24985dd1ed211442074439a19a478421c8f6a9c97462c2258f6a893744b473e8ecb030e01f424d88030e72462c2248f6a8ee7065c755456d81b63b2c03e827900be0dc407f803b07123be40bf817123de1ce439d873f0ee2200c85b878d028e056c091812503660b1c19f84f50ada1f34418853c8937129c7b5449584e21bda215c0eb092a026a12cc77301d64624101806f22de126c66a842b1bd244b4730818104b23aba24dc77301d645bc8c4849b1c9601340bf80eb1dd31eb4757c0df01d6073402f827700fe090c42d87a3220244748b98b692316128c01e843309d6124c7f34df984b205fc06f81cd00be09dc03f82431bf2216c3d191011d5e43848b9810510ce10e47fc4e4b845e013c07591a88ee71dcc8c4820300de392c66a8ee71e963ba2725c77301ce3f748c4806f1c96126a268c7390e7e1d0440191970f1a1ec41da84d09c97392c7a28c869feb00cc2114e4b9c963d2c11791a69e97033c05b80b904ee114c345918b0e723d2c3a04fdd81623afa643c17f01be073402f827700fe090c42d8c870f46440488e9173231610cc7fa4e4b8296392a3b9d1890406) (ReplayFast.packedGroup 6 0x17562ea8f978dae1aba7cac2bd06d6025c1394f938d0a0ac27c6c19b0226053a0a0c18121c605027c3c19d06aa0a541d44f7b86aa40ba7bad13d0b47168c7b8c84711193dbe40e88889ed30ae41f34f618ac21bda09bc10d02cd04c609b801d02613d76279817b2102143a214c2972035107e20f802108513d5e028848f1ea70fdc21045458aee15127a2c4ff0a393d0e1ba83429e63105c28e4f2d858a0de41804f278d5217a402b83f908413c961b486f69e470da41794f0f8f9641d48a24f05849e416277cc5cf0c813ba62af846f0aa13b9e40d85711dbf210c2d04edb8ade150276ac69706893b3e14a83ae9d9713fc2a84ec98d4a154275fc3670ded3a5e8a783ba90e721cc80c4e8b824205ea73ed1150ef939be12786429cc3093c1ac4e4f858e0d12725c2b907bd38d603e807b035e05e2714c2c906fe0d1a70ac4f50a851fee02f87fb21f642d46fcd0fd001a47826f4c08301ce03326e9c55f0aad3706028809a9b73066407a91da9b6b01742938875209e050a1c1c27b076e0e0a6c2c03d01b611440364d758ba61902695c27b076e1d643ec83829a3f035423e80410125343e01e844519f710f4676d1d100d9325e2ad856302d2007404d4c6f808a026a570c0850b12161c0668861804605a23f4c19b0226059a3ebc54b0f41172608c82cf02cd13de0c682f90279049e13f81cd00b601fc01d91ef01fa1ce439d8725219a449c85b906121fe091c36582f705f2172488b8341024e1f2c27b88488f4b064c0b344c784fe073426347a381ae010424180928f3f059c0b5811b0aa11e6e1e581c68eef16dc886476983420522397c4bb18ad13f62ed879e885712ec2cc4427a066193426d43c9a1fe0cec12cc1530f29055e03f8281067643220a9d101048d04e6023903480df01bc1e4813901460294067825900de109c06c80dd01a2054c6378ebf1dce35d40ab8de9009a44d4215826f0b620f6c0e141578076055c14783cb032e465c770873900e2111476f8493099316f427341579db6097473081571da9097617c80fd20c21dac09e41538272109c06880d9014a033c12c806f1c2a36140a9825d1bf236d212ec1cd0676091c3d190e1224240ac3cd8d6282a735340a98db5032e0f2c147803b232e1ce40388dab032e0f2c11a8dc32092071a0a9c1cd0676091c3d190e12056054c0ab825c87b70f6c1ea86f6884f01bc7658139019e09640378427099213f43bb8c9701a6337c7988d0289fb33ec7a144c9839a029406784c909fa393c64b80d319be218477c44fd846613f46d580d31e0913f60cb83cb019e06fa264c0cf099232b46fc84fd1a06033c05280a31bf2337c07f81cd22ba0ce414783c50f4a331c77482f507520694695872f21c204fc2938d1e8e5f029406787a31e59132611980a5046e073426487a30486095439744c9a242455487f44278272109c3b484c90eee325c0698cde8eef011c3eb44c9884e096409c80a50eee0734687833b048e1e8c89084c90216418417a87528faf033c81a4769884e01bc12c8139014a033c3b4479ba0c20bd45704769823e1da23bbc0cf21e11da676787691a05109e12c806f0272033c05284270f3609640e6806f0272033c05284270466343c3bb8cac8ed3055c11984c9839a343c663833b2056451c1234427899245642648d030fae109c82283b51d923a5c6da4427839a109c6d5872f04aa090c3d18f9f0ed23a2a264c4c9046613f6656817119bd13260ab8233084f343c8818cc68793089c7b0425b811e1954048413982723d84113806e827309640378f450272109c12d818b02fe05f4147827f039a0f242648d851e4a00e45b48739219a449c83090ff048e0bd419c83b30e1a3c9c2fc8f1a89930f24113825b02fa0a3c13f83cb09910f2612d8e4b01d2020c0c5817f015a05f413f8e6f1e4a01941e48da51e4e3c8c78d85f908921c9c87f44cb82e606c212dd15104b510ce254880284b7073413f84330486089c12d8daa8993465c39c8dc0886f01940d080cc827304e40378427844e3b5219ec3d10ded04e67a2825900de04e407480f3067a3d5a201c039089e120c03683f5a2d6024219ecced04fe073419d8433048d09767148daa82af06548dd41539ac609746e941399e8a096413f81cd00fe017c0378e7d027210dc0c48ced099236d401c8b690e721cec86691270e8e42dc83090ff048e0bd4365833d02a6055c57080910e4a38d423b83e90b92049428584f708061fa47e783f500ae109c2f885e71fbd13260c48ced04fe073403f805f04da44d471a80ff00762da439c873b219a449c39290b720c243fc12385c90d960cf40a9812509ee1a6439a8300886f01bc12c8f451cfa09fc0e6807f00be3854219824706760cf46da803916d21ce439d873f219a200c3a390b70f1a418487f84a305ea1b2c21b8e3515c23c3c0b98091036611dc2ce84c909da3f6a21bc771086d10ce13f807f00be1e8c880911d224245cc5b4918b21fe00e42198db8886f03fc0ba872502b6024409285c9086e13f420184ca9d2f07345b682f51b562b84714c25d1c5139f613f81cd1cfa3a5c19d82470f4644745b480391ea539f613f8e7d217e0be47abc2271f3d3d4e8a88d629e8b3d140374f518ce61c3a7a5c3c507513d161148f429df3331c68187a583420f148968ef9195a0ce412387a521a2)) (q (ReplayFast.packedGroup 6 0xfc60318067193e09e411a8ca285f7018c65286eb00ce327c0e881cf109a21bc2f385df0dba26e217bc1812165073e0e881cf0e55041e0318067193e019464c8059112a266417b82fb050a0be487e911921f6004c0838109087e17ec2fb926c85f7018c4ce8cb485ef17e414390fd21f610fc00983f307e2446417d82f724db1b74395886e933b329c1d6870d133949ae2778caea467167492c50a18886346243cc8db0dc2428437186b9119e186431592329003200443c50d980fa4362934c8050f29499e14291b8a4cb1c3446f461589de394a308c6150d461842931c03921a549869308451088a3ee2930cfa708963eba92fcfb524bb11147d54829804e0064414525b8182008c00c813706ca04d2838c03920e20242157c177055d35ce6b98ebd02ea360a6b9c17702e235ca399c73320cd49669238534914b1afc37186f710e221bc17687b5104a229417286970a553cc62b28f30a4af1aec37e525588de19020a0c2f9050a0502278c4f10dc5494e1f7845ea29f061c8a7486181822182647cc8f193a32240b98c9a991f494c6478175199d494e0bb817119190abe04882af024949469218d00a49f018c68084471a1149360318cb3088e32aa67dc015000e33ea925c06500c633342238cc4a04b1b348125249807a01b420787ed0e75491e09d923b116149169228449089e38f2922c0631956110465452438892113c7d352418da20cac8f9523f8892111c69a523d88923eda91dc8c5231f136446a449b858a126a687c3eb1a1d0ab68c782aca457008c00c812ea39b081c3b581429f470bb409648a7818202d40e04841866a071a199c333026504ee453813b118a237c36185a11082407437e865911a9229e45388cf0c5e48a2454c3110e01229e09d80c50182231446f922b2476229c91f87210b3222a41b8923c9153030405a8fa306fe22a41b191cca47f229c462813b11be22b41bc923d8f7e0c46188888ca477030c060806700ca0c6c368832123e60b541d7522b8276237c373922aa4730ee43f2888ea4570ccc8fe832d114a22b44538f59858a0de43638701110e1d7e3da82e282771b3491586eb23fa04ec46288ad035e226a09dc13b018202d4366922b0dd647f40e380c500c613bc670413b8a6202d4366922b0dd647f419680c509de1d7c09d88b08ebf019c03290051eb23ff475988a7245a0be430a870d1fc504ee28580c1016a071c032844b08a23a9478e8fe901b2146c46288ad114e22f472281af027600ec092875f16d148de9138424a46b233c919d227119148c61b286f6a45f0e441b183e2a45b233c4588435117948ae36690250c6a48a646a864b1191489e03392258b9a184a911c6c90ea2425a910c0c5016a13ba90fc73f0ff2112421d800900d90e0e0c18382a43b09e485947278e4e478290dc28723c145de26d9177102148663f78806a42f032405d81c6a42b123c909c3f708e9412607f817502b51de636a871084830cec12b824102b20014008904884831de4868917d0e960904003808ea42314ec0ae51a383220a248d1504984ee4122907c187020a050a906c05d031e1d62905c0e7013148261ff86aea40f09fc1034bfb9d2e1b8a588cbfb0caa2c42902c1bd09ca170a901ca0713ba0484530482b80ca052401480cc82f320ac0bc520186c61bda8ffc6d30e1d46ee39190548d1f1a3c34891baa3531b541cb91a8a3fb0cd48f944298b9e0e242148640a3f711bc24f4f538bd2015c7a9453d8ade14f28fcc051014131de044808718ed47de6738f35088a3cda8fac6cf23e71c8437651f183da228a8f4cf651b62095c7bf51e78112020c81f51e38b5e1c4a8d6c7212359467e05f80b30112020c8cf51cd83820f828d3c089010e0e24041802d00364732451d1a71145477e04480870711475e6f88de102e635128e3c55b238d47462e28646a39b109424f51cb86d646c28e4c8710f6a44ea8e3c089010a161c2aa51c589ea143a8d7c089010a15748d751bd8d6a1bda8ddc50f236f0b948d9c7bd104546c6041808704e546be27f8556a3531c7438946018c021aba8d3c089010e193c1c48653136d460e04380830dea37ce15c82729adf37cc6b74eb98d82469a6f9d1831be605d46bf4d6f9ade3ae28d3c3010dc21cd443d4f258d6e3c928cfc4ef0939466601c806d22d621728cbc029017a053a8c8c17702e235da424c84911113da61b58f68a3131bd41f34d6f9bc605dc6b7518382e205cc6a3516fa3061a4e85e813c8d1b1a34349852aa2cb1ed4173515d83c2078c3575159895a0fbc21f91c508c9455e2d78598a2ab12c41f785f9087d453e0828fdca29303a4131809ca28f06741aa8166a26b1b0c37f512d81e6440e0cb80cca1f316542a985170b6a14da879c0f321e3066406650e98516097c871c1d504a5437e7818f791f3a065c14783cb0751175601885d5202e04ba864cdb1007e38ba5efc62b0c4e2f7a843c6210c4a18745ed4883910621ba3a6c0570e99420674b901899db33b421d453fa29214fa181c0f501ce353a17ec2fd0d220c0a708c27904fa3842828c53b08bd412612b9048a09f07348ae5049811e455c8b250458e3e1bda821d0d10e960242820c187020a056281ed19b09b93fe606d8b689fcf03f40828d3a9fbf04648104fdd80ba437a7edc2571f9f07348b24f9f80ae00d27ccc71b0e1d) (q (ReplayFast.packedGroup 6 0x1bdc7078e4d046a386c43291b91c660bd41d483651c793936632833d077e386c6e78e329c7b02d400c80991a9601946e8889f01b20dbc21c91b902e638cc1a58de69c1f01946e8889f18ca036406180c123760d9c11a8e1b10ca46e417a83a91c6531c601180191bee3c0c63889b899034884456c33308a2113c17682f7020e15a40328fb51c8a3a946418ffd031e1bac11a8f8f115a320429a4dcf85f22192640c27901b6019475280c30182233c78e85c310ca1c8c38d91b905ea0ec47ea48cf996a443221cc43916d122b601180190a3204ba3bbc73916d10cce17682f7020e3e9c71e8c8106663fa422988cf115a3c4c65a8776915b3e9c7f686eb1fd238f42b481a911b614cc28c85c30e461c6c11a88ad11be23547c28685076e0eb2467cfe9114e148c22ac59f11890cce06280b509de0bdc1768fa71c7a008c00c84551192236c297833291931864312862b119e23244cac5cd0bd1115617b82ed098a3e9c7f684550dd625b63ff88db10ee1b8a30ac2351f110bb617b84450892041c30a9071018a02d4032802300323a1c74e8dcf09de158c2dd812d18d20bb230ac449088a0bdc08380c5016a019445e852709d63a721f8c2f521b90bee2de8f0085ef009c00c82f70842146c08382fb018a02d403283f1089213ac6ea852712da19344ca43f18032009c17b80630842146c17d810700ca3264293896d018a02d403184eb132a135465743d980ca018c0c2818f19710bde17b8477020e0bec25983f1039e15a4060806700b243fc1ec85630c2a149c89c92330896394c7078487092616f42dd8e4d1aa637fc37b808101a23c540a08def1c760d2c3cf523388ee12cc033806300b232bc64f8cb3090e17c4656887507de48ae3fa9215900a118289cc22f07e1185603280631932112c1178dd887b343fc17d83f12272112c1178614867b0f6419e4615818a02d430a513980c6031405a926aa1ff0bec22483f1088e018c1178cb285f70fc417d82f71c8a018c6558453045e3922721c3d3037d263e247809a913f019c7038279046a386a248c6590bf90bee083922105ee16d40e785bb0dee16f406080b5004600646fb84910136352c17d88b51136059c0468367113d12460318cab00ca37440c78569018211dc24384931c86352c04084af1e2a379c3cf8063195603640328dd100ce381c06180b500b20ce41b1836706960b047198e1b05f234aa1f8c1cf018a02d401380190922263c89c842108ee124c87f8e271b520fc4277482390461ef417343f180c6340406885bd0b763c0c37b925b07e23b4a87fd0ff227248aa87fc10700ca43fa89cc10700ca146c71390ff9b9641c629388bc931f018c4c7851b1f17329471384491c55263e4c782f71c55263e7c580630892263a7c5c2f71c4d124628b8f8b092248ac7134f8b80c6145c4c7d22b1949124601380190a2e10842af8861091a1244083806508923a347de8ed70a4e14ec4c74f1581b20fc272ac0c301821c8c38d83b09ca3036c13c88031fba1ce40028b689907320c2278c809c8f008c00c836d025938fe0e690b29c6f09fc87f4e0b831a46e2441c8832295316e6698c5986ce059a295c0b5003202620e7c02700321ad43598424820f49640838063039e14ac2d585b50b76341c0318c5b1bf914ae0e7810700c614ac62c8d3108820bdc68d4c59820e49640e7852b0b4e16b462c844100c6315c17b8cfe9bfb1bdc65ac02300323e8a62cd2590b5a169c08381cf00c6008c00c8c5913723412295c1cf020e018c690852b089a0bdc68b452b917a32d40e780631a02349437588db0d7e1b7443788250a5613e44604cb580c6073c0328cc500ce33ac68092591a4616bc66e818101c2349437585871149327601180190259229602c889111b622f446f86bf229621bc80e88250e021bf4295828505f212ac27d90da839f4964083806700ca073c2278451088a48ac35a852f0ac222947fd8f4d1d4a16bc78e80d90302236c45e86bf0dba21bc80e88250a5613e4460858711be499c38048a58b5616ec7db88db114a22f20e7d259020e073c2d58c9d05ee490c7d54c9d820e49640e785ad0b4e315e011801924561ad44dccfa30ded267689c914493333c1c2248f028a473c4c2248f14839f073c291844905ee17ee7f785bd1e2d148e7f582f78a3648aa0e7c0230032073c2fd8fea839f03640338065089648ac297851b117a224446d8ff31d3e3eb47a4843508621afc29186dd10de073c17b8279109b08d47c545fb8a3604ba1f9cfab0b563eb2176c2ed0ded041e083806319560fcc7228453089e49142fd8e491c4e1bac46d8533082e22f446486bf0dba21c4437884f104a1a342ef45fb916a135446a43f3820e391c2d5922085f7379c6fb82fb1a95041e06280b5020e112422583f31ca6315c72b43f3a46623140838445089611241f985ab1c561bac2d78dfb01b2019c70580651baa22f444888db086a148c29484310dba21bc0e782f7050e0a1472a8e37075a49921f9ce511c7e16f42da8dfd0bee121c1f98ded10c2154428988288bef031405a84ea87e7036423b84931aa20fc60b9907085f705cc44d410780c632c492c806300ce327c0328c99194a03142d78c9d030216ac6579245249a129c223844101c21bac08384350a4614a417d83f105ee01ec040807d191232b464d854d2429) (ReplayFast.packedGroup 6 0xce40328ea500ce3d347c78b4923de46e439c8fd5224e451c7e78f6c824f041c0bb82ed01b202d4033806500b200642278453114a049c7448e791ac23a6c754809b0132123c12a82351d463a0c5a48081094a47bc39c874110061ec40d582aa824f0bb42298067115a0604083802305da113c22988a502e205dc06c84cd1b5236f411a8da3169246e46d99147024e3662430c5170841133e2af849c899b218419982ed020e45442668b49016a006404d80c1004605a42af8181089e0364247854d19063e147f586f710ca167c25491b905ea23547e68e55112d13365a480b50032026c060802302d2157c0c0816701b212640e786f7189a235425484cd094a133c7fb85ad1359313603f80811ed60d548dc8fd29693008c13c828504fe3e048a38f5a91ab060406c803b00b2434a452c17101b202d4033806500b200646b98ec71da6397c76e8ee5013606042478ee1046a02042528ecd113747bc13c90aa90c30ccc176810701b202d400c86f10dea23542e1889b114a05c45a4845310c244246b94b499b7616a477148a5866623542ce82ed020e036401d8065114a3a944dcc18108712296176810711aa0ccc37a86f10b86226c2ce80d900760194229886116d21cfc3c681b3030205fc72f48618ad2019c03288610b52161c6c78d611b5236f40c086eb1149226e08381771135235619988d505da041c06c803b01860304033806500b22da439c90d50ee248ec7a68ea51dc621a40b890411cf640ac17a8339076a0ea47ea48d591aa060417680d90182019c011923b1e9a059c1a7834b1eda3f5413f91b892db060406c843891ab019491d8ea48b53030405a80230032316404c4333818a030c06080b500ca0ccc0c0817f030606147448e5f1d2a3a9c2d48861077e0d2c1d7858709dd16a6199818100ca06147538c6b0b524882199c0c5016a13bc176810701b200ec4208332912b16d464048419eaa1e2a199c59d05da041c06c80c100ce019401181b302ee0ccc6c78d731ac2059c420834b069e36cc12e8d98908303040118107066635cc0b4855b02ee3184640433382e2030405a80230032026c2b18333108205a405a80190136122c2b188950d3e16ac2a84895816a006404d8563190121066368c80866702d400c910885db018c08380c3016a31546808333112a337417688d51a4216d442080d301be325467c8c81067a3bca420c5b50b3a018c62a8841190123562ce806300ca33140c080fd027e43843c5876f107e315406080b5004603840d9884102ee05c464a8cd302d2325c29c86f70b5a348c254857c917305dc45c48cf816a00641338098918301fc0e687289173034c048489580c6019466280fd00ce018c6758065198a030405a83e5037e070469183d7078e16f40c78cf91a1a348413c80e305f212a444a9118916b00fc0ba81249003030401184578696059a199c2ed066616dc2df80631a02315406080b51c861bda199c06308ae3484176859d1a02041c08f8cdd01c2210440085610a5e236c35f88b50b5a1c6c69188df11aa15dc19988c108023d12400c06318aa14cc400871f204522d608380631a020bb42ce8cdd08ae3484070884118aa1bda420c06300ca33140c080fd00ce33ac06180c100b221040d9878b0f124384865886909ee0bd468683bf07520ce41a5814719a521060318177192a030405a8063004600640b88c5b013114ae0bb87d288af115c0318d251a0214ac46d86e711aa188c3149234900322e40318027003222d421084051a2d14ae0318d250c5a235222cc03f01a60aba22bc61900c6131468086eb12da116222ac5e90d521472176c06305da3402199c62d0dba200422b42ed80c6030405a8535248e4884690845510823372083c0c5016a041c27782ec85ef17c413c80df0ff610fc007801524390bb617682f700c60ccc6808cff08823412199c2f705da0ccc0838b488667018c1758d171a42113469242eb98a234742208d32820f0bb417b8063020e0bac4dc8c65066633744678caa866731944dc8063066632a44678cda8667018c19985bd088608bc6724333888231944dc8063189a233c67042eb820e0bb417b80631a0233fc66b84410b7a3412083c3330b3a0bb417b810700c606141758c53194a340467f84b308820fac68285b518e23274649852b190132763a780c5016a018c02c802300f6034c020875b050a09fc2758cfd19e611dc0488173190b451c6684c7180c634040328cbf0a4e12cc06280c30ffa20fc21f85830bd617e437c867b1a150bae17682f700c626e463282eb1a2e32ac638822f1a4932062dd86f68a57391c2954c7180c6113469085bb1bf90bae17b82ed18ca0baa44fc279113d319601180190b6a15840978c4c85d7041c17b82ed05d626e437b85bb20e2315e0328063198611046644c51888e4282626c063248a32ba4dcc0630046006435b86b50266313244fc27f19e10bae17580630886227a175c06305d608bc64e8cb2913f32d4654433385da0bdc0338063004600646758ce7193e33a42208cef0b6a16ec7d1806300ce314437b42ed80ce0bb41998451113e22b679b822f1e9d227e199803d08a20bb408388ad190216d42de85bb18e2061444f8e2718f21bdc1788c9c913f16ec2da80230032227c64289b91c91227e06c85bb0b6a167406180c100ca315c6328dd1113e))))) (q (q (q (ReplayFast.packedGroup 6 0x1852199c529004904ee19980c5016a04ec27741c98aca147209dc10705d62244012844b088a00ec01380fd0156019c02c859d0b5614ac06c879b1e92030c0e4813a8f3741c4012452b80ce016478b8eef1e32063c2598527046a394477d42eb804a0bac294c52b0a690bae01380ab004a018c29488db0dd60bac45e85ab0a4e346c2218d348a53009c0128107023e019c36d88c9117a48b429985270a52158428e86dd0d4a1aa44378617203a195c37e866d11bd009e0138777804a48b431892288e6f13d428647299036210c2d24027804e167429a80270b3a0094295d071248d009e0558025004e0064462852b0dce14bc91b922c8a572314299852b082e48a2295c02500ce009c00c8421084614bc45e922d11b6149c2948611244e195c36988df09ef1cdc37e4497807e14aa246c5ab085b14e42c9434f8a9a05a21a4c34920350bee0c080df1fb90bb603e807b00fe0304031802305da3234648834f02cd0bb603e8081016a018c00c85a90136122c66a426f85ea3e1a0fec6b3237504ee0c080fd027643843c581b302ee36dc11a8da0839303642668f83027716fc4268ff28187060406c80fd23de09e439c911d21aa43344338435086237e2055c0630156019465f802520e2030c05580630276341468385af2475030e0558063027634149278025094e041c0328cbf01fa019c67380c3018202d402c8cd711220604070918f118a072487084f710d204fc67e82f50a4e341c0fe87570f1a06dc0d983b502e20ec45708cd083fb018c0338ce704f208ac67b41c980c6019465f818100ce339c02c80230f1643f40d9828504fe05c467e8c8519e504ee06280b509de018c03280ab197e009445e85270b56341a093c5bd09d102ae05580db01a200942248445024e3df47bb84cd1b3d049e05580d901a2009422280c5016a049c27584ef0276124c17d413b8b7a35f2093c0250892497c05580d11b5a049c06c899918fa030c05a83db058209bc88681c8824f009c00c849710c102ae083803b16d200942258449018a02d439c87e7015649847e1813b0b7a13a423b84871f7e12b41f7846081571ce486a873b004a1124083806700ca049c09d81fd1d1a3cec07e84f71f420bb405585af0b7e3f02055c107004a11240328e8d01fa073c85b8747007603040138023003210b421088a50a16145c6d688b5015510b6060802308ee12342478dad012205d4055c1c91dae0f3c05542ed820e009422480651d1a03f40338f3b0e7600ec02c802700323ef41f788c11ec620a42f385170846233c24e41fd824e0ccc09dc13b020e0194448873921aa1cec01284490076019c02c8f071d1a3cec434818101fa04fc216843103fa1ca209dc10700ca073c39d8747004a112401d80c5016a1ddc27488c508ee124c3cd82ed0ad204ec42288788f37399c45c8d5c8eef1cfc3c6810700ca16742dd85b50b561bdc1768e671d1e06140d9817702e235742d48e5a85db041c448873921aa009407e82ed1e1216fe0c783f38a4e04fa176c10701fa1ce486a873b00760094033805910ce21a40c0842d0a4e10c43948f3d03fb07f440141278e7243540128449088a041c0328fab1d0e03f409385bd07e63c042938866824f0094222844924423eaa055d20102cd0096083812705da02ac01d83331f6a03743bb812705da041c0328e8901fa02ac1998fb501ba1e6c2d78fb7031e12a444983710b7e16dc63c81a9016a006486a8771027a0bd401290df06721bdc40083671da6026482081751b5100960338f3700b2009413c88d48f370bb409381070156019474483331f6a037407e80671e6e016401288ad1f6e063c25488930f363de413c91ef0e722356401807f00f601f47af8da91da6099c7bd479b824e0bb408380651d1203f405583331f6a03744568fb7031e12a444980c1016a1e6a449c0651d12019c79b805906363e7414282f91126436a456c56924b1229605a80190135133605a80190926026a093c2ed01560ccc1178127018202d48b684cd00ce22947a78ffd1f223f6413c80dd1c15229603384531e9a3e3c7ea827901b6382a266c0651d4a114c75443bd85520ef2199c0c5016a46520d5c1ab089e11447fe41ab9fd2114c7f6412787ae030405a81be815702ac7818127044e3bf2093c10700ca02ac73680fd00ce3bc478182ed0182008c8f782790e72449c86a84f71e1a049c0d58d831ae6451c0b38ef706723f6a0d5c2ed01563c0c05a8019013608bc790845308a23c742498f12824f019473680fd00ce3bc48f7873b216e1d1c06d803b024a142c0938f1d03563c4c228822f1e4106ae0138019084211dc24980911b05049e262844f08a6148c4148f208157041c176803b00ce01941998127099a06ac055818103063a2473c8ea51d06113c22991ef1d363aa439c873b0dd6433485b88290a160494008810104023ae446d41ab85da041c06c803b00ce01944528f4d1d4a3e3c07e81ab23dd2296176810701b200ec8c78438899b049c17680d9020e00ec03284cd231e22944dc8e88914b13348c782ed08a6049c08380d9007626e403282351d51225e0c0806a899b049c19982ed020e0194752818101fa036401d8b69035710e439d859d216e04942858530824f0ccc176810701b202d4032801902ee05c40938ea51b763b8c0c0809904aa454401180c102ce) (ReplayFast.packedGroup 6 0x1b0417f4eb98bf2487275ac4bf0b3122c600c88b09d670b6c1ac4ea982920c6a65ed1670ad632f2753c4bf098236da752c31b0db13a8e11383e2964318b45904ea186b60d7404382da9d3f0214043835c9d3b02ec2c942db85b60b7401a4d639ac639f274dc39107c13a5624f80eb09dd3a1e14b87109d070d64740c63b0d5d39f638e83910e2539ee02e90ee9cf315c418892569cef0b0c1714e73a4721bfa641c5cd190539c62b882ca9cdb13548414e6b8c6647d2734c2d507420d6a29ec2d507420d6227ac4f50a79399e31a90249b6f1c646db4c118ade3042732c3792279175e36b85d70d5d357e16a8d5f021a0d7a60bc577182d398e355835885d71b5c1754e5f8aba13fc72ec0571cb3014c28e4e558d620b5436886ae908b21148a5436185aa0d8224dc3790935393637a84a08a1b102c2864e4780ae10926afc2d506be357c0b44e43a36e144271ec5710df9383e368832b0639382e16286cb0e5537f6105831a991713cc64590849ab3356480c4df9865a1bb26dbc6cd0e1d36d602780a09b670b141714da387fa48226d0c3632359360e1b182d507160d6a642c3791909359e09088198d1e20626b2c50702ca154a6b1c6a7113535861d086d50e25202640487129abf0b541cf83589ab741641ac819d02d13566162913e9aaf3a2c73e884c9a3704847ae4cfb835e2a1240cc8190dc121e60448035025a21e267cc0c9076130462b88c1099e30ca418d4cef86d646b2675c51d19d304340964cd58e323152669c379210133365f28c470c3e310a661c19d075d32f64168ede997700c40108132997300bc8104cb58d2e150a654c6b12089327e36383790dfd0cfe38e870e83bf077c19f4c9d8da6185a64bc6590c420eb264ac31f1923066c0898168991b21c43da881b1891322e8d9850e990b1cc48424c838c6217a2640c62f0b9a31ba4cac62f132931e63758cd698e31b0c32c86fc98df1b3c3064c6d8242279240cd16510e1143627a850d1c2914f629e850d9032143260cc5771831273e09089ce98d7038c8b44c699c9e077c89d4b8d86ea2e32632c57106ea06bc7ba4729824206bc394909898c3196489a4c5b8326033262cd0752109315e09088230a213156366871298a7043409a4c518c9629ca0e2c1930389313e1bf9137189b458437f4c49a122143a61fc0dd22ed090613d824097c3015c3aa41578312055a5efc10b21d52f7602f90f68aeb01fc2ba449781a6125a248c6c309212f6606e921e9693038c7c94ae1831e36d2522c19f15c109760c6825c937312ac8674523898a148a45ac0ff116926b62258c5091bf062c90848db8abe47ea30ec61d17bd15b606b856c91ab0a3c89648cf8332455a2a2c4f90a89100e06b840291930384819488581be2212440c4ad110121f6141887c90eb018443a486b807221aa131c4a504c5073e0cf81ce918b067c1a740c381d2030a45cc03f117123062b191a6917b06540a448ad86f21efa453c1a521d92296075809a90bb034442e489b86c6417a34cc71d0d310d2614a83488faf067c3eb48938e3241fa3d3c2930f4d224602781fa90f30fdc28e4869909a2522430c5f90b51213603e807f1c9d20a6261829701992026353835890030ae41f147278c6a1c9a3cdc2d506391dde31990248e4f0cd48124699872e1de2313c6ab0c25185606d85a88bf70b3c1b2835a8bef03ac04f45a999f61c9a2cbc1cd240d14ae38d87128a531b2435f86c51891149631486230c5a30fa291c4490355147e36b85cd0c19133652486211489115e30d86290c4e2f8221ccbdd210e2f621ecc0e518dd0cce2ad82f789fe154a176c19f026d0bae35783fb0bae00d2165c6bb20da1bf2131c3ed08f2117a0e8c3b307620d8c1af41cf897e15342cb413b8bb211b4320410780763fe2062c1d30421030e13180ab80a2026202cc04b2069009e0e091bb037d00962fc921a803300640138025018a02d402c8401088a13bc62b405981560064453806500c6009c0128107018a02d402c8cb9198648ec66484e9099a11dc2438c8b198e00fc25683ef11721d14060c7e708c101660328449089648841178eb28033009c0558025020e030c00c844500b2225403281cf18d1016622585ab0b7a019402c80c1030a08bc75a40c180ca03040118e710316064472c84571cd101662258445007616ac2de806500ce016409d8e6b1cc639cc73884cd046a12cc6ab8e6500f6034413c90d28277112c22285ab00ce019402c80d9027617dc0e88e9f1cee3a846af84b3046a16a47408e5d04f247bc03e90aa83a301940338059099a121c6b38d591aca358c11a84b30102226c6ad413b81b200ec2ce81770871006606185ab0b7a01940318027004a041c6278cb919960f6444a801905da04ec64540198966019403180b50032133404d85a9198611dc2458cb707d6331c07f81710a76117c404815a827701940318027018602ac2de85ab19960f6465c859d020e034c0bb822f199a018c013806500ce32ec01285f1096602ac02c8227197a0bdc13c921d0a4a147c3ab90dd0596074434c878d0e6a06d41db830081870194013806301863324055822f2495030e0138065004a112422587771d65009e012802705d61114224813b0666030c29185af0f3617ea061c0ab004a0bac22284490896009c09d8ff100ce3d1c08380590186)) (q (ReplayFast.packedGroup 6 0x296a2ebc0fd0bad133e018842285d700cc0188e10855f06a4391856100b203c402580e50a36144c29785c301de02dc05c859d0d6a0f9c1ee836906c6133c157878f0e1a0bac1d982d902391e3e1da8d5d03023f9c0db915f0f1e1ec46b588791a86353c5a48d5490f305c443c4d6b9aee35ac5a48d7a90f3278c6ac89c88baf06040bb803f20e206da157c04b00b203c407280ef0e4606a42b085c30a26146c26783e706c60da41ee80630d6a0abc07d82eb10f207542eb487981661ad443c80350aae3d3438583971c230b7c1fd45d781f6012c05980630d6a00cc2eb870b22c1175e7a692770aad0bae05b80b90166012c031870d1e9a0ecc2ab83f71fd63e3c2eb82ee855f012c02c80f101ca03bc39181a90ac2170c289851b099e0f9c1b183dd016e02e405980630d6a39b41fb82af0e1a0ecc7c7811d05d60bba157c56100b203c407280ef03521c8c289851b0a16012c2e184cf1cda01ec1f3836306d60da41ee80b70172018c35a9279205e1e9c0f081cb22ba1c2c1d985d7055e39fc72d8e891d263a3473a817f094e3ae2157c07b03020abc70b8e2b1c4e38c47018e11094e17e485952798ac249de32186ab0bb6047443c4e6d83521c8c1f3836306d60f742e180b90aae3d3438681e383c61912267c1a90e460f9c1b1836b016e02e40b581670a9a00bc01884cf04a60e2421142af855e05dc4e889e113ae279473689dea2bf06048af813c959b121c27547f18fe21d3a558cab10c522b32815c11320554176023905ca4eb03b40e35273829a1d4c05b801d206949c63fd843d001f003c937c015216549b62b8926b946206bc4eb526594762a2c0d789e48cd712dc33552618ab6161c2a942ad81b60ab4036525f8536031292dc4a509b9496602b81fa909321243805257897e11d2927c565094149362778469093d492e1ca83dc9117214c445524788e61542922c327212948ee07184a9215d48e602b8fea9dcb15a477283ba8e671ccc84743078d8e0c1a91bc53b1d8948d62fc85ef1f71185613c8614a1cb064c04280f521c9475607191d4a18f065c86351a180b64682919c03b01fe05c406c815b212201b28edc0f100c606948ed522d895a0fbc21d522981fe05fc0ad41e384a6078c3205227822623121e7c3cf07861bda8c3c18f230d488607885ab1ca1487e07584b90916026c0108474a43b173c32142f78aba0bda4cec6bf133914b62e98e6e89f703f427d852ca4371b6c29a521188de374a904c15522cd481e1638340a3f703640d8911fa23e01b28dcc4451fe146de79b91b38a4e3cf28d3c6ab0d460c828cac2c70e55463e2ae86f6a2ef149c4334e6186ce39827fbce6f049e398a5a4c27d16913a6e38e8e9a98ab1c6462a436586ca3fda8b6c10b1179175601985d48283017c0a050db80ba436a695c1831a550abe01f82ae99db06047ed4bd9889e00f403647998f321cfc5b4800723c1219e5ec8449209a219c009800519d9453e03e914ea2c3012484642b5857a0ad406650f78e36156c87b515780aa41940974c558d9a1c3c14e8c548cf31b4c33c8710a27f04848a2513986da1bda89bc055084144d62c585c2a25b1c4414b8e8706ba04640b4510d837a43fa74bce970dbd3d8638d8f60a2130a4487950ff87360e6406650f78b0e170a74dc3631d351efe2b787bea1df190c3d38616a1db020c044849ea1d70c7c10a8324a1bf1a94353811ca19f105c2f450b98b9a184e36b820f0c2542ae072809ca14f174420a85e88483035412050a18d561a8c18f5091a1961cea843c60b0d5d28461ba8a10a10706941d750818dae184a83fc0f104752ede02a813296f32de45db5071a1720492836c417094140262629008a0bf1054280851ca08b0214043835e997332e41294feb81123faa56dc37906ea2b6a820c6a50c2540ce145825289db02dc276502b833605227fcc0570bd115b6020856c9fef0b3c1794ff3833a40827f5c3f700693f6e07e813e87fb0ff423a4fd38a3a1a943568503202e3f3e0e9876986421da418e47318e620b8a7a6c0b71e993ad675a85569e5b1b1c7964b978a4e453a5bccb9706e62de266bc375077526664cc8cd6860f36cc1838f2c96b31b5c7c786ae96a32d445ac4fcd807601b27dfc3211f47045c3574f97817202dc1d74f93a00248fc8024f91888e114c68042d185a20b4c01a4f8f85ae0b6401a4e51897613a227bc6bb09ed2e0602f8e5096b32e041bf8b58989b13e42bb909694f30dd4626834294570dcc5154a6b94d629e42bb8a6c95072a0c7c4c56b14ed2d461bc837516a13e163688f809f07043c08886ae9f030b6418e4f77832e0eba0efd13b06ea077a7bac2c7058a2d320abc1cd02ad3db61ba8c60871f1c24357438d871a0e3a7b5c0b9016e0ec27aec479187d3d6e882823a9eab187c6224f4f8e463c9237ec379077114fe362857709f214fc37e4f4d8176166a743c3a31d0e0d627a4c4e509c603327a3c4110a393c5e0f381f300693c568ad84da9e1b1b1427c85770a7e1c022d1c5a30e0139ae19a8e6a982b15bc2b88c1494d715bc2b88a6a9dfb12fc2c945098066142277dc04d02653bde05d85989de7045c3a94ef18da61c42276c0c909d93bbe2b58a729dcf3b9c8334ee586e23352771c63523f93b862b492569dbf101485387369dbb1acc2e68f969d9b1b1c37f4ec7858a) (q (ReplayFast.packedGroup 6 0x44608681110aa52aae0bb84de90c312d443048b581a201b23eed01106e61f7244cc71d21fe1c4a420cba5171a309a3d7c7af02ea05c46c047af9ae205dc75d44f789ee352a2ebcde502e637d227bcdf702e6379a26fcd7d02e235b222dc1751d6d0f466ff8d5302e637ba1c0c17702ea3b0a035c51b00d50cce3c687ae8597193c4f042af805a108a09fc105027d096e7c1812c847f04140ad41b9a2ba094a0d4c4bf0a9a484a045c19d06aa1e7a035c0d3055e022c035803f0a1616741da85d7047e06a439185610d6a06e43c587890ec21d1c09288b5012203ec23b825b0b860b2c524814885970ed406981b90f0e20d444c807b199632dc66281850966200c16585390b0248044e681670702067466042cb949205a212dc5ab22f2332465b847b118a331a11fc59d076a034c035803f011621040dc406b81a60abc045825b13a208fc01c806b02fe060427b902b07a23752035c3b500d50a8e72984491c9108fe2b080d3055e022c0d4825b0e4627442e1859d047e0a8c64c423f995e32ac2238cb3094e0184069807b076a40ac6b5917909ee360c017801d006203ec0bf81b50f121e1c86587471006056411f809508ee1d5211fc27504aa08fc65042a381a60abc045825b13a232ac65784471966129c030807b076a16740c081b50f121e1c3c887471006205c16584df012a0a8c1158ca2859732bc26a89e084b716ac12d817f030a2e0c8158dec84b7034c157808b04b60b2c01c83b50b3a447c0da42cb8b5632c42978513155632ac2938c992056326c19990f915f22ab212dc4c501a60abc04583b50802167412d902b0a5e16ac1658b83036a2c743c58787193232c487d88350966149c2c18ac30afa1aec29c86e10b2a21dc65687ff10ea189422d42cba05632ac6e8803912d9096e06982af01160ed42ce86b5059605fc0da87890e8e2ba412d8caa95d30ed4069808b0b3a1ad415782cb02fe06d43c4880515d216ac1998cb10b2a12cc6568bb987de14ec2324ae9876a034c045859d0d6a0abc57482ca95f314ec6564ae982fe06d43c4874704b700e412d42cb81a601ec0d48723076a167464d8de700b600e42258def0b5637b40c284b3036a1e243c387471006023c12a82cb17a2378c574828505020f846ed8ddd06c61e9a165cdc70a4e275a045c08b0596146c0b98177076a16742d58bb91bda061457c4bd180ca06843d5814906160c541898319072600a400e80311f7e3d242f08422977305dc8158b1d170706140c08dd6963b00e406983b515a12bfe72b85271c912be601c80d315a1022e165851b01a60abc045817302ee0ed42ce8cab193640ac0ce8c99030216ac65884b30a4e06dc3c5878721c220d409f857d01f6267629c81688f27179c92c433da2ba40ba045c51b035205dc0b980d3055e022c1da859d067a326c6b7803903062b4219ec1a920560b2c3c98177067a1c8c1f0836306d60f741da85610a2616ac4ce8af915fe059c0b68551090e292257fc0d300f6167400e803101f6108c243879f02fa06dc3c5878721c2389c0308aff163a200c1408e12963b10c425684b3027e3ab257fce390b7e373257cc561059606a419e83dd0e460f841b185ab082e2be4524879e95f303dc25c84ea933b03dc1458253005e059c0b680c90aa211bc275433d8ac21ad419e899d0b3a034c15787930a362be40bb83b515fe2c740c18b83195600e45684b8381a601ec5dc8cb1194612cc13d8b82977301840c180d300f6112c72b8e2109662e1613d90c2963b329c719844b1c752bfe815851b00f616741118aff1c7238646538e331b9a38140c284b30a4e2e0257fc0d300f62bfc58e8b85096632c46eb8dcf1c192e1613d80d300f62e0e030818321852c766e48e011c3e149c259814095ff32ac6e88e1b1b9e381a57cc17302ee326c6f3844b045e37ba574c27b046a377a568c841036d26762d582ca8f270b2c0bb81730e46158435a85130a5e16ac90091bb1e4a1e4c20b84870aa2267457f864f17c526764ce8a598c9e192c57c499d97962e145918bd10d7e451416384f90f6631a4395823d23a11e4e0bb8a590f262b445c1899d16392b460468ae9133a2b4252ccbb9011a2bda524c0b7019213aa3c7c117029d0b2e06982af0ac21ad4297851b05961e3a3c9caff011a2f023c7c17703521c8c2e18173011648048dd8a4909ee067c0b5854d093a296404689fc87a311246e842cb81a60abc0d487230ac2146c2e186b50596480437b91bb07a2022c0d4819f02d643dc2a6849d0f1d0f460bb817301a6022c03d81a91bce37ac64d8de109ee129c01c83d1077e377c6b7827b0306468232fc167099f007426744f79bce37ac2248c9a86830b241a042cb85961aec0bb87230ac205cc35a86e110e21ed4416920123763c9432f916509ed197e56c914515d913de045808d0ca613dc20b8b2a89ef2cc4593903f08de11742a28b34859706a439185610a36170c2b480d3055e0b2c0d487230b8615a433e84f6859705dc069807b11060b2c0c186610cbe19fc327864d195e217402d87929943094c6504d77833e059a6b5c1a302992d2602b8035082a4962157c1a90e461ad402c80b701de0abc939814906520b6401783e707ba0da41b58319062a2d247df4d5d80fe01f46b44b498bca4962157c22d055d296e3428879888e291a3c7c9ff011a) (ReplayFast.packedGroup 6 0x352a87cc291226142f685a8596a0ef205c26d4fe781ba038493f486789b648544074235846a352a3d4c07f01024a1c6a0423596f234fc3d48d390342351c14282351a9e065469e80e110ce322422484a70b5217e46aa82351a9e1ea469c81951a7a0384253819b1a7601f40be8b791a7e017c0d08d47050a200c40681a31aa2167c4338c890892136c23b87571076032406385eb0cf61be42c085390a7635348d09213007a3522442c44118e51ea611a8d4f094e2de469f817d110a34f407087a90a4e35440d2819f1a8e34ec7f3828505f201f486d4867816e44123d4c2351a9e221469e80e1094e41dc6a3819d1a76453c5bc8d3f04f2350c11a8d4f110a34f425380e110ce1ea283bc2351a9e221469e84a701c2219c6448b791a7e0a1400885f121f1221611a8d4f094e2de469f9107032606640cb8c891a7635446a380dd0a4e21fa3d4d077191108d605b8235220a32221f9c5f11a9508e611c8c88846b352c11a8d47033a34ec03e81a51aa2068469c83f31aa62de469f817d0966149c5c090bc846b469469c81951a7a03640cd8d3b00fa068c6a88b791a7e0a141f98d5300be05f46a28d4b0966200c3d482351a86444c3278884a34b2de469f83f31aa605f493380db217b08ac6a143f387e603648d28d3c87e74a245bc8d3f02fa352c2f8844b24e20a146a383f3217a462a944c0a725124a2e6a884b31a954a265bc8d3f02fa068c0d28d3924ce351a943c63d1a994a162778d4ea507121c276528181be036c93fcd3d220e32221f9c17d034206740d28d391fce0fcc6a8527984fa49e2184c3091a8d49f62b0851ca39b4734644527b8436350a5abcb571aa5086e10d8d44a4f31a0c158527781ba468292dc1a1029d489e0798eaea43312941f68460844b08741128d4314b6354a8e6c2211a89081e11a8d448023063402e82f9239a43f488c91210022081a8e6c00b001a4732907c2991ede34fa8edc2070ed6483a635c68518d5475e2ce81b69f4704547d151d1878a229a8e7c5272185170625485c0a3870694386863d1c0e166a7a5cf4b1a8946762f5867a80c7018c07780cca33311242d58d4ea31f0ce40b3516b830609ec401516180fe0a0487e515b84f209fc6a191c31a81447e25e870d0b5616627cfc3fb1f3d44460898148a213111c87cc2391aa5430e0a78d389feb12cc7fa8d50a1570f946a8507d81ba01b283bc2331a8941c6071868b09c14166224844119121cf46a4430d861a3512184c3091a89005602f875b2166202c00a84649c7f01fc71f4aef9a823e1c69d454b80ae31740be8185030606040bf8d511a8e34e469d84bb0b56019404281130b32164c7c6870b0a960c4c0ec8aee9edf40ec7b75045802a009281dc0e3050e11244304ff5895a129c6a68d4f0112476a7b7cc891e1f08b46a24ec38e1a233a75dc2ef1a8e06240c68d3b244e34e25becd4304fa038c224886116f734fc5bcc2151a892d5e1118d4495eb05f40a64aef87f600d2573c0251a9508e611c8d4495cb17e41f584b5087d181678792068c0318143004add9d6e194c901445b88b6475a56dcb75175e0dcc5c94a3b94762d5c1bf8b7c94770de41ba8b4e945728ac56e8ae706fe2bd2515cadb15ca0dcc5774a21942228ac51d4a11942228825a8cb5116f12d565aa837f16f5284e1b38a12941f283c5344eb793e6271c09089e69d5b03448cc4e9388f2496a73fd15b09b931b60b185fa8027004c21d4a13a0b206741ac4a119422284a507cc6d141d2d361ba8379169939b608c81669cb703c409c4e5793ba392e32889d28e6f3dbc39b4e39820a1d243a2874b21c21dc43c6905b233a0562719c44908823472718cf53083d3886698844b1ff5387e2b2841721d9386e0448083093938661b190449c2341f42a14e0d86d6228a0d5c619089606aa6b9c0bf017a46bc297859289ef35cc27b4965a3be2592313c6a70c4d382e059801b2069381e2cc855b0aad38163bd880b08c937ce0b981b2936f146c21249698106021c451836b1be50d76043808506b9259e1b58e4a86bb0d8c1ae487590ea473c46f460d8da6174c306496598ee259c4db89650c3625a24dbc61f0c4626da4e0cc870c89259e4d989670c522702700c03300620b7a6ffc0310a0a374c6bb85509bf3173c018824f05ba39bc1c490590982059423a4def81d2026a6f6c29d0c85379e2608d2e9bc745ac42e4a018ad23ba24e5ca01142a04844e54de18d621ad4299475f909e1d7c34a85de9bbf153481d4ddd8d8244446d94ddb9526192c54e4dd78c9629ba6eac64b240537463258a0a9b9b192c5324c0f8c96303a6e4c4931b81371e2e38e0a9b0306347ed4bd981ba2f62541c47b187d281650289d702422972535ca6b15062a2a6bdc5d30c8535c62b291ac9adf064c8e04ccb866a392a664c3a70291331e18e832103423efc0a44cc58e3a0dac1cb8e4a99830e441ef4cb79ba60bb42a8460d8cda1832658c01f1fe932b602680a0994f2a143258a88994719b434c4ca181da070264dc4c3221132663368db697a31b446fc460f8da619b43074ba580b601740308cc4836b167c0da4b8d80b6036c13b875697071ad48c74b1d82ee00fc069808f0caa22e257cc55b02d12ba61f684612432103a556c04521552aae83384f320ed137e127835d06b21aac08c88c50c8d116e555845b09bd)))) (q (q (ReplayFast.packedGroup 6 0x12d45bc8d3f002a34e40c3807d00ba018c3ac90b51e1e00946448ae7800e434a570cd4b096a005469c818700c601f45bc8d3f0bf2437253ecd4b096a2de469f85f9002a34e40c3807d00c60bd486e88d59a96005469c80fb004600a411a80cf1fce03346a784bb097235445708d4c90af12ec2d585928ed71c347a6463b9a96005469c807d030e03ec03191190a4e354402e87590fb20cec8398d2b076a2d2c69e4463851e0a546a18d41250238fa1e4c0151a72008c01482351b4a03dc6a391bf05f234fa186c3551a810c260368007040109663b585968437086c69f41ad8eea44840e6815385f2080200ac01502a6355414d8d3f035a0a5c6a0906105ea0c220d6c01502a6355414d8d3f022634ec14e8d47052e350419d81cd00c609620a9c1530f2a00540d68d43051a34fc1458d41039a2b9a0a9c1131a7600540d68d43051e351c1458d4106760a3469f81cd00c6054a0d6cd4b061a34fc1e48c8900b6044c69d80150532351c94081ad017201f40318235096a1d643d88463076a0edc0df8d3c88c74a0493c8b5687930c3410b8d3e861b444c94081ad022634ec03e8063046a352c2fc90dd05ea05320d6c015019602e40898d3b00c6008c01480a3031605fc0c48d511a7a351c6cd910711aa0a646aa8c891a8634fc6a588612076466494240159a960f246aa8029004608d40d680cd019e00546a3830d1a7e044c69d80630bf212d431d8d3d02fe118a31dc0cf220e0c0c1f6d05910c232221e4c3ed035a19ec62e82350226045408b80151a8e0f246a685eb0c76352a1e4c6390c7a0f24357463b8052008c11a81ad019a033c00a8d47061a34fc0898d3b00c612b4231817f1a7a441c18190590b523222231c07d21ba0bd43d543ed8052008c11a81ad019a033c00a8d47061a34fc02f81131a7601f408b811500c63174384870d0d5e35440c586391a9a12bc29d8ecf0eb50f26384831903a106b60d680151a8e0c340898117046a3f9c1f88d4f097612e42ac83c91912036c06c8d431a7a0f2c87a43c99a763f9c6a784b91a9a12ec6a8853b1aaa441c69e80df1a860f2411b8610879334fc6a585f914f906b600a8d47035a35141858af4835b128c1868d3f00be044c69d807d00c600743ac90fd0eb642d487d880b02ae35540d684b91a96353c2fc90450176217c1e441ad822634ec03e806309460c3469f805f0eb6202c0ab81ac879340d464441ad9a9a3554251807d00c6017c3ad880b21fa43ec3ac883d1df206b429d8d510976352c6a785f907de199c21e84d508c106b62518031003a119423183ed08ee108c6a441578946130c2608d4b1aa22ee46a64015861a34fc02f81131a7601f40318189035a0fc400a84a3098613043ad8d4b1aa235344058bb8802b06b41f881131a7606241868d3f00fa045c08a8063046a31740ab85eb1a960f246a0863b0c7a35446a684b30a7600521e4c063039a0f2231dc63b0c7a19b43578e072211055e0d683f1022634ec1868d3f022e045442b81571c0a35320abc1ad1d02352c1f881131a7601f40318189061a34fc02f8115022e215c3ad880b07de017c11a8c5d08ca14e488486af0c76055a884c7070b353a060d683f1022634ec03e806303120c3469f805f022a045c42b875b101635448848d4d0a763a02884cd3b1c0b017c31e815782ae350242bd28b18ba352c42b84ad1a99215e33d86390cd71c1c35743f1804600a411a80cf1fce033425e8d4e835b044c69d8189061a34fc03180fb004600a411a8d5507e2033c7f380cd1a9e12ec6a58d510bf21bec0d688570cd506b67f38d4f0976354425c8d4d0a76029c868883b02b616042ce81ad20a634f21f8c3f11aa921e6937843e87e3044c69d807d00c606241868d3f00be444c3ac883d07e2354443c85f91a9521e637d80630cd50fc68898d4b1ad60c3469f85f9022634ec03e806303120fc2186c30d0611181e8798b7c861308d40a64063805e317413a80631c0a355418482110c0e34e408a81170c11181e0148275004608d47028d55005e018c18482110cde03343038d530cda352c07d910910f208d42df8d510b3216bc2d5821b01f121e610e80f11a86353c3458878a21300a413a8023046a38146aa802f00c60c24108866f019a181c6a985eb1a9602bc052876f209a1ff439f9087088e10f4004806d2399421e6a780f11912112c8c5430980c6086c6a1827b06113816031827d24f5237e46f8d4c8ef711248848c888c13182484340639a7e09fc6a082851a8e018c1aa8e05050e355411a877b1aa2456e38691c30a0e166a3bdcd3f04fe35041438d550c7a35341428d4700c60d5469d8339015e03ec29d88df0ef63b3e4058e8188ca0fbc6a540639a7e09e46a18235005209d4702806319120a146a3802311aa34f4066915b1a9e09fc6a082871aaa02bc052802f18ba40bc15e83a91d9e0b643868e811aa2045c69c91771a9538160118d3f22b6353c13f8d4104f2350c1428d47050e3554052827501f608d462e84c31aa2469470283b3218e0ebc17a82d91a7a0ed41e2863b0b3e3efc18c915f1a7138161438d55098235346a583ef0986354413f8d41050a351c05780fb06720d5469d853b1c0a237a8d2c2870ce635528adc2871aaa08d425e915a9d031c24740514f8e1e1a8c32045c1830a1702898c2870a4e17e48ed5113896a) (ReplayFast.packedGroup 6 0x38fc6a083551ef63e1c8748255076a42bc6a142258be210d48c582391aa506b61498d4702ae35440d682251aaa1ea4261870d233a08ca149cd4b002a34e40048d3f00ba018c17c82251aaa1ea487e911d224208cc2f884351aa60a3618482388467018c00490dd1a7d08960d680091a7e352c03185f921ba08166a580091a7e17e432b81571aa2009469d8023005208d403f808111a235046a684bf0a9a03347a6863f193906b60048d3f02ae35440128d3b1a9608d406581ad00fe02046a08d4d052e15346aa859b0c7e17e464e88d0835b002469f80151a72017403190fd224206b46aa829720c235020d6cd4b00c617e4102400982ae354400482931a8201fc031828d1a864a0400a8d3900ba0a646a3818d0eb6202c0e388030f0e032c11a81ad1a7a0edc0c691d70b25071e0128d3b1a9614e42a688811a9906b600480b902ae42aa004c1ad02ae35440ae80251a76046c08c80151a72018c07d802f18ba002464491071a7a06040e38d550c121ea410882f521b5071e1128d4a8013352c00a8d39035a055c6a8815d004a34ec03180fb005e08cc0048181031a34f46a385af04b235541d980bb038e16440b290c716f9071e0ab8d510b5e009469d811b023200bc11a8c5d0e161abc1df82110d32071a1dfcd551a9606b43018d5314b649ea1d9cd4b04b2355401180290c0d09662618ec2848f12fc6ef42339a9611240ab8d51004a34ec01882350102000c6a6806d097e153423a87430b2611dc40b859d09b5002602e90db0eb6461417a87fd001208442f5885e835b055c6a8815d004a34ec6a580151a7201740318031004600a411a8d4f1b7212ec69e80cd030203c464485ab0b2614e42a68d4d01020fbc8b98803230a201439c803d08be421c6a4847717c2354a0aec023005208d40678fe7019a12ec6a7415796f6057469e81ad1a86352c0ab8d550bf2005469c80631a8a091c06c8232848f063c293800e82bb06b46a18d4b02ae35542fc8259002a34e411a824702ba235417a82f91e96351a12ccd4b002a34e407d828b051e35046a382f904b2461a123c1571aaa06b46a18d4b002a34e407d8339048e0a3c6a382f923461f548c34247835a350c0798d4b02ae35542fc80151a7208d40ae88d505f2351c6a283c5037d055e3d481ad1a860a441f88156846708cc64441d18bf2003a0d6d28102bb005469c818f1a96149c031800f0bf235543d48157802a34e4031818f1a96149c07d8fdc801f1fec007843e804b352c00a8d3900ba018c03e818716f234fc1df8d4303a24a042f580251aa2149c259875b0ffa21e2012c1571a8e00a41df8d43035a008c11a9281048e03340128d5516f234fc00a81511a9634e4018801d0e1a057425684a71fea35341818c891a7a219417a846482bb00946aa81571a8e1c3401483bf1a8606b401182352502091c06680151a72061c03e805d00c603ec8b990cb08c60bd41d9833902ba14e47a6446380fa2de469f80151a72061c1df8d43250207442f5806321b9055e1df8d4316f234fc00a8d3905f2055a1dfc0251aaa2de469f80151a72061c03e8d4b00c603ec0118029046a0a441f88247019a03dc6a784a71a8a2e5c86d8d5105ea0be48e88d46848f00946aa80151a72061c03e8d4b00ba018c25184c1098612f43ad8d4d1aa2353c3fe824683a300946aa80151a72061c03e8d4b00ba018c6a19281091a1d6c3fe81d10982130c25e8d4d1aa2353c123c3ef0a4e1dec21d41d19a864a0400a8d39030e018c03e805d091a1d6c41f917322022de469f84631a8a0be46a382f5035a00946aa8151006200740118029046a18ec6a887951a8207445bc8d3f039a352c00a8d390a4e00946aa818700c600c411a8c5d0df21c142c285830a7214ec6a68475048e0ce41d483c7077e34f437b859f0912353a3cacd4b002a34e411a8151004a35546a181ad08c60bd45bc8d3f05f2351c6a2863b1aa2149c940818700c601f402e848d0eb620fc8b990cb01f61e5437c85850a764a1a3cac235076618f419c88de8c7700a40118031003a1c3445383b3077e0b6c8ad835e891b005469c8b791a7e118c17c8d4705ea350c0d680251aaa05446a58031003a008c0148235096612b46a88d4d0e1a119631e81d187660b6c0e844639a8606b45bc8d3f1a96005469c8023005208d40ab8d4708c6128c2538ff5019a0c0c64488651a79118e6a181571a8e4a040128d55002a34e40c3807d1a96018c07d91190a4e0e1e1778d5082af06b494080251aaa2de469f80151a72061c03e8d4b00ba018c0118029046a118c8b9875910fe18ec40287d90a4e35046a88157019a18f46a683ef08ca14e47a685930df216bc1c383b71a79118e6a580151a72008c01482350946129c0668d4f01e20c0c6448dcf1a7906b694080251aaa2de469f80151a72061c6a5806301f608d414e82971a8e350417c833b035a18ec0ae84b3094e14e46a88d4f0cea16ac897402596f234fc00a8d39030e352c03185f9096a00942468d4325022b8417c84631a8d123601280cb1a962de469f80151a72061c07d823505160a3c6a08d47039a0cec17c913110fa2b846a887951fce432c6a7848d02b900966a58b791a7e17e400a8d3901f6008c014823514fa00940678fe7250223540668d4f1a860be425d84b91a8e35146a88d4d078a464c43a40259a96)) (q (ReplayFast.packedGroup 6 0x6405c80b51e1e322400482110bd63fac6a682191a961cb46a940af804634e46a3818d1e1e322402d8019019e003486940ad9e1e322401e80ac801b351c0118d39000600340568739219a054c5bd40ad8032033c7878b691911002e6a38019016a00240568d3f015e01fc0408d411a9a076c00592391a91050e2d78246801702bc005800305ea008c69c818d0032033c7878c890286350c07b8d4f089e1a4c0364143815e01f469d800b05ea008c69c818d0032002411a8157060634f409e876d0fb2050a0abc29f0032033c7878c89098a113c07c8d4502ae1d043a187b1102e088c6a9868b20e20ac42ce83b50385055e7878bd9191102be17a80231a72063400c80cf1e1e322402d880321fa1ce48708157015e2f646a44157804634e400c80cf1e1e322402d8009046a353c18180f71a7a350c82d8d2b231e34ea057c019016a02cc0048c5d1a8a0c1418781d31f3d02b60118d391a8e063400c80cf1e1e499c64440198032352a053c1811a7900660048235003202b4057406789722b3200ccb791a7e029c6a780671e1e322400c827902ae4a042d484451a92002411a854b1a7a052469c818f201e35420abc009046a02be0a480ae80cf17c403340af814e353c00c8b791a7e09e47878c89250234e405785eb02ae35540338205096635441f2800e82af00645bc8d3f1a72029c6a78279250212d40e885270e5e3542057c01916f234fc13c8f0f19124a0402d80af1aaa17e425a88d115ce42ca057cd39014e353c00c8b791a7e09e47878c8900ce12f42f8844b11a2185439690c11a9a354400785b30c7a350471b90cd0e7236146a4848709d1029e00c8b791a7e09e47878c89250208d481d81570892129c6aa85a90bd6029c6a08087052e03340328d39035a02bc0e241ad831a08046a340a796f234fc7878c89003209e42539281089216a42f5903b1aaa055c00480a71a8e0a740e782011a7210dc0428d3b031606b2100c18f070d073e5bc8d3f00fe129c7878c890892006413c9281038b016c40187392315029e5bc8d3f039a01fc2538f0f1912006413c928100b6002411a80a721fa44840e28200814f002411a818d014d006600c8d42804b112483e4019804a086c1f988b10436073c6aa8f0f19120a1c00c8d4b096a081622585a8839f25947878c89046a00441488d4f019a3f9c22984c11a9635348d587fd0e863c3c8c58c88838f09f487e41c585ea0be486141438286059a0d6d1791aa1057625384412255055e6a58d3f04f201847f384a3001208d47b78d550982130c6a68d5101020fbc3bd815724e21d6440190fd0be242d439c90fb1aa610ec8e782f50519055e0c780231a71050e19c8382815f18f40408d4c814f052469c40679aa608bc6a2406380fe01f46a091471a7500961038d52803300646444023801208d40a4401981b234f49408d431fce353c11a8d4507ae43d2008c0f721f1003e69e8c89014e02b4057801100ce003c69f8d431a8a00646a391d105ea42fa00cc0a7015a019c00ad2671a7d004600a823500220a448ee4015811235342568d4a801f029c056823500ce34fc4328dcf00320bd46a3918b114e1cfc1da878d036e167400740119a7a32246a18b7b014e02b4057823510ca373c17a8d47114e0ed4007859d036e0bbc3c685eb0f31003e38684a30b31002662e8d4b004a34ec08c811b001212d425984ad094e35546a88d4d1a9e18e435787070b56073a004c0251a76005469c806301f6008c014823502ae35440d68011001e35543d484c3019a00246a7830323ca34f417d8d42801300440ab8d51001e35543d4815d035a005469c806301f6002469e81811fb9002600881571aa205746a5910720b2322400487fd0e86462a004cd4b001234fc82c80290046003c6aa81571aa2326c6a19107191218542f580151a72018c02e81ad002205743d487f7245a3aec6a6400f8022055c6a88023004a34ec0a18d4323ca353c6a580091a7e17e40ae81ad002a34e4031800f030234f488383ec8287352c0048d3f0bf2055c6a8801102ba06b400a8d3900c6008c014800f030234f48838db9191240ec6a74011835a002469f8d4b002a34e403181c50286071c6aa85f90022351c14782951a8635049078e371a9e1e743fe915515ca35342ca8d488287032c0d680091a7e055c6a88d4b002a34e407d80a31fce4a046a78d4307920a4414581431aaa35043b685f92179071e0d680091a7e005469c806301f60a7414b8d471a82063417c91d2838b06b40048d3f02ae35440128d3b002a34e403180fb0a9a353404081c5038e355414e8d47031a46d20e3c0251a76055c6a8854d1a9a14e40d680091a7e352c2fc9158838b032c0d681571aa2005469c80fb01463f9c9408d4f1a860f240a18767100a071a0d6c0091a7e055c6a88d4b046a06b47f3928102ba353c6a180cb0b560f24148828b0b2635546a085f90b2e49a40e341ad9a96005469c80091a7e055c6a880251a76008c01481ad0302063469e8d47220e16bc12c8c891aaa07146dc8d4f2076350c87983cb242d07162d780b90196233c1cc81c4835b002469f8d4b0526351c0d6828f052a0a746a18d411aaa01fc0e68eb8835b06b43d482051aa906b600a8d39001234fc0d682f50526351c6a5805d00c643f488e8225001234fc0128d3b002a34e402e8063005e) (q (ReplayFast.packedGroup 6 0x3a47be80cf06ca0b845168e8d0fd23b5c07f817102fe048c85d8763076a0edc39f8fa123de0c0c79d4a2d817202dc06780e91efa039c7838e2b01ca341401d8b7d06d20d941708b7b13a228b443681af076e3b5c5208fa102d643dc6614b7d830238ac07e836505c2425417985c91dae05c485d83b5076e0ea47d04b7b81ce03947838e2b1a0a03a47be80cf01720d9480d8f6300fe09dc02d8b7b0e722da25bdc18121aa200c67684311f692da601d80d916d12de603f827721f92d5e07b84ee969701fc03d8d9895f3093c90e40ab893a02ac24c4af588de35d2577c4f90ad6488a573c63515cb192c5304ae1833e05aa553caa713b929f653e8b9095b715a48454381870236240b88d78855f006c1574acd8c962e8a553c64b13c12a9613f81cd04852a8e326864b17f129f6325864d170d009e37a86f301da009a533c6711ae90cce0f281ef00690aae06f82ab066606da51dca3b154e0dfc5514a5ba13e4712506ca6713c60484506434186e60d0251dc37506e62a92511c64b165528863258a90942331643c04a0994a6192c52b4285850a0a04795429b951228e40d789e080ef01dc108829b243926de0b88cd691bf302c6b38aca91b728ec56d48d586ea481a45ac11524b522a61e28556861305fc18444918c361242453c17f2465222e0d2911e910b1b1471e4881888e38ca235c46b1bfd137e1b384de90ff0dac665487d80fe2e3243cc4ab23a921d63549040848306241204865895a494a422c479243116a607b85a88527158c1494315894e2212181c315060520fe2b28f4690170ca4662460f8ba6183a3fdc03911691fde14790c68fe305c491447958ac61e521f6c71b07d91f662ae8eca8fab01ec6ae416f833605ba3e8c0eb1b91175601685d48f6315847e947a9874644b23cec2d91f7d1e6600e8bde8f2b1c8c902477b978a2f4c2b88bce818b031411d476d81ce37020e8c54d03a11d66029908c8613034c6f9413f830e04fa0ffc05f0eb20c240ff90d28eb31ff43a18b688e8301441fb848f08450f361e083cd0ded1cb69288fb48e1b15c445446938ae239947b8908a8cff19fc42243d78e3a0f5a33bc56f115118fe3678215244918ee81684bb016e166230ec6d51cd20b541d08c948c2b083c678460b8d66408a303c5631d7d17f62e3861f0bf9180e20f842500a240fa2d9c07b00b6034493145a9897a13ba19fc33f019a163c44c433f8b1a19cc19f45978cda35d22c2c6d5063a332419044918b8e31c444584908a97191c32082970cf50efe28d83be8a4b01544db413380aa146c8328132891b18d4920429985320842244c39704710f5e1eb871288cb0e441eb8e7c88c71c741b18cc088af129c26e4439808210343f88090886f472484741dd841e182c30481dd05bd10ce15f83e687e706040d943f189fe11bc65b851c815f173c05a88db009e099c05743ed8da6162433b870e87af1c741f083df19361c421e4c7c9105a428a1e2c16702da067c2a843bf80aa32ec21243b381721f421c3c63317a10e164ef8a63024228221c1c0e7013d0c363919200861312cc293843e860b34b4389430383420a641d442fb895e4142158c367049e37e46ad4295821a064c0b4428d809a026a006c00d0a4a0a34315862518790a36292828d18810a4e34d91ba851b17742928f54806700cc129829702750a2e02080d302e6410c0ad407395f201ca137cdb32112327a12cc4190391091e7d28f6506763b6211cc369059a0c9c8a083de846b00c4010812c8467022425f90f0844b15ac6134223982615c4615421b985a305461942078c963082102c36307c1080637a83e083b703648b741d1833e3bf20e7c6a50d5a0c7a0e3c36302cd071639092411c1e087c1ef41ad8d6e44e20abc24f0c8d054e01a85db04a202d62378646815f0264075906e815b064c65c803706c902a635586a30639029e25481911005018e14e9102806f04340b4402381be071a00cca1114420de41bf8a22802b0384219400f86d24912006c4390c3a115c5f1400b80a23faa004c67b0982191a003c0d922ed00165bd8d45000a09e41138d42800b00146a580231a72006478784a7096a12cc6a783031aaa003c6a84005804634e400280a7000a008c69c818f1aa2002c004800d1a9600641818f0f19122df412c8d54800b002c0038d3f001200346a180231a7200640678f0f1912016c8698037000a00f486d8d4905ea02d2004c00900c5001e00c80cf002a350c05483b5070a00640678f0f19122da40568003000d02a600a8d430016008c69c801901723c3c64482350152001c0c3818f030234ec6a88d3d060602b439c90cd1a9640ec6aa88a70e1a0bd41d79061061902b600c80231a72060469e8303019e3c3c644918b20b2352a003c0151a86008c69c8019019e3c3c644805b100643f48698b810e724484003918b23c210d46a540a9804634e400c80cf1e1e322403f807d0152350469d826f217d005600580231a7200640678f0f191203cc69e8181217e351417a83c5001a01fc03e8aee801b008c69c801901e634f40c080f71a9e033c7878c8900b6200c39c918b0892352a005c0231a7200640678f0f1912351c0c6801524f600640678f0f1912008c69c8d47031a005400580231a72351c0c68f0f1912016c00c80cf001a200c39c80ad1a9202bc01b80b583a6) (ReplayFast.packedGroup 6 0xbda0bcc1790a8502b62fd80ac9b4f1b4c2324da5823a096401a42b385660aec0664d9b8a5e070a6ccc6d30cda1c5a6c3c0bb019206fa324c4fd0c9136166c28d8708f611e46d34d879f52120c6d54d859b5a3ef423e8faa9ab7352c1904c6d8d52184a4f7c64f13dd280e50189d0815b0e4419780ad08c63a6c63682bf0381305e15f8d5a8faf1f5c0b482dd1d052c560de80cc8bf702b4039c58700e502b61c885fb182e0cbc2318e9b03da0adc05648b191622c521b6c8b106d92e064588b80977322c45dc4a679162299a282c8b10a09119645884648eb322c43ac433391620cca19fc8b1067d0f5e45883d6846722c41194d799162439a005c8b10015358e4588f9e9abb22c491c401191620042031c8b100c52d664588b589ab722c48ec4899916222625a4c8b1169135564588eb2856b22c415a4d53916244326a8c8b121c9326e4588c9a9a9f22c47f547b191621ec21c6c8b107190b4645882d09a9b22c47a44d4b91623e3a16dc8b105b535264588ea08bab22c42ea4d47916243ca6a2c8b11bd1350e4588db89a8322c46cd40cd9162033201ac8b1006934fe458901694070484501440b881628f269ed02b063d34ee27e8e6e9a733b2463e4d2d88de155257fcaff1bb11e7e3cf85548117161c2af846f193a3ba42aa80b50d4a022c2954bdb8ba643ba52cca590c96194c57e4a5994b22f6a695ca431a3f192c52344898daa1222307c20f0c1d33c692b86408a1300bc2844cd78d4a0ff42a48f50999719cc6db4153882210640a94cc9849e398c0ab4cc5883a3962661c0a123f2013428e46038c0641ba660ccc106aa4842660c46f016a19142e982ee99733ba4354855f08de02d40458554996f22c42829247006932762ad85870d521a8c2a8863918f9054e4588423242205940a94c958d5e13f645884fc991319b42964c7d8b0e3e62635c8b11e2d31761d186750e21316e2af920080e739f434d83631ac605940b1807298b319b48ff4c3d916212c412781570c8a1aac5098010986b3e8c0a4440d87d610322d8c32f0e460f9c35b85b09867158c7a74c2d8e4615847924c2b8d6a3d8260bc2cf02b1304e2ae8f4497eb041429c815a8147028c0364bdf8e363bc25e9c64b081d2f3e92a86a91dd12f3627f87a0978b1abc1ab81b888cb0d8c1c88e9f08c92c2e585865517e91a36413868c977343fc1eb45238a4634cc8dc8ffc9103190432382970371148e29188811a492e5e3368c80972335ac3d58cd488ab105c2b28454971b11ec42e40079f8e3ee42598fb91e163f0c74880071a112e1e5c3817502e637ea5c3c00502e2361a5c0c08518b52dfe5bf8dad01c6367a5bfc0d501ae3df25becdb102ee3c2a5bdc07d1cf515262a484bf07f92c5680b851c961b0dfc5bf4a3b9476164a533c6af0a0b141c28280349477166c38d8710895712ac34284e0945b173c515ca670a95216631a8bd09053055c2608e6e8fe310d427b47e98a3604c23b1c7f121222da22edc5db049a190a3b0c5ab09cd1d760c7923a89630d9c127827286db021c414433b80fa3d9a181c19d06a639b217cc0db00b609f425a90d2851f02dc06484ee84bb305c61a42418ade15ac5e641cda3921b720c6c6b51d0905661c8836306b1048e80c901f193d046e586864b1629041e4f08121141501962558c6a802f38ac1708365020e1fa476b80ff002e1bc41b6836900ca0bd45168dad007e05d4091875d0ec61dc4866815906920c0c08d8f6282b305d407f807d1f42062470e90491ec614e487487a721c60a5c7be8f3b018e032c13a8fc50ef2035402f87570b3612dc7e0411ba0c23cea032c01706d20db43788365020e38ac5168dad0f561fa476b817501fe3e840c4806521a2046c7b1824106760a047be8213209e3cea08dc7e91dae01f487487a721c60a5c7be8f3b04ea3f1406a805f0eae12dc6b58fc080cb1fa476b8fa1031238740ac8f631476438c14b8d6b0e29005e7158365020e1fa476b8065212a0bcc8cb82d302363df48a890e9042636b47b18f3b007e05d40e6805f002e0fa478b401781fe01f400b87751c3a063208dd09505e60b4c083811b031b496c7d0411b85e60b4c84a8e2b06ca041c3f48ed703da28b46d6817504823d8c87180c7029d041e5be81ed1c562dec7468365020e3df487482131ec63cec08d825d1f41046e0cb83cb051e1fdc1d482cd0daa0c82083ce2b1b5a00fc03d8e8d06ca0b8406a810703aa1e9c871902f052e3cec06382751f423f140c682f902363b5c0ba80fd10b2416a08dce2b1d1a03f41b2816b21b612c425b8b80820f36b47158b7b06ca0b847b1876102ea3b5c3d2811905e60da40838f6304ae38ac01f80d50e92024c23b82e116f61d840ba8ed706ca1e9408c819302d6046c018801d04ee01ec746805d1f6a2e1c5158b79031e3f042a68fbd1a3e3eac2f2842294572dec17983691c563a3407e836518fa1abc51582f50daa436c0c6818f1f423f042d79092970f12cc2568b819f8215347de4a2b9ec601745c08fa1031a28ac8b084b509663f143838fc0970337b41d44107a23a2e040838d049703064c894476184ae0354715803f1d1a03f404787490ec2048a516c04f145a02625bdce2b1d1a3c1c1708b7b1b5a2df60278a2d03da02625bdc0fd007e05dc09187610e922c72516c0e71e0e38ac0728d050076)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35d214cd0e30c8d04a62ec803106d21adc00782cd091217546b1831707ba0f7c39190530a9502b60f9808907ee04aa050c21303ce0da45eb81f30142005c09d86b7025247c4095803105320b4c16780ad0db2358a169c1f50276005c5eb82b7057e47c41b481e703e604ac20880311a5643a41128a490c910a661b486270a360bca094c2b70426079c0f98129027509e611d8ec3018a0a643918c32847306ac6954129801e12243bd8129037243a42dc41b99b060e2c815831a8143005c09d83690d6e1c8454f86f6802f04ec5eb80170a6a145c7a7401786d22f5c0f981f5027635c426782af18d632c46a78721076a07b410c822b0472028419883df05a62e940cb84cf0d6e14bc28d85170dca139c5e3905306ca06e41e288a90faa164c6958017150209e42248d0719ee324c65f8cf3113e1d7213ccf791f6e3a247af8da904f21d722d8c5b1151213545284bd797ae04ec616853497af04ec1b48d7103ea14bc2738f22953f0da45eb91f295033bf4673475d84ae1d7253aca75150215dc54f4f238e5a34aa619cbc707b92f5e353851905e504ae168812a8b63134c26c8a56893f159424f413b97ae0cbc0fa81f303ce07b409d85b114b104ee20f842507ee04ec01885d90c8e0a5c79145b18b620cbc39645b18a620da461985b09e47094c09783649e2f49dc8d080d11b593c3e78785ef0be23eea787cf370bda3d02619c22b03ea14c4619841f05723c3c0d58a589e1f0da435b8f0e8c9313ac25e8d79017e1922787c8950a61274e4f0864d13a53bf679b84491e753bde00486429de30a5c12945b99d9e16e400485d920953b3e3218645011213f2198c36906621c841f34ecb8e121b62702c0d101b235f25ebc32f06d214c457e9104978f02e406381c08ef70da416686d7063a0e5416686d71c0909065e3877b04822f5a764c03b00720012761c23b05320f7a291c0d9036d06ae0d585229b9f11248034afd8e46373a112cafd04491cb63968ec324ba341261dc41709cd08966848fc308923ee210dc2250435306e28c91ac825704ac1794c1589a62ff210dcc1b187615dc10d4225982a089410d4ec3a486110467f4ebba47a3f0275ccfbb1e8217c47e5452580aa1494018812e9d67414c5a94239a4821b44166872106620da411c83950432381263ccc7919c93a8636a8c7c936f23544db91449d3f105c0f581f911613a365f286ae939f273c5174e658d4a14aa083c10714c9398e72d84451a112c1e583864f184512ae4ee8cfb1469057e014815e81c7038c25541b581c206d25f2c6a717c933261b38cc889131c74244446b8abe11aa43fc72110fd396638d8e588ba3174473148b5862622d241fc501107d07fe25981fe838b0cac0e24e438986470a032c27d00c938e60c48e388f53031c3d4463f8c5e18fa1f8c55f07e1218606f916a802b061400a4287850e21820dac1850369355674f8d54977318c45dc4dfb9f5e3ee42208fc285a71e5c3a982d31e452f963568be524c1101e2048407149935266a685c298d7140c2808c6a88671b4c1f68432988f0b241a24c2f88b627723b2c19d0ec930660d181a10e252dc636086bd16e1092629d876282bf0d9c018801d1aaa3524124815f0199088e111856f1831308616281211c852f962c38be4981b19544fd4be5860614aa5dfc6b50ac20c323ebc19f0fad2ee62e690ce935b03ac13941ab835626b468b844d1a412bf67c88d0508963ed2538cc2f0ad63082440c6bb0dfd1cce3d987b720d110ce1eb8bb91aa610ca307c55b0359083605c820d1eb5179635985e51cc9133639986d51bf61acc4b286190b9e183c77f81f103d207d444082d90d5e045c87583a114e21332440c5cf0d662202266cafd0db61b8443887b5227628a431684cc96b31b6c2994b45899a291a591c0a918692c8605d82c094e31afc35e8a70962348741c4867308e92bf657e862116412bf6591862516891cce57e862d0c421ccc6fd8619162237ec30c8efe9623105c85c864d17792bf66fd861903e23bfc39984171622189457e8655177d2c466fd861903e2259477f8733214e07a45ac841716212cae2818e8295f7195459547338e663a346fd81f10c5a18843278afa9787193c4ff4a4f8caa293a399ce8d0e6630343128bc28e67311c3128be51bf6186477f84010e662f2a623ce8d1bf6186477f8401188e1ccc6114e8d9bf6186485c4e85841e4892440ce831aba358c1fc82d511013a0e0fb81e900693a061c9831a96b3173420e8b589cf7112c2238cae9cf3277c0d78a869ccb144c3574e63882617a272cc6d5074e162c3894e3f9c7a02aa614c55b0ded097612e8c288cbf304c32f82f69c0b38141904e3d816e3bda71bc6b509fe1aba5acc6b51a7e2d621cfc3a501990e761ce839f0199175601085d49c0b0b34185814902160bca095c12b1c0938ce2cc819f0aad377e27f8dde9c3b06940664dfb9bf618ac6954e0f821a05b2703d1a909861a626fdcdfb151d381609480349bff06f419482bf07b908161c582049bf718b46954df3a0560c926f6c5d316b137a636d800c9bbf1ad472f917e814f09ec053468782160c8233ec6870cfa39e2587c64f161d37661b38ff69b9f06f42194dc9821a04ba5e3c77b0ade15dc5e34db98ac246ea6d5c563035919be3378671019917ee21283f7207d163e2c78cd5033a) (ReplayFast.packedGroup 6 0x1ac4428c6a90d5a331a40fd02b15f62f8a387c5ab1dd10db642885de82a713fc1b68ee924221aac71e902b205a0c7c0a990928bfb10d436490671556207c2b488530bfa1c3a61cc2d51cc112462b88490982b1b5463d4be38aba373a100c6ef040102b60568c39182a2f8a6e9c2d5074239821b6cee924aa02d49088e3d033e0db26e7c4ff065d36f635a825919592dbe774846f16dd36e681592109aeb0e5c7038e591bfe35d40664da580a607ea2fec6570bf90c9672c86d50649364e0dd924a9963006c016842521d931ee1d0879a85af00bc16b8fce9803466c8c547d381a61f4a5bdc1fb03aa31ea301c46f0c052dbe5b786409567342461b8db0948b08cc55948c19962133c00544df83da137a34ecd930bf236f2315c367049e19c4198862a89bf137c6e88ddd1b4918ae16e83328763327c1d888ac86b3093c1ac415389fe054c83744df8c56347a24cc563118246ec350869d071905661c884de81871c8c1b185630dee1a6c3508391113605647438e7d0e22067c522863d1a9a06f4600849901860f8a296c6570a5920a6237815719921aa45bd438d849e39844148f95071936963258a1e9683192c5a04671849e14b433883589b330b3c1278f051446284c01881689a53014c694812c8ef332c492c439f8e36396436a8beb0e1e1de42c4839e9b0704841734c898d6a13fc64e8e8c849732241254b278ad20dc46cc4a538f82290e3da8db287070e0c593440b94a629842028a42880f101c2054d758cea1a6267cc329041e18547c091789683194c4fd4b27968219345934cc1a406192c0834b63857e0adc4b480cc95c71c8c4b48ae307c52cbe597908516c532e638d9134891313fc244414585b20512198c5d9066107fe0c781fe996f20fc6d241dd83da0772219c71d086532b60f6917e8b8303842e04c6f99f232da5bdccc1197128b60c38b7a9013032c516470d8d8a1c32145c17f0515197e17b81370cbd137e12784df1011288e0ab882908e917de35a8db887071944511409fa3f217dc1c18cad013e304c6374d63853a0f8a69bce011b4533e604280890aa933de603836c99e30b546f9835a997f13e48ca4c4189fe15746208e36991b065418d4c6f8e4615847a685c2962b3e048bc831a95f7068c17b4ae383762c521ebc3970daa0f5a56fca4902cd2b6656f8ae295a72b4c57d8ad88d1f04843478c8d0db92b7e327864d15bd2b4e326864f15a531ae2009008988339b4197433da2ba0cf481983dc8cd70e441b1871d1d463a6a2a5c46f24aa157c0ab854b098603243cf424d88de495405a824d006a14146e98ee9023219aa61bcde30ee50aae13d83b7055530ce7ce8fa1089233f25c4c72318512bb62ad855295d72e24575864d15d9051636a8144874f477c5f543258b5635341d2852a828b0e9c0a28324980f02dc74e4bfd812e123c3228beb8cea19cc0664b9b809e37ba5c4c6550c9e2e2233cc71d073219e25afc64d0c962e6a571cae30caa2d7a584c56120bd0236584808d17d52f7e1cd816694b327ec4f8c64d13e119b632a864f14ad092e38d866d1af631645ef824b17f90d9652c812b06c91fc64ee8a8d0fe229ba600cd4d207d07d612781f497ff2ffc6009209180d30c67dc8faf1cc637ea0f3c1e71a5530b6104820b05992ace260870e89ab136426a8ab2984b1aa42ec84230a39304632386410cea438a606cb1107ee0e223d7cd6b0609175e3d785d700092ff62c583a89477065c389471784a640bc06380cb0cea28ec38b4bd79fe640840cf871493fb2f5c4fe4bf78c8619142ec847497e305ac0ce819f0e252f5e32a864f17f916c636d8636814316c40504bd58c9e29925e7c6750e292f065e0864d18192f0652b864f13e12e963838cf0863b1b541d2820b06392e3e35f86bd183913f68d784fc96df130c2a54b558da619b45ed4b4d93ea47144f94a4194822d345aa42a3854632ca27ec4fd1c6d07d61af8b21006d07b60fa81ec9627193c5894b0f961e310a1d8c5690cae2f3a1acc35907622c861ac819d06bd07b60f6822286cb0d944f045258a361492585cabf086a2b1a205ca3f0816290a581cd4f207d2c062158e3e9547192c5494a9f9536193c4fe4a71819633e2528c63318dd00ce2ec8033066129065c78bab06e62dba51ec0b9017619ea504ce2108a648fc69149f99a2a3f8c2248fd8913f192c3288bfc8fab2a8c621477b8d6e30a2056cbf101591d764fc89fa85e70bcc324c64d0c962fda2eaca090c9a194454745b98ac632a22c9c0cb16411226018855d08e622a2236c0c7016e0b02208c64b09550f1673c8a3686d3139c396422384460d9632789f884470a644fd421b8446086a198c46d0c8d0cbe75a855285e72ff43288c4084bb0974327864d0c962c0212ecb0b0ca2194c581422384ba088c30d8c1114e1088e1118c310ad6309212ec2f30c360972179c223186d0b4e08d864f0ca63102166c2531ded0a663278653151d09e62368388841b40cc32141f3a006373c69b41e78c6e089209dc51b22ad04ae27b8c8f088a1ebc002812b02e63792095cdf5088a37da094c031084902b65f18bc109ae2f5200bc32f002d02865238a3d09ae290200bc369002e441415f80ed15fa0cc429a4017a3e2005c1b4813b17ae079c05680a1047607cc0f686b718d604ac2ec812904f2083414c82cf0c12)) (q (ReplayFast.packedGroup 6 0xc6c8d383210606395484985528153054c03581c3000e14d442986d105ae14c42c880a917c6096401a8d4b1f0a0c8481581a11e0a3e5c1d780cb053a13bc09b41538a6a1b442988ddf0a6a1b4400388530a6236f40544137838e090413f40078a6a04dc0e285d5042e083c29a82190a621b4437686f10dde082c0358be303fa149428a8007051e10ac268833305d20c7c1d7811103e9001e5f181c30a6a1b4437686ef0d620bd411284a1009a04b46758d4b01f6042c7c18f052142054c1d79083037209040be80071a0e3eb40ed8e8e83fb14d410c853117c601ac0e1850b0da21bb43778477041207f42c88d2b044a07bc19988b1092603ec07c41fd8a6a1b440a941c78b2229ac75d8d06826f071c09b825c838f14d40e2c219204904de10c8137040614d436886ed0dde071472d85250941071609b82030a6a14c436886ed0dde08240e288b1094201d457a41c58a6a14c45f1806b038604dc101850b0da21bb437784770412012c8149035006a127471e80fb08de03e20dccf0b04363c2207cca6b01f104de29a85310412369436886ed0de2083c03581c3041608246de8ddf112249643548591185a3bdc63d835508b629ac6f289dd13a218a47e340f99c5a36bc22c8f0881b7127407c8ac48153164427380a114d63f0204fc4bd0cf501ae0e2848d0a660ca414381c50ac207f406d81c7037218c40359105017228f4871921c80d70ca406d8137099a07140dc81c7050e15840fe8631059a3cfc0fb82f5047634248748f6520c2433439c80a9013e36c43fd806b18621ec2035c5610d6601ac1ed8f0a81531acc05490ce859b0ca40fb822b0bc6179c6c98bbf0f6102a61e680a8850f0a1c0e2413786520714143848d026e14ca0e3c6d5072e2c548d441378ac207f431882cc81b7085c0e2848d0a660ca40e2848d041e0e2c26685350ac207f418687a71aea071c1058219042618546848f6505ea364c7bf84d1026e036c13b8e91145a3b620e3c1c5091a14cc10481c506520a1c584856103fa0e2c26681f70426086469f88b11a9611542f2831707ba16bc66181c6871707141078329050e15840fe82cc850f123429a40ab8ac602aa13fcd071e123cf47e48fb701b20a1a10ec6a510a1073e3779188838f3e947bf8d091f723f1c6d8827b096606442d941c58652071436a8d750d320e5c8d48d2b162a071c10f821d0b5208920e3c329038a1b54405839723522c5410582d71a5635d41ee81991a86328439687930449071613f8bdd0f32083c0e783950dae0e2c0e281c7057e185a0e3c3290e463da436b82d707ce07ec448801d00a6071c22d89e3139a279421b89c884ff073c5ee81c50f3209fc114827f0eba0ca439183e7040618dc0068f5b1e7e28f41a48fcb1eca47a491a885a84ff1d741c5839506520bd45918c170c6e00342518f3f1a123c2c02f90e901b23d9403f906104fe448487e818102fe3a448158ed8964718dc11d475d87160ca43918f690f4e08241098637001a22448f4875c8f33073c1e18bdd0e4616dc309cde10ded08160178c40839f2f7419481c5039e0f74102820f015208ac30943e19e6e12cc79e420586520f7439183e1040a18dc00683291f4a0adc1da82f504260c6c79f902b20363b645b68f648c2b128c33d8fb9096a3f2a0e7c1c50a661ad45ee8dff065206ec2d785bd039e1e6436b820f164618520e7d10f206a1cf400e81ce8f332f740dd87230652259c6f583d504260c6c3cc81489bd72f74391832912ce37fc0e283b507be0d8c31b800d1f4a3dfc7ad8fc71f86342413d80db0f4e013c0c884a900b63d948f4807f215d2f760e2853490ff13341d646039c5638942208e26838b1b6c19481c50cde180a387c107141e19641c2466f8e421c3a19ec11d19290cbe01c8bdc838b37ac19e8329072a14c436881c5065e16441c98e6b0e4219bc15c8f6919de414c5a98d451942145c33d8b7f0e5a090479e8d071f6e0a1c7e4466f838a0ca4368839305ae39ac81786d105ae07ec00e8ef70d561da219ec1c5065221fc73586d10d6237ac42984690cde02a4063833d1ded37ae10c9240970f18bc3764ac59d4e0332557cb871d822e1c8c88dea89ab2abc26a8ac48cff19fc7384def8abe33ba0e7c8bd039e49f26f2c9e10256291a6f1c6d10e3e1bb26e7c71f10b12efe09684d1005e373a166c72310b20b344fe430d8d660c32166c41703d22efc6ba85cf059a373c0fb80c709a21ec2301c2d30c0609726e7cc2d1d020b326a7c55f08de22a2027c04f241528265048f928c631b5c3188e849a7b173c92a4c718ae216847b88c70998b1b443178e84891313fc2ae85cf1c6e12246628d4a998f3adc646c64f020d31ee16a8d3d06b5104e209841b1a952bee6a7849c812f025c07c43d786d60f5a57ad24d09cd2aae32b8af48cdf323423446178ba619bc30b470f9ed216dc67746038da20b5c9208e6b0d6235d430187230ac61c3c37b46038d621c8c2b186f71cd635d40e28aab0dea364c36882d70a5e07b401980ab0c062bec620c01d03f51e763ce8034838b0b541c5836303890cbe2ae832f18812f8e11a883e88d33e14754432f8d52469c815832e815702ec23484e301552bee0a4859b0f2a2bec066470f86c60adc1e0821f01520b32301c70f0c052bee1c98dfc95571aa461688528bfb10242fe48538da2) (ReplayFast.packedGroup 6 0x12a43aa80cf04fe3ce41f7847b10cd09fe7a083891e5e03bc67380f31dda01843aa84571e761b2c13f87bd119109fe1c48f2f01e63bb40c280ef19ce115c79d84a90eaa033c05d865d0cc209fc79a875d102220e426d858108ee14e4909475d8eaa1ec2365ceed00f6115c79d8755002a1ce43ae438980f6018422b8f3b09521d54067827d01c62034401833b031e1b2a001cf371e7a000c79c80e519ce115c79d8f3d0eaa1efc1c48f348f7f12a401e8f5c87131d543df83891a551efe02880e901ca099c21dd17105d10ff631e8f408007039c776818501d23cbc03084571e7612a43aa80cf0006136c83880e308ee3cfc7a0863d1e562de421d90fb07f910ee1f58f3500a2132a1fec75508ae3cec0748f2f01c63d0425480cf09b611dc31c80e71dda06140728ce7017602dc63a843b10be149c2f58e750c7a28f479586f910fa20ec2c0853907fa11d435780310daa053a001c0e71dda039467384571e761d5406787bf00051fde8158ec48f7f03a4797827d04ee12d625a8f408f7b20443d8d11d0ff5000e02d8811101a447400a800300d91ebe673803908ae3cec254875515051e96701834f1e711dce3f388448eab115c79d8a811e6e111c268c2311e7d132e1fb8754896b18f4795445781d603c46c68ce70ee612d47a080f101ea3bb40758d8d01ee3cbc067873b223a1d1c26584d10f32380c3d28ce700b600e479b91f707c2112c28d805504823cfc79584570bce11dc174825501251e9667380390b563cdc8fb844b00aa3cfc27384770126095412b85e705d23caa1a7c1731d8a04341a744cb896a3d0407a8eed01d6363426887990996380a3ccc73b0e8e2c72268c18503063cf44458f3289973cdc39f878d096a3d040788ce700b603d477680eb1b1a03dc79780cf016e134425683e11e7216ac44581d11e663b141db84ca89a31ce403d88611e66222c79e801309a239d23c9c63d1e711d763fd8ce68e6f0d5479544b59e6e12d407b8f2f04fa03c467380eb1b1a00e403d80cf230a03d477686ef82fe0604365cec50d5340ac73a468794be06bc4ea467f8e321b346db8eab0e2119f663386f68c2b18bc30a46718d960de432c8e728c6311bc159441b899a220a128cd65015e173c05a8251083631ba30bc2a9093517462e88e828c2b1b4435889950b9a106c20986af14ce074c43a45f98d9e14ca2d9ca03147d04766c383b317023abc08e458f874e19ea2c2c5651161149627f8d4e879315bc0aa83c88a131cdc3df44cf96263112263c48709ce14bc20f44a581b24312234d20309be283222dcb5109be236a22bc5e7083d0f6e2b8867d0cfd0c462b8831111090f362a69256875f12ec70e43958a362eda1c9c51308490e3e03f8e08843f08a468585ed0bf2342410f8ce6865314e42c841e383da477c035408783da01ac1c781ed071a006c01491df025a078c8e5838d071e0e4c1cb808683c7020c042839706521fdc22d88fb0c9623fa043c0bf0112021c64381e2871f0ca40f6806b010e00a404480bd02924284323438d85aa38641c5c1ed00d509e62e781f90d660d9c414824f1cde055c13c8d5505b6379c782838d142619c43d08dec86d31b3c5c343598f6a360a1a9cdd3050d0cc61988bcb0c962f22198cbcb03e2193c57b432f8fca1ef43e789b6863f3b24036431d9aca3a0a18dc6af03b204646ae431780c2020425690fc83431b3438c8d6b03423352186cd031a0e14ec668415382a6110c2288cdc85d307540f681fa859b0d9c38e815885773c14355815685670e2440490e2850f0d9c35988290b9e2be412781f90662355416d829d1e0a284c1ac87a1071d09fe241902702b9098605c80b7075106860d087ae848303545bc421b894a11e485842098882115a0fec3531fbd004e86a87f30a4e12cc00985be83eb00f40368bd901b23bd20edc50903b1071e0cb819919a907169358a6c83733354449858b17d505f62d787a515d9054e789844b19b5052e22984471a19051638f8daa8253007409441379b4611d207ccc8f155e112427b40db9b52324c2248dac8153389c65284451c4901be5258a99086a29da003c0a9000e14d438c8386800f02a4003806f0daa014c07c406f815214d48128231000e305403581c30a6a214c29886d51a56036c28e806f0b1e04dc26788a902ce395c460845a826f2f8c12c8d4b1b720c8206dc5650a2e0da2037c5350e32001c42986b10a621b5416b8c1500d6147403780db092a330a06dc05117c600d40c6814506de09a45fe406f8a62001c29a88530a3a1b5438c8c1517e201ac0e18d2b08b601bc27384cf1332161425589df0586171c4ec89db15de275a037cc150daa1c645f8845b10a6147416b806b08ee2f8c12c8d4b006a0c740a2818d06de095409b80db04ca165442b806f0c8a2fac067815302fa052c6498cf3007e131a0a5cc371b2e35f46cf814b1ad905f66738f3d1d8a0924776415385ea380c7098e17000a0cbc652413784c20aec1598beb1d4e191207cc235025a352c34340a9815214d4368800700d603e482e8047046a356a07cc5350da203e437782310dd903e629a853110a604dc2c881c304061b44285851d009640d405b84691f2e0b543b480fb099e11dc07c40a980d6001c29a88530da214c409b80a9046a054c19982e90d0d054e36882d71b4904de368881f0aba))) (q (q (ReplayFast.packedGroup 6 0x3bb42cf80e5019e39d41f9878b223a0ab2005c0030eaa115c79d80cf059e3bb4184800b1e6a03bc67381f5007a1ce439d873f0ee21d1c3c682631d8a00dc2b691fb036636342ce80e9180e3cbc29c83b702b63ccc0828240806f00dc6c6800b04fe3cd2131c00b1e6a1d5422b82cf01de339c0fa87390fce000c79d80b7023205a446282fa806f002c79a875508ae0b3c0778ce703ea1ce43f38eed00063cec05b8173006e3b1479c811902d214e413140ef859e3bb400180b701ca3634077817302ee3b147018e6d0363011c89240ef80163cd422b8f3b01ca363424180ef1e5e000c1678eed06121d542b687450e9e1dc440b88791e8206c445a83030ed639d45fa8ec48363115c79d80e51b1a002c79a856d0e961e340778f2f00060b3c7768309019e3ccc1db81b080170b3c776800b19ce012c0728d8d069e1d544e8434f800602dc0b981771d8a380c2e4851b18a50c260c181811e66090645a8e74806f05dc01b41a9914e3b12005c2cf1dda0c2473a818100d2016c00184571e76033c79b84a7035203a47978241223a2de479581e1069e020403e8f391d8a0464005434f800601a41678eed1e6e06a40748f2f00b60c2473a818108ae3cec25380cf048244745bc8f2b0d5a0d3c79980231e82390c08c9146869f01a41678eed1e6e06a40748f2f08ae3cec253805b10c21ce41564309800604548bc42cf86123cd405980bb0172351c79780b71a8a36340768ce700061a9c356875508ae3cec63a82cf08ee11ec79c83f7079a3b141a7886b02ea380c0878758869f000c05c80b304aa095c79581d700ae0b6c12942cf8eaa1fec39d87470072000c35386ad019e02e40598c751d5a024412a825705de3cac76281d700ae32b4129817505b610541678cbb1c050c2605980bb017202dc6a28d8d01da339c00186a70d5a1d5422b8f3b019e31d424183091d8a100c756817504aa380c08780530eb232b41f485dd24910c2605b80b9017635146c684571e76120c0598d471e5e03b467382ef10ba1d143f385af180e074417dc53905f50bbe00186ab0d4e1ab405c8c7504aa095c17742fb84c63ce2177cbc51e550ab667382418eaa463209ac1ed0269019670181ed021e0e52020c457090a3cea01bc34f1c05002601b8ec48007000c79b82ad1b1a00240328f3508ae3cec0778f2f0eaa01047a08685148d010603084571e76129c24182411e6601043b5424181da3bb40778f2f00f61d5422b8f3b019e09ec0c191690d161342020c04108ae3cec24183eb0eaa14e41208ec50a9a3ce413188070fde0a2e68f840e8483115c79d848301da3bb43aa80cf02e60a2c21c80fb01fe142c7018047025d019600480ef1e5e1d5422b8f3b1a56179c0328f3e80130ab46c684571e763cdc25380030eaa02ec05c80b319ce06a47768d471e5e002412082fb05de3cd217dc4571e76129c3aa80cf07d61fec01c873b0e861fb440b840f0c961372177c5e71a5500261568ce71b1a1d543d88003055a115c79d80b3017602e479b81a91dda351c797875510220024071c4d7148d002623b82ad1b1a115c79d800308f63ce42a48f37094e1d5405c8c7520e2038c79f8f410c7218f430086af0e0e00220d4cd8d19ce00e422b8f3b094e1d54067875d0e921e2c403881105de3cd417d84db061211dc23d8ec503523ce217dc4571e7616746038539090a033c05b88b9012221943d242ef894e120c3d1864f09b90ab63aa80e501ce339c776918d0e720ab43aa8a46855b1fcc00180e501ce09fc79a8eed01d23cbc67384571e763cdc25380610eaa31d4342868b1e823cfc1568f3305de17ac30091ab0a263d5c79c42ad86e20edc43083dd12a509fe0738eed01d23cbc0728ce708ae3cec79b84a700c21d54067803d1a1e01b42f587390e8644743f3881704fe1a147a082ef1e66060c8b088450f263caa13fc4571e76039c77680e91e5e129c0308755019e3a4c2708f390b3a0744762807d02fe008c5bc84b480cb1a2c52340038006019479b42418eaa115c79d80cf1e7e1fec345903c80cb02dc05c80bb08ae3cec79e859f1dda35146c680ed19ce00e40798f2f0eaa09fc79c806509ae09047a0827d055a3cec2418f351e5e095412b8f2b00ae10ea032c27f1e7202dc05c80bb08ae3cec2cf8eed1a8a363403d80ed19ce016c0798f2f09521d5417d82571e5618f47a0827d0d0a01944dc85730cd2205217dc0b7017202ec22b8f3b0b3e3bb46a28d8d01da339c3aa8eac84ff115c79d859f1dda02dc05c80bb1a8a36340768ce709520fbc22b8f3b08f61d5423082438f62201a001cf3d1e6e000c6c682fb1dda03b412187af1e71090e0768ce7007209fc22b8f3b09521d5461f824181e63cbc0768ce700f6018422b8f3b09521d5406780b7090618f479a8f2b04ee0904880917d22e648340c58e7522223b12120c25704ee018412181cb1aba1ec4120818b031e3b140898e7485f701ec03084571e7612a43aa80cf030a0bec2e0801521fa20343ae84db19ce11dc23d848301de3ce479a8f2f00961a2c2658f3e85f709fc22b8f3b09521d541c48ce701de3cbc13d82771e663cac3308811101e43ec402863d1e720fbc23d922d05f6117c2938ec50a7239d41aa816e8cc31d5422b8f3b019e136c23d87928713115c79d84a90eaa033c3ae8811090a136a13fc4571e76) (ReplayFast.packedGroup 6 0x16c01b8d8d000205740058e75117a05cc0ca814d003a3b1403e81490316062479e8f33097e08cc1d288ce8293129c06b8f350112000487e8275019a13047a0838f0cba09f479582091e5e03ee23b91488017129c00580d71e6a050c6738bd90e72435488e80dd00b600042df8f3d0b5e07441198ec504ea01f40c390fc801700f470180fb01fa002a0a1c03701a3080c6c64037800200f470180d11d8a05d401b801481a301ec06b8f35007a380c0b98e7501fa050c79e818f0292354413a8f3707c216fc293876f1fba1ff406880d518e6339c7978443046e3cfa0a4c1731cea050c79e803d1c0603f406b8f351e763cdc22084a701cb16fc293876f0ffa31ca06bc03d1c0603946c68f3702923cec00a80d702ee05d47768ec50e7a339c540831f0e7205cc73a801302863cf20b9c113117903960288001131d029e01e8e03032a066c0d48eec802b00546738f3b007a380c01f8a81014d0056072801481c7134c071409180ba00f4701803f0002024486c8e3904ea387479940159e763cd400a816788823cda00acf3b1e6a00f4701803f1e6e15b43a487ef090600541f58bd2802b129c24184410029029e24280a68293121c097413b807a380c2628e75030204d409d84771172125c3a287e7197a219479b413b9cea04d473a8f37244246ca09ac03d1c0633b43b3874708fe22e2082c03d1c06000424581051b1a1d2c06981770f1a043c277412f89720004275410f8b3a16ac0d981851e79041601e8e0308ee122c077c8b91b1903a629c8594811f149c3544065807a380c0d18199033e39d47768ec502e20fca02acbd92336086a020c1ed025900f600080410272339c2ce8f37007a3cec54084a701ba019479a851b00aa11dc26d808f102101560328f3501ba01042ce80011b8244dc6c683f70ff63ce43a1847b20ed00f601e8f350fa2363428d8055008216ac79e85bd1dda16d409d8dc9025e121c76281111e7205cc29d89d8807b01042de8eed0b563cf40c280010272339c06c83e11e6e01842ce8445007a01b439c873f223a004c3c68e750a46042c3cb81490f5a22cc72c8f3321fa0dec5254065808216740328bd9233642c2072c00100b1029e3fd80d107e902560708c0080470004011827b1e823504799408fa0d6339a032c00108ee120c1468d8c809b0b143999084808314c40268f3b00ca013479d851b1e6a023c28580010272339c01e804117b1023e000844f0272339a032c51b09023cd2026c4e708ee3acc776850b1cb6146c6738f3523ee036401e806d00831cec3f6840d1e6d00e60f6806b029900de2de828f0381005606b8e7f0121002e45e8e7480130004882400383da04c2000c0011b1a0394673805b01d23cbc0058f3d009a3bb40c284571e76167c01b84a900061d5406780b7002a3cac0048255231a0aac39c873f0e863ccc3c6881703fa06dc4648ec5054a0cea00ac05b030a12a45bc911d231900260008d8d01ca339c02d80e91e5e002c79e804d1dda061422b8f3b0b3e12a400186ab0d4e1ab406780b918ea07841298bc506a23b14799807d076e2e12000c00b1e7a013477684571e76167c2548755019e01ec02084db101e203440987470f1a00240da8091000200e400a8ce704523cbc150809480130194701804d1dda00dc05b81730011019622b8f3b00163cf40268eed0b3e12a43aa80cf007e05dc0fa8f3500ca3c540484065806e115c79d80bb08ee11ec9098f38809b002c79e8003017602dc05c8d4501e63634797804d1c0601943ba808f04aa095c1778f2b1d8a062c0f0825302ea03fc8c0408f80ca1d2405b80b9017635146c680ed19ce00e401b84571e76033c3d18b8d01263cd479c84772425019605b80b9017635146c680ed0eba339a026c03700163cf414a8ec50316000c0eb80b7017202ec6a28d8d00f603b4673803901e63cbc22b8f3b00163cf425487550ff63c5c39d827b04fa09dc3a38f331e823cac1a882530c7a09545c68f38806f14e401b80651d8a01346c681751c06014c0018539006e0194762804d1b1a05d4701810f00160bdc09a404d8016000c356853900ca0bdc2ac8ec5006e02cc0738eed02e2380c087804d1df611cc168406588ae3cec0058f3d0952000c05b81190606059c799835703223cac0328d8d01ca03a40738ce71e5e3bb443e859f076e1e342914065800600dc08c80b702ce0d5c795807f06063ccc142800b1e7a06440328ce701da3bb40bb81b11c05019622b8f3b00163cf42548755007249da01bc4571e76002c79e80030eaa033c01b8d8d00f6019477680ed01e6339c797805b007203bc0828e7504fe08fc76282ef04c6023c79980a70e8909fe3d8877484c70c0c0014105822a22f2077c00b1e7a000c0c5818f03223b1473a8f3306263e32032c0371b1a115c79d800b1e7a12a40018755019e02dc2cf8185020a3ccc0778e7503ea3cd4131857d10724384676806484c7002c8db42418a4e3cda0fac4831e2a15b2082c00b1e7a061422b8f3b0b3e00dc6c680cf0366002c79e818508ae3cec2cf807b09521d5406787870f2220d440b858109b61bec23d8f411e7218f4142880300c23cda01bc4571e76002c79e84a90006033c05b80e501d2039c6738f2f1dda016c01b80ef1e660edc13d81b50f0e0cec3fb40ef822a0c4c0a7403788ae3cec0058f3d01ce)) (q (ReplayFast.packedGroup 6 0x339c01d8023006e00549164037807a380c0098e7501fa002c79c8f3707de12b454080651e7a16fc018d2150ecd008e0188ce7002639d479b80091dda149c79e8023201e2a02011c03d1c0600ec0058f391e6e0fbc25680231e76037401b806c80473cdc0048eed00163ce475880230a72124c43282431b1900c601e8e0319ce00ec0098e7501fa002c79c8f37095a00247768f3523ee039479e80311e763ac429c8865100e4474038403180163ce45ec87730e71008e0048eed0b5e000472840158ff21ff4826874301463f6a009c0131e7611dc00484c91dd9004e23b800b1e720024776847b08f236343b68f348013000400980151b1a010c79a800908ee3702004c013002a3634004805b0061002601180131e7603840058f39095e06140408045001243f2022c0450013004c00a8d8d0012080c5404009a23a004c79d80e1007a380c0048fcd19cd011600980151b1a010c79a805100463cec2cf80e1030a002c79c80010f1620440db9039054a02641368f2e8087004c00a8d8d00463cec2cf800b1e7201540184013808a3cd40058f39007a380c0098d8d08fa22e43a3808f1e6d004e0228f370026080c8fb4013802600f470180451e6a010c011818500163ce40418317223a01b4093408f8026002c79c8023095e0614040806122e6020e06980d900623632009c12700d201148fb80451e6a008c79b803d1c06010c052806d0e7209d40058f39095e000468780130bd639d4041808f097a163c695408f9e821974523408380163ce40cd9237014d01160478e75007a380c011824119da43843c58083008a02941f9859d00163ce409a8d8d0926139a022c023011e39d4120803d1c0603f40058f39095e06140408fdd01a603646c68ce7008a124c452408f80163ce401184af030a020401e8e032052339c01d80d9011e3b140cd80910a7205bc8c28085000209d406684bd1e820a2414187371e65024679b902919ce036401e8e030106002c79c8b690e721cfc3f3878d10ca043c23b84e6811f339c01e8e0300163ce41248022810700f470181770fa23632011c023010600540688a8081073cf4032c0010e5d008e79e803d1c060004032808f19ce00ec06c806d0e761d1c01184bb0b5613a423b849301dd008e01e8e031e7a023c673803b01b201b43a188170e721dc486a911d00ca002c79c8f37095a01840408f3b002a363402880831cea03f40c0813d1006008c0cf81a51d8a3ccc1be814681073cf403280151b1a01440418f3b06623cdc0058f39095a0fbc01e8e03011e339c01d80d900da1ce43f9843d0d921d0c40b911d00c202040008c750346008c0bf830903063b1479981131f1a350418c8f4107f617cc01a81cb0e4a0404081875109f5008e041800b1e7212b41f787f3087a01840408001100609d401180cd1e5e130c7a0838f0cba3cac07d84dc802b00f470181770029023e000805900cb002c79c8f3707de12b479a808f087a025404e806501b2037c79785a9043d019604e84bb00163ce479b84ad07de3cd404a80650f121d9c01e8e0300c2020400086ef22e609d40608e7501fa04f40488083019a0ebc0cf8f331d8a0ddc88d40918002027425d803d1c063cd4021800b1e723cdc25683ef012a019439d806d19ce018404086ef22e609d40608e7509d211dc6c68177027623b404840c1834620aa04ec00b1e723cdc2568f351e7611e401e8e030086002c79c8d2b0bba2ba204acf3500163ce479b84ad007a380c2ce85ab1e76038423c805509b6339c407874711720342047c00b1e723cdc1f784ad0fea43ec40880650b3a16ac79d80e108f2136a032c7ed007a380c021800b1e7200040328f3b097613a423b828a80cb1fb423c828a806f030439c40219c661642005c0211b1a002c776803d1c0605dc00a84b9020a04ba018c20319cd008679b803d1c06002c77680651d8a05fc03e8037006200842458f3b08ee035c79a80890002023c13a80cd034a050c799408f8882129c1f5806101c2010c40191690fd62f4a032c0310002022401b819f019a15344628ae1003a02640af83a30b3500de010848b1e76035c79a8441094e002c77680e108ee00f47018f3d029206142cf81b309b605c44088ec521f6023c18a40318042122c79d80d71e6a1104253800b1dda038423b803d1c0612fc2338f3d029206142cf81b309b605c44068ec50026324473a402180163bb406b8f35007a380c000812f1e76038401080c9094612fc2608f371e7a05247a08441030a167c0d9817107b2026c7628ce7003a2f64687809502d21ce44648539106a19642c040219e6e00841ec8ce6804304bc79d84a701ae3cd41f58061006e05742b4800b1dda038401e8e03008611745ec8d0f0e721fcc3b883150d9200842ce81d11d8a01f407f817f02e221b40ad81470e4a402c27c82c70b9641e2010c12f1e76035c79a8bd90e7e1e34253806102ba002c77680e1011200f4701800100ca033413a81671d8a07442a683cd0b5a166c018802107fe2fac5eb8e6f0139059e03e817f02e212920aec00b1dda04bc79d80e101ae3cd479e84a90b3e0f64673844f012a109a0a4c0d71e6a1e2c88e8bd9024f0024673403781ae059c79a400b800200dc6c6800b0972122c093414385120ff4142400b9e763cdc06b8f350286339c5ec8743102e1ce43f9911d01ba) (q (ReplayFast.packedGroup 6 0x168432b88430f6a1f24416920902ba005c0af85cf1a7a190c77c8c810b2208f45b38b371c9e0cac8a281751f82487c6d7415f905a1ed454b83391a7a2ce45b5913f228a1b5c5ed8bff023e00420aec65702ba34f45d4415d8cae34f46408ba6815b0f6c2b886c50df244f4443888d0f6a1f241e4884721161c342d184d9015a05740f68b1a82bb0ce400b8b25163e37bc31840ada40e05c48a2400b815a319400540ad815a31945af40ad82ba39ac056400b815a05740af8b9909b2002c188415f9cd60572056c15f07b625f419c85710b3a0574056870d0b420dfc1ba884316c22e7c3da882d0dae005c9048b2d17de44fc2448be882bf0f6c324415d825e059c0ae83390ae21b143e284d9023a1c344bb8a970b420dfc1ba884316ba2e743da864b0da2005c5f98b29091244fc5f3415d82ce057c0ae4167956e0474554415f8ae20554904853f105a196442190a9177905765f6811d1775056e13890d682af07b419b41538d22052e26686de8293101409d41438286289c514864f03e227aa0a3d0751b65050e3258a28827f0cb409ec1ed000d04ee0978a46826b09e41668352825f34ac0f889ee824f0dfc766411d89b231c208bc5cf219d035e0a980d68227477c018411187f20e4a087c5f70931004670f8010820b06740fe41038fae2b82080c5cf184903fe3518ba481f70b5401882b081e718d40f4832d0da21acc2e791df03e23bfc7fc8cc5185a0acc1fb879c81df133437140eb899a452a070c36b1ae1037619583d681a305547088f42811f023c59e40c185861aba047c08f0c9607c459d408f95aa193c59e4063838616f40d540458dd638aa008c5651d3d002e32b8c8080071c6c2c38c590b0e037466a80630ab61b3487b800b0e3603840018011008a0d2c1968304808b01cc06e401181ba156c358871b0dee018c06e855b0b0e002c87b8c9d19aa038400190250d621b3461a871b06960c145f282190641000e06880dd0b0e018c87b80450ab6155400191c718aa335407080cd01d649840788d4d193a004429780c10962023c31a84c71a561fc40958e4a811f023c718836481cf039c5588ac681cf187c3118ac88183156c06e858700c643dc93085070d5a335407086cd00161c6c18280c117a103860ce8d2d14910376001858701ba1b5464e85330d6a13fc17b87d90636304a06ec0dd24be034206ec00300c643dc2c380dd0c6e14cc58487d91826121c5f040dd80c643dc001858701ba02dc29987d900ce304a06ec1ed00160cdc068806321ee01148e3801101ba41fc06640dd8cea0342051c69d1b8902360468ac2811716042bf8431096e400a022c5870ab612e425e8d388007161c03190f70ab60444045804500062b7c17b4045808a13fc0014045993a2f9402286b10d9a1aba022c71b0ab6161c0228111072a028c29940d18b0e002c64e871b1d4231f438a86a524c23e1c321406380c61b540688c890a65034603186d50b7a3a842c3871b1ac239648e3855b0d6214bc64e8beb011603b45f2879f0d5e141c0608e311ea608e2060c6eb04321da2039c55b1951018e03180730b0e1c6c38a852b0d4a49840c991c717d501ce031858719aa07b4039800b01ea03b419b81e680c701cc031800b0182039c130808b09620972031c00b01e60c8c03140c1832e002c0df406381e6161c38d855b0a561c5435282910aa2130403140738d66002c2c3871b0ab601cc2aa855103261a943898305069630a2039c4730ab61acc38d86f703e2002c0f691c70b0e156c18e836e80c7471c2c38b8100c63994930400ba38e161c38d80c1001606ec6a981bd179e0332005c5870e36316406880730b0e1e5400580dd0a66322435c80e081cb18843128a4681c303845a280e5099e188c54d40e58c5a189454a40e1802e02744fe81cd15d5037639385870ab601cc06880b70f3e43dc00b8795193a03ac0788be50e3634ac06e81310a66024420f86b10d5e153c3f8812b13ae27542fe89de81bb161c32f40d18116030427590f68183161c039855b0192030487b84b90f3d030638d80c90176032c2c380730ab61e7c2608a450e2a1a6c1e7400b8b0e01cc38d855b018203442a884710ab6161c38d8073018203442a891c706d61bdc34d8713001631f419f8d530c7a0af44d690f681af3c8478c844519c90346352850717be1c4a060c71b0ab6498434f9054814f07b404e40a58e3a48ba051c4ff0aa6304c72f8ce8813b282c6e88a070c9e07c44f340998c7e0da204ac38d09bd02463668532811f13fc79340838b660e1421a8a0480e32df4717406d880a315a032c36f073a0d8202dc6a1069a1bda02ac6f30d420d7a022c6b72461010e0de81bb0cf20fb4066403d832e2f1c65080c4806f27e40a58fd508963442018c5cf02ae07ac0fc8df908e600d2014cbf714e23762011c64b03da281c3258a6105c2480c40c4013980a004c582864b03e2300a00ac1971941004e3278c048017161c63e829d0a55002600092351d7100060048eed0016065401e8001117a00a408b811500720472005cf3700123bb40008e750016149c1f28f3c8017004c0058f391e6e0fbc256803100163ce479b8e750026008c1f784ad087e005401e8e0301fa00042df813f1b023cf47628f33010a350478784d08047002c79c83ef095a48aa00ace751e6e002c79c803d1c06) (ReplayFast.packedGroup 6 0x1be446e80790c9a192c0ae88290762252449785cf0c2a152a0aec943022625ca039c8dd0d62003c03e807b00e623ac4ae871f0ab63afc0d68941123a21343e687831d1614bc4ab407391ba05741b38829022601cc4b88651135505760a1807d00fe3d0c0cb819b118e01f403f8f430f9e223c7b688d10ba623740d288f30d8a057453c41a580fa01fc7a187cd0f06237403d8e8b0a5e22ea0cdc07d00fe3d0c3e7888f1eda234446e817f0e3e156c0d689230d8a193453c8aab123d065e3e6878311ba065c0cd89290c1e26ba0cdc8dd00fa01ec47e89af1d1614bc4c44199801e01f403f88e91e8623aa0a2c8dd001e25044aa895d109a051448e41978e3e26ba0cac52d11a1064e4828655126506464df865112fd062e0b9896082fb07b448e41738c9a25520b0c07d00fe44540b0895b13523d0c4a34161a22a41ec03e808100fe3b6c2a18ed512a104be328864b12f1043e4c8864b132d0376097890281b7241c327894a801f036c007852f1176005c44e80550f0241d440e809d0242312202ac07d00f63a2c04e400f82fa240406d872300f601fc1b585f7131603743e6800f129e043c127816118521adc02a8c5f1256059477d812118c505864bd890100fa020403d89a71c2a20cc3c28e8b125636642e786511375003e1b580db0e4601f403d807f067221341a1834512560dc416486b7127e2e24193800f1c1e0f7c8a8825f1ad1037648080db0e4601f4040807b0f0620c47458e1512561dec4d340db81b6231c46e807d118622fc09d84f90ad6459c4178827212e064206dc0db02e603740f6889d06c61c846d08b830abe02740b0896b0caa194448681131309058603e807b02423a2c3c0881d0a22052445b40dd83da062c06e8160832339ac46841618c9e19344838def128503760c58161013a01f403d884d0f9a1e0c74580dc82c3062c3268191116e157467784ff08de1494774921102c22c020c8c18b12d6192c6f786310c9e244a06ec64f0c9a03720c5c079138a26bc4a5818b071624f20c5c07d00fe0b241bf83470f9e223c89e89968147234403d807f014606446c58d8f0c7a17b46ca40a391a2062c03d807f1b3a18f4051419180f617bc2f88dbf0c7a2d2a0c5c08100f6196c6c84173920205cc0f6892a82e705cc0bec9150c9e270a0b9c17d02e6262a0bec07d00f63a2c3be9115109a253c414897b0ca2044c4dd4173938619344bd882907e2105c32589ba81b701f403d81ed01b624ac0b9894f109a1f343c189011d1605ec4c5811f182605f435a855d20ae24520bec6531376195420b897a82e71c740f6836313362404495807d00f62e0c68d898a81b707b406d8173120637bc48f864d125105ce0f6812f8c9e24a206dc0db0d9a194c77188ca81bb23bc6f788e281b7036c4718def11de193447e40db81b6157467788a081b701f403d80dd02f6036c3c040dd824224346f7896b0c9a262206dc81d20ea01e484282e50d2e143c49a80dd1219033e1278cc905761d94322408b9c6a2392031c09d228a050a030cd8512e900de887851c802b47ac00a81ce804f02e48bd40258c9a19445b9401d825e2a52000c36b038614bc0f88025000200742cb836b038616741d98d8704aa1bd431b818b207e09a46a2802702e50096000801d0b2e0dac6c3836722ea099488384290c8e34ac31b85d9035607bc211401d86d6361c1d9800104ca2702000c1f100020dac0e1819300c2018c00e81571a5616f4112401d83260184237801d004a0004044803680c7443c0768259206900de378836b0766361c33d806322861bd40d68be306ce3ddc0e1859d04ca441c0f78ef71a961714875819522da3abc6a6927d019e1004695800d06d60d9c37886f5035a07cc50480370df6036c294808b0dba29d2045c87110de213c2ef89bd01162e4c65f8b4281b7081c420406386d60ecc35182651ded0186378836b1b0e070c1b386f5035a01842d7817d05ee058432f401d83260094000836b0de2070c2ce83b31b0e1bd40d68255000634ac030801d04ca009a030d21308ea08d493e40278df21a8c36a86431ee6055c7658707001a3ee47d28f651f8e3a44030828100fe12cc0c885270b0620dc41d91010eae09140678b81048d007637886f5035a2f8c1b581c3000602241d983670d6a2fc406d801d0332065c0138d4d0752018c11282d90a360c2c19e41998de2478a0c9c5010a06036e0448332812716f4818402584d60004306802506d60ecc1b38f770ba602240e180db01261404281833281b742040ab91070475024e35a820f03ba055c695801d0b7a40dc0c940258ba60994321400186d6070c12a910b04d60994883822f0b7a2dfc695872d01b6015c28d83f708463e2c23b803f01261d243a2911d224e08640008aa51ebe33cc0128f628327116c619418b86d647b20c4c61b0c3e291a045cd2b006e07cc5048191096e0a2437d808b137e45320c3c6d506ce39a41d0853d1ac2067c67b8710830707b4505417f83da023a0bac22f1dfd05ce38d858b147632e20b8c1c721e905be0e3927482cf271c4f681af13ed057e3438a2e823b015c65640ada2762892005c64d023a02b42e9800b1a561364188815d8cae2942056c0ad001604be3258a8c823b002c1ed8a20815b002c08e8d2a8017002c056837506fe0f6c2b886f90b3a04bc26c811d0622))))) (q (q (q (ReplayFast.packedGroup 6 0x1ed403e8081196a0b8a07dc073002620b43bf807d010201ec70a80fb028a049c0f680b51d1623d20a2c07d0efe01ec0f68135923e3a2c4774127905207b40a38dd1124d03ee040807d105a385400987c9015e07b42ee891f12de21340ae40af83d607e40f685cf0d6601e409a810f02e611ac1268505015e104c76e8b6e802703ec009864f03da01f43bf807b024e24a207dc90d0c9e2622009c01300fa1dfc03d814480e7194403980fb00fa1dfc03d865503da0514481418783da065207dc4770f6a1dfc07d81ed032e36cc0c34197905a1f24014807900fe249c48c80b5202200c448d40fb88ee065c0f680c1905a1f24014807900fa01fc49380b50d66173c0fc81eb01f6141448d8f43125a0d1436a80c0832f01cc03e84770f921dfc03d884d1d16193447c807901f6252a039c4770f921ed403c89850caa24340f689211b66213449a80fb128900a600580730dc2002c01486c10d761af44688197033207b4651892c833307b448c419780161afc3608937032e00a400586bd11a21aec1c68ca312a1065e03e807f18d1062e327890482fb020403d807f1b8618f46ce4073805221c43e4807302fa062a0a3c7c90efe01f403d884d028d05ee0bd893a832b21a4493410f905a1f2403e8081016a0654426810e832b20b43e48945109a02d20c5c00b136a02544a5884d030505f60f688710f6a078c0be418780fa01ec4738e8b126905f64948db31279049e74588fc821f38544a340b580fa0204087407390e200a403980b5024e07b416681738f9201f403f81731232311c48d41278016137c093817d1275058637f8c6102c105f643887b503da05ee6d9892682c3195c6bd88d0824f02d4437901d00f207b40b0865702f624644968127123604d4326891e82f702d443881730f6a01e409a80311cee0ac20b9c7c9109a1ed46d9892e82c3173c05a88710f9205cc43887c9109a1dfc03e807b0c9a0584745817b023e39bc0bcc943002225120b9c1ed00fa01fc48c892d15f238a448d416195f223a20a3ce8b11d102d600584df0c9e244c05a8904828b3a2c47140b590e220b43da807d010202d44878e15121a193448581450e3a1c8c48b8edb122105162b28f251b66240a05ac86f203a02d4326890a816b173c359800b1a7a157c05a8657052e438c62d871d04a23b8448b410f9242385449240738052192c03940d182621ad412d407390e2078c3e481ed124e21341c6894880532584068807312c2002c0a2886f203a043c4b1802918720dc443f8c61032900a60a288710f9200a2087c14510e21f2403981ed1ba6043a0a2c00b01de01ce0be896100e60346327890880e70b84498896100f201544af81470f96043c143817280ab137c005402983da043a009c1ed1205002e009800b1141004e32788d6801f1f1c8b1400b91ba0204005801303da1c6402a800f11ea23dc47288f3201a20bc41990750f9e213447481871b66239a007c01311ba00a402a871903da002c007807301a226844ad8e350efa4454426894706ce06344b7864d1349034600788af0026015446e88c700fa020471a81af0efa1e0c83d87e31dca1502039c07d010201ec492891d011e248c0d784f902f1015646e852f005301f404080290f021df483a907b222a015470a854309f2260202ac8dd002607b400588f5124a260c4268121128e42141b38939065a1872014c1ed113a015445d401391c2004c46381f10016230c014801300e60344328899081a3003c0cd807d010213e403f80d11e1a14fc1b886571bb2050a087c91d109a2502039c8dd001e01f4040807312aa16e41b3814512b21f34418854480e701f403f807310661f3c7a1810f06ce050a087c8dd0b7222da039c07d010215140874029802623dc0b0883100e600a20b0c00b02c223d2014c8e7002623dc00788eb001623743e6888d0332327c1b3824f0cae16e40144073801623d40b0883100e5058603e80810a8a23ca039c8dd0e3e002c47a86b100fa02043e6819906ce0b5475f85b90ac223bc15888f10a1a23e2009c89d001e002c03e808100f6004c4d48963035e05e427c899e8027002c0f6807d0102003c0398e350efa41ec76d892502c21e0483a800b00f2004c13c89a50c96268a009c07912de19444d18db301f624e2005c00b002606a400988dd001e07b400188e5123a062c047401380262374007807d00f622740cb81b30e3206c44a083671706255c7458121142106c644e81b111ba06cc0c5ce35035e1e143c1884b0fc60eec1b8818a836306c40d9c00b11c1065e009800b032e25444e2864d105225fa0cbc0131156237438c86b106ce3afc2af81971266193449e41979cd2151c6b04013913a002c46e8197002606c429789b08363000c4634013832e01f403d81b103da000c0478d57002506c6005807d00f626340d887cd0f063a2c0d441b1801621340d44197801601cc46e807d00fe38d43be9115109a0d0c1b88196835b07b44904197832e06a60f6892c832f38d43c2884b03172b6c66a4073801e22ba005c00f00e6065c4758961031620a44a0800b12b1062e0cb800f0315066e328895e832f01cc03e807f113a38d43be91151e86065c0cd89790ca2252c08989b4834b194449d419b832e01f403f8073113a38d43be91151e8620a44a5419780fa01fc039889d1c6a1df488a8f43203a) (ReplayFast.packedGroup 6 0x16bc03c40358026013c0fb81e924361b540dd814d0d46043c0f68421026217a401a822f0456118a01ac8a302d6437c01a404f8026486c05280ff009e024a089c64f13d1029638e921b0026182c70686a3014a04bc2f4822f022504be00980ff882e0242052c5630e3a0e641cd870b1a91026e1188efe80c308ac77f40438e26130c388402381fe1c52009c71d04460dac0ac81ed0446010c38e836b031a004c34c84df014a1b6c00680231592282c3478c088087004c34c809a8027088c009880b0135004e11182b90446004c1b591b10086403c25e80f516a60a4c44c40438446202c1118013014a1b6c00680430ce604bc38e836b031a01845718536825f1c741b5818d03da02e406381c108d204c42b1867c80c334ac0f68709078e31fc6fd82eb1c8d004e11180130572088c1b5871d07c60e5c04d40138ce6088c03080130e3a0dac0978135056a03341f3822d012d04d68c18e1a80c31c74111836b07362002009c71d04460dac09784bd00c2004c2c5839b14920a4c389412f8522358a030c4bd12d2088c009880b09be353403040138446029436d800d06d6043c38e81ed16ae46c41f1801306e2137c5b881350dbe426c097412789be2a3a009d1a9072e1c7400983e2814b1834021c5b10da6010c1cb8cf92351010e021921a8137137c030c1ed024d010e26f81ed0b62043c0528061045e36d41028da702da228c0218d29185d01861b583ed0e3a08bc0f78f6908662bf404d917501120abc03040a592d21b6c2d8856307da010c0a08cb90a662d8c35a80a520ae2d520a0c3ed0cf21b4c2728d4d0b16226209acb17166a2a8458c82c902aa44ca097d13b1ab22d3a096c4df024f0e0c6ac8025804a2d6a089c22b07b9043e36d80030a6904367228cab08a6392205ec0bd017e1662056c0ad011d03ee07d8c1d03e22c1a085c32d0a5e001a07dc64b184503ae0758acd03e22e82075cba30c9e2bc206ecad701b7193c505400b80164312067c00b05f1030600581fe816b002c0a040af80164832051c00b1fb9027e005875a8117002c8564067947a027c25e8067145502065868bb480ff06740cf8cd480fb1bac396407b8c9629fa03cc3a70e2901ce0f889f480d71e645b440659ab22b6202ac6c7189d00c689d814280532a7c54d81f11441004e5e38d428023158c2d585bb0a5e004c27185bd0d66139444a841702b6127c0f881170432178c5dc80531c3e1acc12d812d021a042c014863d002201ac032401180221b62014c64306921c5475240138d660bc437b401197d63b2c0d3400b8016004443880ef002221c400590190026015449d81f10315004e49e801110e24064005401183da004c005807b005200c405187b500fe01cc03c8919126600440d240798f6a00c403f80730052028c009800b0d8236cc36f861909be249c2e78113214e288a039c9211b6624d2014c07d00fe028c3da8029076a002c03c828700e501fe05180130f6a002c6e980eb0296404c496407d8026002c03dc07f02e500c6051850b00f602bc018407b80f6020403e882d1c2a142c05187b5021e02d46e98db3127100c601880c10062004c3da800b011601fe03f814a806301ec05187b500f2374c018808a80f7028c3bf807900fa01ec06780db01ba00c407d8651124e3a2c47c40fb80fa01ec09a40dd81b61f2406e81950ca2247c426894281bb07c405140c18bba142c0518147018205ca06dc50b014602be0578126819f020403e882d1c2a142c00987b5001602d44d48db301d624e2051c0130f6a002c0f680a30c9e405449440a380261ed400589031b660b8c0a9890480ff1f243da807d00fe1a441a282e31235022e005807389be05ea009c1ed002601cc06e4013814601cc009886f203a1dfc01481ed019e022c04740cf86ce093c014800b1856248c505892d0d7e05841b8837918722462051c1ed014601cc00986b50f9200a403c807d00fe246c7a18341068a24b448c82c30daa033c0c385cf03f21abc0f58d3e819f01cc6e840a380e607b406e40738f92213403980db014601cc00984770f92213400582e10a1620b43da884f00fa020417382e31b66047c34a8697125e05e426681950bbe10041f88543128d028e03987c9109a0b844a18655120e19440f8819480e7004c41687b500fa0204067807301460b9c171811f0d2e304c07d86550a8625ba07dc07d010204ba051c073019e004c20087b505c636cc161814501f6064c6da800b099a179c040807b02fa370c6d8851f01460c3c2f2414580161ed417186951b66213c32985df099a241207dc9130caa25ca039c0cf00160b8400987b500f601fc6d980730832105c5bd82e901f61d042668d9d045e365a039c0130f6a0b9c08f883f05c61a5c03c8565019e147460985031d0620b403e808100e6194c097c543121d03ee00584df1275033e009887b0fca1ed407d8367031a1594014800b049e0ed417382e3023e0b0c7828e6116420dc41dc829f09622f3428e848f0c8a033c32b870510fe238207dc7b50026002c008836710de407403c80fb1706397c17182c31e0a39840b2837109fa34ec38186571102064207dc7b50026004441682e30d2e04bc039c07d0102150c4d1401185ce0b8c08f82c30022044c15840138f9201cc00980fb12d605744a288290289057642681ac828b03ec4c181ad105a)) (q (ReplayFast.packedGroup 6 0x4c409d8add1f1501960f6852f0066018c8f380030b16162406685a7027601d40988cc100c901d610180750bf61282019c063027614bc0158635204a08b407640038066018c09d8023000603e631a80a9845a4092019c0030c6a4094031813b0a5e00ac0f681050ac616dc832813323f202a411680f900650416001863500c614bc015871f0b861cf409d80ed83da04c4663806480071b34015800300af015c088812e8007000c8128063045a08e2001c063027614bc0f6871f0dd6000c2e18563083e04c466086028007000c29786cd1b6e018c09d802b03da041401180ed1c16071c5f5410582964962031c1050a5e07b464681ed013a16ac38f812b210a018c6b0864f143d04ae001852f00e61eec41091c517a90416015852f000607b475b809d10462d32054c00300fe05a2015c02b045a08c4812402b83e214bc0f681590e3e04c400186cd029604ec09b81050dd600ac0ad809d1cae0484054402b82b216ac29785bd0b6a1c7c08686cd0006052c09b8123005604aa09bc5b503da107c0948145024600ac19282de820b04140f68152820b14bc0f68131027604146598e41088a3922082c9650d9a05642d5852b0e3e000c29785bd0b6a0434082812302570c945f88156820b0434812821503da04c40828db7097a1b34524813712ca1b3461e8cef17a20c12082c13b020a189c09580e682b314bc09d871f02ba0434133856302b204ec0018c0d0045057600186cd0a5e052c09d81f10046107c02b81291605055e0f6852f02622e4409d812b1932039c0ab86eb02a602a2073c0e70275056e297806082b3107c011415783da14bc098800300e602740a1815314b62bfc52e41538a5e330208ecde1023904de6f08136829737840ed41479bc208720a2cde10e9905066f08dec826b378464a412f9bc232b2096cde10c11049e6f08f828247378475f411b9bc246ea087cde1204504366f08494806b3784357401396b20046009801103e208c42e790cf0069040e04e8143086e07343168a9c8023004c0f8803500261b6c2b284171c3e04ec77f822f03ee07a4458872d002214d2036c0110e59013e2af80728027137c0098a1a804b378472e8cac801712dc0054013809e088c00b812d0026137c0128103002e04ec5498a85021a01b4039410da2a6049a036c6bb021a13fc0368126821b004c26f920311be423c43887b510362cbc84c8d67157d01b650087c4804b3784391836b0206137c009813b0bee1bdc5c4856300e6009403686bb021a2aec76f8ab4821b17dc08184df1ace3022036cacb181601b45fc40259bc218b4391836b0dee137c2b180248207005c04e407783a601da07fc72d02750396311813a81bb0b141bc873080f7083c36b8cf080e701ec53d80730c9e29fa061c409027502be06f808a813f3784303404f85ea013c26f8a34809f013c36d85eb0c6e0bd402780e503da02bc26f809f166102be02780e51bb9027e36d813b086a055c7dc404f813e0bd426f80af161e095406e82f509be027c057804f1bd225940f6862b0185037617a84df013e1f54057c04f0c3218346f4404f9bba0bd404f81ed09be2d0c5508b3f015e013c04740af8496037204fc6c106f203fc05786df075a220c74b886f10f612dc0c287b70fca0ee4340827d01be027a057c0af0dfa21cc3f040af81fe0de480c8123214a334c437868304fa061425b80df0f6e027e33387db107a027c057805f05f903fe1bc8c9705ea049a06ac0df030a022a061c8db1686310c5d78b751726188434487dd0772216c3f087c31d8d0296224813a8127112c09d409188a204ea046c4450275021e31e827280fb09bc340849a80f33db4197888e80cb0a8c73d810c80c3373453040259bba0092027c1af17f62c9c278404983da374201ac1ed00ca2b4a019c2cb138d00ae2b18cb0804701f40d54009801239ac011400980120cd4011c01300510026004802300561b340de866f0b5e228c665889880571c740048d2b038e1ac40f684e70a623284396851720aa1de2011c01305e500260048635004606f429a4023801218d429a81bb074e179c90e871d03e201840f48463205e0f9438a4009a20e4094009802303c607a403b8a9704760afc00483a7037614d2011c013204a2a5c38e802306d6202c15c91b112ce0e641cd80c501da2fac2ed82110011008e009902503da0ed4011802b08c63dfc019823b155a01246d881fb05d203540e58f6523d215d2019c1d30f4e22448f4811a8057008c0f68213173636c4019802b003607ea019c2b70026409454b902500263ee400486731936489c7e38e910a4e0232011d0250019004e00981f10026078c00991df006a008c359810f0e3a00cc1b1839108ca030c73e818d0e22040c44d82dd208e1742019c01303d200d4019801323be013c5958b58809f004c01a80230d66173c0f686af05be3e0c7988b58806b008c00986b3021e1c740f68035010e173c6088cd71a6e076438b8b10806b004c01a80230e3a0e443888e7d08ca0d743598363021e07b4081889b20c60b749008567169205d201ac0230e3a0e440218e7d06ba0d8c087858b0f5203340de866a8047004c90d81ed00f200d4009804f021e19ac588804f021e1c7487181d51de20e640114035a436004c0f6803500f308d45848090806b004c90d81bb037a1c7401a8c2b0786) (q (ReplayFast.packedGroup 6 0x1b40b5c30d014a05a67db8ed30a763eca0aec15d0126052c682415d82ba34220b1c13f19fe02947d3413f82ae051c68040d381a6389208ccf9b011a3e72029ccaf1ca6024c722404180a6010207ac089023501b60368fbc80e73bcc0394045808a00a2054cd0b1f6202347dd40998152102a022c52f066a07b404c80450c6a04c4074c0e91c5d034e652808d1c4d0116297833503da026409880e91c5e011471280759c4e02341188ca4808b14bc0f68131066a02640748e2f083e158c71380d3008a0294652807500b1034e2978335013207b409883b50b3a16ac2de90290fa238b46f88ca5000a034c0c28ec915a103a60748e251c4e024c0a58ca5205238aa074c1371c4d02660f68161020e331c0f6816103e23752038c0711e3a3ca40498ce080e301c4052814b19c901c666e81451e4101b67e0853b1dad018e033811b023235da015ccc512ca144c2e686cf082e105420e80011cd600d416d80990e320eac31f80a100323e82000c0010a5e30ec00640139a26024c7eb400d8002145c289800d097614bc14784c7085a004c08d400d8c320004006852f0056018c2b281c323ea0f4c8d6406381ea13b40e0402b8056000400686cf0c3247f4000852f002100ae009902900ca03a4015806301263c6c29d8ebc80c7333c29d8cde8027000400686cf0a5e0a3c5e68013133a0464024c5d3006900ae67180931e3d004e30c8001001a14bc1478bcd098e019c306842a802312ac095829a8003000420b81f100e100060008535001a2594325806300da121c24985d30c8e165c61e802b047a004c008818303be012202dc0db00b6046a033c0db01150036033816118760032033c1611876131c30c813f23fa1a8c36680670c8104fe0b4816b027e058c0b08c3b199a1b1c2738565098e0a3c26285130856022c33b8a8882d705a409f82f502c230ec27384930aca11dc14781630d9a1c640b8902900ae0954091829b060a40b41308cd9186e35fa0b4c16302c230ec0b4813f09ce15941bc8373199a1b3438c80570246050a0b4cbb103122eb20b2cf6b14e213ba09fc16302c204fc61d8b730312058c5bb813f82c225942738417027d058e0b080e50256139c20b8a8c82c314bc014415d814a3f0a0adc5330e3e056629985f90dd9041633981050202453a09dc42f0275055e220813a8297111c09d4147889e04ea0a2c45302750506226813a826f110c09d413389b204ea097c435027504ae314813a80e7154c039411b8aae01ca087c55900e504362378072820b11c4039410382c601ca080c58d00e503e60b2807281df141c03940db8aba01ca06bc00302dd03362b2906c81531774203409b8dd63c0a04bc0d70275021e09c851d0a6101ee6728c371b1100060008a90805300040144071800227f2036c00105a5018e000889e809300045d940138002312a008cb9500032d640f68011002603bc43887b50002012420b81e903ee018c08f82e701b501263368001a43604ec0008a5900222d6420b81e9022e07dc04d822f00da018a008c22300030044054800080230124000cb59002203bc43887b5000207c40f680cd070501265ac801105aa01241b88e6080932d6400081f10022486c2b0836701de21bc80e81ef020a220484e86570ad2093c7678e6f020235946af400196b207b40248565002204ec077886f104a07c45f1921b00e20854117810f1c360ccc00086f10e3616b40438d6500e603e4308807b0cae0dc443f8104810f2d6400881f1243600042d6871b0de207bc0f68be30aca043c70d81e51a7e01c41178227045a04ec0d58097010e15440398141009203bc437882501f1021e3a08086812f08bc10a804903da18445c7810280032d6400881ef03da2f8c2b2810f1c36352c0f28d3f00e2486c113822d0246063408684a1093a146c00080970b860e7c25f8b5908de2b842cd81a3196d043e0f88071045e2d64008921b03da2f8c0f785650b76048c0878c6d0235043e5ac8011099a486c0f68049027603bc43b87ff0aca2e3c0878325020501c65ac8011099a486c0f7856508ee095409580710b7613940869035156501c609581f116b20044266813b009204bc6fd8fb9044a146c5859107040601c2097cb59002207bc0f68be30aca386c0f28d3f028104ae5ac81ef002207c410c814703da2f8c36d8637023731dc0a0410fa1da264c70d8c6b136504160248a9281f32a345378c4d1525037e27f80728017037c13e800a81db12dc13e818f015d033689d804914f902a65ac8dd300210126328864b0091025660980728093012452b40638aca43b44584049968207bc26f81e502761334077887100921d7c204840122ca047c3da913b00c6192c5c5894d0b09018e09d84df099a03bc43880490ebe10242009165023e21ec3f28b4104aa0d9c16a8dd3012a20a41278f05187201cc59083710f4207240758c0f07760ee4325887f083615ec06f898700c5022e2a8807280cb0bdc03940638af209f404540338012233a007c00f11a900ae2b1811a80473eb47d4853b1da1000e09d80630006008c05486350dd6000c031813b0a5e00ac0f6813115ba180a001c52f0006018c015841f01f204ec31a80ec8007000c05c806323ce00ac36681ed0e3e043c62e81b907320dba001c52f00c6479c001858b0b1203342d3802b00660194375807503da) (ReplayFast.packedGroup 6 0x4c471780111be1013627380a1002900fe093816103da01340018a0f016a167401f8069013a020c6808f9d007606ec0f08f0312da048403c4069809a05840f680831d1100fe0b081ed009a02d4041816100061674744820300d23e746d481bb007e07840b98f0302ee06044ea81490fa501360f68161026203a411881ed02c204c405a8e23000606ec0f08df11c4e372c01580d3194a005406c809d00de16ac3e88e2d1d92149c0d280fb142e013409d80c0816b07b40018161033604c40748dcb0462329471380d3005600542d585bd0fa238b46f88e050a4e12cc04e806f034a285c05a804c8337283c4e5837903a20272093c161024d046608c8cfc8327192c0cd404b8096080c57d41739f4e01646804167809e05ca071c4d501c604cc55c40298c320794052802882cb27dc3278a88812315ac2bb815480c7018c048819280c734647f880931fd1016e02d8062801300240b340438012010a04dc00902c9004600480108053026c01441e598f200a2001c0030051054e0a980288217042c01441e380120f1203fc07f00510206004808083c3002419140d78012035c01440f381e600a20efcb97005107762638028834300a400481a083b7002433f8028838b00240e241d99bc600a20ebc36900510756004846c83a7002452041d18012273a0e7c0090955073642c80288397002414d41c98c7e00a20e3c0090609070e1c380288033002400c41c19ae600a20dfc00924d906f60049264837700247b541b9990200a20dbd025005106d6004836e83671c6401441b18e3e00a20d7c6e7005106b6372802883571b4401441a98d9e00a20d3c6cd005106960048a3081d7002407541a380120eaa0cfc0091759067600482c08337002451a4199801228e20cbc009146506560048a3682f31bac014416980122bca0afc0091769056e374802880a700a400a80530dd6394a029c61900a608b400a41598012164a082c1051579055e08289d480e700a41968f8d1ad601ca083c12f01ca3ff2065c0090c9e07c44f64015801207b40658e2b002a041c0e1812701063ed2093c0290c66056a083c029024e1c7c00a80cb1c5607b408381571f860564072838482af00a431a8152824f3c1c0938009005207b404e80cb1c5600540af8121139e40947e189e5020e0044072838503e233144e386171395049e0658e2b002a00a400481ed0c6a104408340158052002429781c30052002400a8fb50a5e3c1c0e2812f0789005601480090a5e049c0be8fc3002a3ed40ae873d00223c1a093c0290a5e032c04a8777030605e2065c1ed1f6a032c064823101fd03261ca80c9077d032e0f68fc3026e1fa47d540c980521b942f08126817700240e14017819202ec06584bb002d023601480970c321bac04d8c79011a3c020aac009175600249328a9d151604cc2d2884b0fca0ef44ff81f11545051e01480091b350476014812f01363c82082c53100f20414014409f8cb209ba03cc1ed013a00a408e8a650e3e28540a3807914c61b3c376809f0ca618fc530409f93e607c45724079801200a438f80eb0ce201e4154814313e6193404f8a4c828f2b9c014411d94ca00a42988dcf15c904160018a6881c30cb401440458bae13dc09b838107a100f67338028807304140ab40378c6a00a2019c13318e1002600480450a6100ae65280a51c4d00260148335001100560158028801300a400a8513001200cc28b91f9082e1f441018037032100ce01480150a2e33ba004c029002a145c6778029002a002481480010a2e146c289852f076a30ec75984e7051e467c01c8033006f1b94012403381d243246848f0b1d222df444b4009801227ec00480150446105c4f840098052002424682988013005400484170531002601480150a2614bc01b90530066002405089d3007a1b9431a811c807b00a400a873d0a5e2f1c73587210dda031435383d5079635bc1ad80650286060c0aa8eea806f00a400a8e6b0a3614bc05089d3006e00f40978a4e807b2a543268a54806f39146dd81771e39005601480150c6a00a42ea80e10445007e7778a88802f35e403340158052005c19a91fd0d4a1a8c01e8015006e073c00f4037805247f43528335204a14bc15f803719ea04e412c80950652139c05081831f8100de01491fd0d4a0cd4812852f006e02540e4832909ce02840a34037805200dc1e08c1a806f00a400a803d23fa1a8c3528335002e080400fc51d0bd234a200ac029007a47f435186a7066a39ac297801523820f541e58d6f051e0d6c07f8029178e414c812867b19ea007c1064015805214bc5e391fd0d4a39ac19a9241018a005401b403d805239ac19a92410a5e1c8415c8f69007a259a0abce9509cd051e0c181688123024409b8d208283051c0a281410296345a0a3c1471a3a055c69241939ffa02346994147828e02947f641699fde40140488d30804705a4011419182ba061c680418f831e061e0ae81871f71063e6848d01000205720b3c36702cd062e01486cf0c5e48920c1c1831f122a2a0c1c5770305061e0a28fb482d30c340468168830715bc5364043860a010c891842c82fb18cc01440f5810a03d20bdc6c50e0215a42bb8064826b0b6c09a417986523f020bac10d00cf037c0334173821a12720b8c45d09ea04320b7c639023505b60978ffc808710b4021832880db)))) (q (q (ReplayFast.packedGroup 6 0xc0d3802b051e009a009c45509cd003e00780291ff60514691400fa00a34d40529000800b0034002801b0b3a02ea002c01b0b3a068c0168021009e001472d9029012a00640c1804c800b008402f80010a36013c0f6802d003616740d180190286027400280131fb23c4471d8d15034a285c53b8183030a00ec3b1800f019e015202fc04f005a068c04680190026006c2ce80c08027004c7f2404f8042006c2ce863a8043006c2ce804f065238f406d80df0042016404340218036167401681a300e2006401081330395017601c803d0161013e016801b034600cc03880190042167c7f280291fad00867ea8fe30126344200dc01b02c2074a00dc16114da006c0b08a25034607b40aa808f005a0014010811f012a0ca4048804d9fa23f9409b8fd6804318148a281510f6640740bd40058a2e144c0008fd900423f940488527000a3a62010c4bb08564a0c010401b82c205fc0b0804d1eea068c016815500361b1427c809110923f947f0870102961a34444401b85c201940a8801a809b15a417081550d8a1c0444387b50159012e025800d0cb2287a025c0a70096018432c86f90cae018c02582c50d8601343e088870602069402785210e01013e02782c51b8e1ecc171404d809e012c36182c50b8e218c2f5805d009a03aa02ec1610105013627981a48097017402f80610cc6196433286c306f2012c796804d14861f7a02ec2c500ba013c0c480610b8e0b1432c86c30df2195c0d2812f0bfe215439a82ff00c70dc40b48dd901010186329804f809e19640cc404f858a013c02eca5320d1013e36186650cc6013c2fa82c505c603741838f5909361ecc0c282a70e56042429080a2809b0eec02683b8809f196454781f113f501360c080ae80971cd43e1888f0fc21c041dd80d5077100160398004807f0724002403d8442001201cc1af000900ce116800480630854002402d82f20012015c15b000900a60a580931a61008e018809c8037023c0e991171449004609781e2801b0384002400b81ba3d64183826f0936061402e800a800f00140bc814100c5001600281b7006e001400a8007001a07b40854007800e00140018085003600b404480b3017e13bc0118111084a07040268010804700f40024007800e00a404280890382382c0118066800f001400181b3001a07b40e680068053001400ac0030a610016002800d005206c40e6825d000a00a40d8800d038606ac0f68563002a184c05581b51a5e19ec105879a802b00540f68029001a0584098800503560b5c0d881cd03864964069870f01510056014800d04620762002c255001a00a40d881cd03da054c01480330362003401c8563007e05840e6847703da04c40d582d71c4a04a40258ca5005600543e88c370009012e814804a807f07b40068161026206c40e681d90186480c03a4039805200340b081b1039a0264014800d036207340b0841f03da04c46608e24806700340148161036207340304029807e005401c85dd001a07b40148007006602140448e0b02d5013600681ed1c16001a01fc5310072177400681ed09ce15948cf8006807300e4298800d006e06ac0798eff05aa179201cc8cd027a0032019c531001a07b40328085000d00a600681ed017a001a013c04300710046036810e801b0034939800d004e00440d981a718323e340d0814f022a3c12013c027001a07b401481610f2e1eac3a9812901a6066c08c4029804e00347b9814d016e0a3c00a804d005200be03c81ce804f07c4008c00d002206c49398753029a00bc06381d5004e075c10880370475009e00680110ea61e5c939816103da04a456e80d2802300349398011035a3bcc3a9814d022a0a3c07f80350bc2088a008c00d24e60044013815916ae0642013c00d029e04543c782230476009c09681b8804f088c03b823a80230a3c0c8400d801a00dc01f80110b9a17a40138c3b0a61009e00680370022062c10b8190803b013c077808a802300340f88037007e00cc008804d004e0072026c15d002a04fc0c38172802300cc01f8531001a07c401b80b9018a004400a818f02c500ce01f8531001a441410180f1019a013200ec0110189003600e800d007e07b404e8069006603ec0ca8a870d26277a019c06901362a3c53780331509026e041809b013e2a2204dcc51025e1a4c24889e080d3287c50b8a1b143a01a450c4083834a06540cc819700d304bc248401d803a29cc6eb801d9bb606dc30c801d007e01a405d811c80df010c0b34069807e14c402684770a1601a400e812f1d1201bc71380fd08b236a41018d0100762da439d90b7024a33ec03cc64b039501be01f85311bb601342b281b70366069c0f680c90a2a020c07f828f00f201bc021408383da06dc06481b30406396c726818c803b003400e4079807e00e2037c123004900e6273804f0366043401c406983260662008c0f703390036034817d036e00fc0f68083001a004403c8105018601bc7738b33158230845b2406f959e057c5a38729184d004601f817d00d2003400a81b7013606dc0f68011033601bc901400d802a3acc14781b7085602d406c81cf0019036609581b71e163f1c060c1bf037902d675981cb001b3c2c781800d026e3c02041c1330176072c785814b1e0501e60cf8ac916e6307c3498c4280df04ac7d24069807e329a008c1ed0176) (ReplayFast.packedGroup 4 0x403280f90006036c07a8147005a001c03880390a3607140f1812f002e00640ba80a08033014c690806b1b75005e1fb80030002014409a4005828e00b400280170202130c03881c5037a078c097804b20063ffc0a28d26800b036c0018005023604340084005800200141b3800301b603d401680f9020616640d380110ba20092008c147005a1d8403881c50396078c09780e501423ff2002c0db0056184a001c161017600cc016851502c2144c0038097002600ba000c0050006006c0b280050002077c0028003002202ec0f6802b003606d40c684e7003200cc0384019800a000c01581ed0022006c0da818d09ce07140e5801903c604cc0b6401b83e2000200cc0050006072c0d3800101ca078c0189224802300dc000c005000205f4306400180220014006802d000607b40d3802b0176175423b85650032144c00d8021051e00043e884870086016c02b803504aa1714011807b0f720db40e74021817600bc038401b800a003400181a70056080c8148059016e01ba00cc019000e080c9274011800a00b40068003034e00ac2008019000e035c101924f0036010c05b807f0272011407180e71e523ff400881c4803700142008019000e003400181ed034e00ac06d80df012a021c02380b9016e076c0e382ed02de034200cc005001a)) (q (ReplayFast.packedGroup 3 0x1404e81210c96286c6458a6e800b00040ab4003802a0006003802b0002000c1b391bc8007001c0018005035200fc0124007801200140d480030a2e001c024802d000a00f43134009801200140d4816103da000c00084e70aca2f8c12c919f05b60122004c005005a017401680050a36003c641800102c2051c04b81cf0ca60022007c02b0a32184a002c1610066005c0168013000e146c0a38071000a11540508011001e007c0e2810703c5005e00980070056145c00081230445004e01c8003005a000401584e70aca048c08b8024800b0014033800100ca03e406d80170082000c016851d0026077200bc00500ce) (q (ReplayFast.packedGroup 2 0x27450f83791eb215a45e08eff080217442848171003900460028003001f003c0f88bc2801f001c0f6809d0012003403e8112801307c40024007800a032c0cc4005800607b404e8005154e04840038a9d0332234c547865306b21f043ef8887001a287c1bc8c851e5a327c45680ed0771001e0f68aa7001a) (ReplayFast.packedGroup 1 0xb40018005001e0004532800914e6000c54e859d03da0274003800d143e322c090800a80130034000800900222a2446c8a6500062a74003800503da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33000 : (runProg 6 (evenMask 217) (s33000,get4 s33000 0) p33000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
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
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h78 h82 h84 h99 h100 h107 h108 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33000 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3658,(R Z7830 u99 99),(R u1 Z3 1)⟩,⟨(R Z938 u20 20),(R (R Z4784 u12 12) u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1712,Z5766,Z1712,Z1712⟩,⟨Z2640,Z7096,Z2640,Z2640⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z4881 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u54 Z1936 54),(R Z6602 u99 99),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u54 Z2882 54),Z7240,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4115 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1364 u28 28),Z5262,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2117 121),(R (R Z6841 u28 28) u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7445 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4555 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1568,Z5519,Z1568,Z1568⟩,⟨Z2425,Z6938,Z2425,Z2425⟩,⟨Z3454,(R Z7698 u99 99),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1004 84),(R (R Z4812 u12 12) u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1760 u100 100),(R Z5806 u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2671,Z7126,Z2671,Z2671⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z3983 u12 12) u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1184,(R Z4946 u78 78),Z1184,Z1184⟩,⟨(R Z1976 u118 118),Z6736,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2953 121),Z7270,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z459,Z4275,Z459,Z459⟩,⟨Z1391,(R Z5358 u100 100),Z1391,Z1391⟩,⟨Z2202,(R Z6864 u99 99),Z2202,Z2202⟩,⟨(R u126 Z3303 126),(R Z7472 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4623,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1592,Z5611,Z1592,Z1592⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6984,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3519,(R Z7736 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,(R (R (R Z4842 u12 12) u76 76) u100 100),Z1044,Z1044⟩,⟨Z1819,(R Z5860 u120 120),Z1819,Z1819⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7150,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4018 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5026 u78 78) u107 107) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2019 71),Z6755,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z7302,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4371,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5405 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6889,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3357,(R Z7596 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4700 u120 120),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1634,(R Z5661 u100 100),Z1634,Z1634⟩,⟨Z2500,Z7022,Z2500,Z2500⟩,⟨Z3574,(R Z7760 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1104,(R (R Z4862 u12 12) u76 76),Z1104,Z1104⟩,⟨(R Z1894 u53 53),(R Z6074 u99 99),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2834,Z7182,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4047 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1288,Z5214,Z1288,Z1288⟩,⟨Z2055,Z6788,Z2055,Z2055⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7377 u99 99),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z638,(R Z4459 u120 120),Z638,Z638⟩,⟨(R Z1499 u125 125),Z5462,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2386 126),(R Z6910 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3415,(R Z7646 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z4748 u12 12) u76 76) u78 78) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1655,(R Z5700 u100 100),Z1655,Z1655⟩,⟨Z2589,(R Z7058 u28 28),Z2589,Z2589⟩,⟨Z3616,Z7788,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3666,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z945 84),(R (R Z4794 u12 12) u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1726,(R Z5776 u120 120),Z1726,Z1726⟩,⟨Z2652,Z7101,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z4886 u12 12) u76 76) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1952,Z6713,Z1952,Z1952⟩,⟨(R u54 Z2891 54),(R (R Z7250 u28 28) u99 99),(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R u1 Z402 1),Z4203,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1372,(R Z5283 u107 107),Z1372,Z1372⟩,⟨(R Z2131 u107 107),(R Z6846 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3255,(R Z7450 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z719 7),(R Z4579 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1579,(R Z5539 u120 120),Z1579,Z1579⟩,⟨Z2435,Z6944,Z2435,Z2435⟩,⟨Z3470,Z7707,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R (R Z4823 u12 12) u76 76) u120 120),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R Z1764 u100 100),Z5817,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2678,(R Z7131 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z3994 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1197,(R (R Z4991 u78 78) u100 100),Z1197,Z1197⟩,⟨(R u7 Z1986 7),Z6740,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R Z7276 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z476,(R Z4303 u120 120),Z476,Z476⟩,⟨(R u84 Z1425 84),Z5368,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2209,Z6869,Z2209,Z2209⟩,⟨Z3319,Z7481,Z3319,Z3319⟩⟩,⟨⟨Z758,Z4647,Z758,Z758⟩,⟨Z1600,Z5630,Z1600,Z1600⟩,⟨Z2482,(R (R Z6994 u28 28) u99 99),Z2482,Z2482⟩,⟨Z3545,(R Z7742 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3763,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1051,(R (R (R Z4847 u12 12) u76 76) u100 100),Z1051,Z1051⟩,⟨Z1825,Z5868,Z1825,Z1825⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7156 u99 99),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4026 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R (R Z5044 u78 78) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2032,Z6759,Z2032,Z2032⟩,⟨(R u57 Z3032 57),Z7326,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4399,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1475,Z5418,Z1475,Z1475⟩,⟨Z2332,Z6893,Z2332,Z2332⟩,⟨Z3375,Z7609,Z3375,Z3375⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R (R Z4735 u12 12) u76 76) u78 78),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1639,(R (R Z5674 u100 100) u107 107),Z1639,Z1639⟩,⟨(R u57 Z2521 57),Z7042,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3591,(R Z7767 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3840,Z141,Z141⟩,⟨Z1110,(R (R Z4867 u12 12) u76 76),Z1110,Z1110⟩,⟨(R u117 Z1900 117),Z6202,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2849 u53 53),Z7193,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4067 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u82 Z1322 82),(R Z5223 u100 100),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R Z2078 u100 100),Z6810,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u108 Z3116 108),Z7386,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4504 u100 100) u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u126 Z1539 126),(R Z5485 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2401,Z6920,Z2401,Z2401⟩,⟨Z3425,Z7661,Z3425,Z3425⟩⟩,⟨⟨(R u84 (R u82 Z894 82) 84),(R (R Z4769 u12 12) u76 76),(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨Z1659,Z5715,Z1659,Z1659⟩,⟨(R Z2607 u118 118),Z7062,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3627,(R Z7798 u99 99),Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,(R (R Z4799 u12 12) u76 76),Z969,Z969⟩,⟨Z1743,(R Z5790 u107 107),Z1743,Z1743⟩,⟨(R Z2662 u99 99),Z7106,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨Z269,(R (R Z3895 u12 12) u76 76),Z269,Z269⟩,⟨(R u71 Z1165 71),(R (R Z4892 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1961,Z6719,Z1961,Z1961⟩,⟨(R u57 Z2941 57),(R Z7255 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4227,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1377,(R Z5304 u120 120),Z1377,Z1377⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6851,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R Z3259 u125 125),Z7459,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4599 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1583,(R Z5574 u120 120),Z1583,Z1583⟩,⟨(R Z2448 u107 107),Z6965,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3475,(R Z7716 u99 99),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1770,Z5831,Z1770,Z1770⟩,⟨(R u84 Z2696 84),(R Z7136 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4002 u12 12) u76 76) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u20 20),(R (R Z4997 u78 78) u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1993 7),Z6745,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7282,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),Z4319,(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨Z1433,(R Z5384 u107 107),Z1433,Z1433⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z6875,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨Z3333,Z7582,Z3333,Z3333⟩⟩,⟨⟨(R Z779 u12 12),Z4671,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1604,(R Z5644 u120 120),Z1604,Z1604⟩,⟨Z2488,(R Z6999 u28 28),Z2488,Z2488⟩,⟨Z3550,(R Z7747 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1067 117),(R (R Z4852 u12 12) u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1834,Z5978,Z1834,Z1834⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7164,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4031 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),(R Z5196 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2038,(R Z6769 u28 28),Z2038,Z2038⟩,⟨(R u121 Z3048 121),(R Z7354 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,Z4419,Z599,Z599⟩,⟨Z1484,Z5429,Z1484,Z1484⟩,⟨(R Z2342 u125 125),Z6898,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3382,Z7618,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R (R Z4739 u12 12) u76 76) u78 78) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1643,(R (R Z5684 u100 100) u120 120),Z1643,Z1643⟩,⟨(R u121 Z2541 121),(R Z7046 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3606,Z7773,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3859,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u82 Z1119 82),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u117 Z1911 117),(R Z6322 u99 99),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2864 117),Z7199,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4083 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u82 Z1331 82),Z5237,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6818,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u126 Z3203 126),(R Z7416 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z653,Z4527,Z653,Z653⟩,⟨Z1553,Z5494,Z1553,Z1553⟩,⟨Z2407,Z6924,Z2407,Z2407⟩,⟨Z3441,Z7675,Z3441,Z3441⟩⟩,⟨⟨(R u84 (R u82 Z903 82) 84),(R (R Z4773 u12 12) u76 76),(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨(R u1 Z1674 1),Z5736,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2623,(R Z7072 u28 28),Z2623,Z2623⟩,⟨Z3641,Z7810,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z4806 u12 12) u76 76),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1756,(R Z5797 u107 107),Z1756,Z1756⟩,⟨Z2666,Z7119,Z2666,Z2666⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z3973 u12 12) u76 76) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1172 71),(R (R Z4897 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1971 u118 118),Z6731,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7263,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4255,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,Z5334,Z1386,Z1386⟩,⟨(R u108 Z2175 108),Z6858,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3291 126),Z7466,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4614 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1588,(R Z5587 u100 100),Z1588,Z1588⟩,⟨(R Z2452 u107 107),(R Z6975 u99 99),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3503,Z7722,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3753,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1016 84),(R (R (R Z4835 u12 12) u76 76) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1782,(R Z5850 u120 120),Z1782,Z1782⟩,⟨(R u117 Z2757 117),Z7142,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4010 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1219 84),(R (R Z5009 u78 78) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2007 71),Z6749,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,Z7298,Z3018,Z3018⟩⟩,⟨⟨Z493,Z4339,Z493,Z493⟩,⟨Z1447,Z5395,Z1447,Z1447⟩,⟨Z2295,Z6884,Z2295,Z2295⟩,⟨Z3351,(R Z7591 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z784 u12 12),Z4686,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5654 u100 100) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2495,(R Z7016 u99 99),Z2495,Z2495⟩,⟨Z3568,(R (R Z7752 u28 28) u99 99),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨(R u54 Z1080 54),(R (R Z4857 u12 12) u76 76),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z1843 u44 44),Z6010,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2830,Z7173,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4040 u12 12) u76 76) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R Z5205 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2047,Z6784,Z2047,Z2047⟩,⟨(R Z3069 u107 107),(R Z7360 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z620,(R Z4435 u107 107),Z620,Z620⟩,⟨(R Z1495 u125 125),Z5441,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2347 u125 125),Z6904,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3388,Z7625,Z3388,Z3388⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z4743 u12 12) u76 76) u78 78),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1650,(R Z5693 u100 100),Z1650,Z1650⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7051,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3611,(R Z7780 u99 99),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z194,Z3863,Z194,Z194⟩,⟨(R u7 Z1135 7),(R (R Z4876 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1925,(R (R Z6542 u28 28) u99 99),Z1925,Z1925⟩,⟨Z2869,(R Z7220 u99 99),Z2869,Z2869⟩⟩,⟨⟨Z386,(R Z4099 u78 78),Z386,Z386⟩,⟨Z1358,(R Z5252 u100 100),Z1358,Z1358⟩,⟨(R u57 Z2095 57),(R Z6832 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3211,Z7428,Z3211,Z3211⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4543 u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1560,Z5508,Z1560,Z1560⟩,⟨Z2415,Z6930,Z2415,Z2415⟩,⟨Z3447,(R (R Z7690 u28 28) u99 99),Z3447,Z3447⟩⟩,⟨⟨(R u82 Z909 82),(R (R Z4778 u12 12) u76 76),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u65 Z1694 65),Z5742,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z7076,Z2632,Z2632⟩,⟨Z3647,(R Z7821 u99 99),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R Z7832 u99 99),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),(R (R (R Z4787 u12 12) u76 76) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1717,Z5768,Z1717,Z1717⟩,⟨Z2643,(R Z7097 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z4882 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1937,(R Z6634 u99 99),Z1937,Z1937⟩,⟨Z2885,(R Z7241 u99 99),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z396 1),Z4191,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1366 u28 28),(R Z5265 u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2119 121),(R Z6842 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3242,(R (R Z7446 u28 28) u99 99),Z3242,Z3242⟩⟩,⟨⟨(R u7 Z713 7),Z4559,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1574,(R Z5521 u100 100),Z1574,Z1574⟩,⟨Z2426,(R Z6939 u99 99),Z2426,Z2426⟩,⟨Z3456,Z7699,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1005 84),(R (R Z4813 u12 12) u76 76),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1761 u100 100),(R (R Z5808 u107 107) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2672,(R Z7128 u28 28),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3984 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1186,(R Z4953 u78 78),Z1186,Z1186⟩,⟨Z1977,Z6737,Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z7272 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4279 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1392,(R (R Z5360 u100 100) u120 120),Z1392,Z1392⟩,⟨Z2204,(R Z6866 u99 99),Z2204,Z2204⟩,⟨(R u126 Z3306 126),Z7474,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4627,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1594,(R Z5614 u120 120),Z1594,Z1594⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6985 u99 99),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3521,(R Z7738 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1046 u53 53),(R (R (R Z4843 u12 12) u76 76) u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1821,(R Z5861 u120 120),Z1821,Z1821⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7152 u99 99),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4019 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R (R Z5027 u78 78) u107 107),Z1235,Z1235⟩,⟨(R u71 Z2023 71),Z6756,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),Z7305,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z519,Z4379,Z519,Z519⟩,⟨(R (R Z1471 u30 30) u61 61),Z5407,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6890,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3359,Z7599,Z3359,Z3359⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4723 u120 120),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1635,(R (R Z5669 u100 100) u120 120),Z1635,Z1635⟩,⟨Z2504,Z7025,Z2504,Z2504⟩,⟨Z3575,(R Z7761 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3835,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R (R Z4863 u12 12) u76 76),Z1105,Z1105⟩,⟨(R Z1895 u53 53),Z6122,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2842,Z7189,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z344 7),(R Z4055 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),(R Z5219 u120 120),(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58)⟩,⟨Z2058,Z6790,Z2058,Z2058⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7378 u99 99),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z641,Z4467,Z641,Z641⟩,⟨(R u126 Z1530 126),Z5467,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2388 126),Z6911,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3417,(R Z7647 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4749 u12 12) u76 76) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1656,(R (R Z5705 u100 100) u120 120),Z1656,Z1656⟩,⟨(R u82 Z2590 82),Z7059,(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3618,Z7789,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z948 84),(R (R (R Z4796 u12 12) u76 76) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1729,Z5778,Z1729,Z1729⟩,⟨Z2657,Z7102,Z2657,Z2657⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨(R u71 Z1158 71),(R (R Z4888 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1954,Z6714,Z1954,Z1954⟩,⟨Z2897,(R Z7251 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z415 65),Z4211,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,(R Z5300 u120 120),Z1373,Z1373⟩,⟨Z2136,(R Z6847 u28 28),Z2136,Z2136⟩,⟨Z3256,(R Z7451 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z720 7),Z4583,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1580,(R Z5548 u120 120),Z1580,Z1580⟩,⟨Z2437,Z6959,Z2437,Z2437⟩,⟨Z3471,Z7709,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 (R u82 Z1009 82) 84),(R (R Z4825 u12 12) u76 76),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1766,Z5818,Z1766,Z1766⟩,⟨Z2680,(R Z7132 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3995 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1203 u20 20),(R (R (R Z4993 u78 78) u100 100) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1987 7),(R Z6741 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z7278,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z486,Z4307,Z486,Z486⟩,⟨Z1427,(R Z5370 u120 120),Z1427,Z1427⟩,⟨(R Z2210 u44 44),Z6871,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3321,(R Z7568 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z761,Z4651,Z761,Z761⟩,⟨Z1601,Z5637,Z1601,Z1601⟩,⟨(R u108 Z2485 108),(R Z6995 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3546,(R Z7743 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4848 u12 12) u76 76) u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1828,(R Z5872 u120 120),Z1828,Z1828⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7158,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4027 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1250 57),(R Z5046 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2033,Z6761,Z2033,Z2033⟩,⟨(R u57 Z3033 57),Z7337,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4411 u120 120),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1476,Z5423,Z1476,Z1476⟩,⟨Z2334,(R Z6894 u99 99),Z2334,Z2334⟩,⟨Z3376,(R Z7612 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z811,(R (R (R Z4736 u12 12) u76 76) u78 78),Z811,Z811⟩,⟨Z1640,(R (R (R Z5677 u100 100) u107 107) u120 120),Z1640,Z1640⟩,⟨(R u57 Z2522 57),(R Z7043 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3593,(R Z7768 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3841,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u82 Z1113 82),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1902,(R Z6206 u99 99),Z1902,Z1902⟩,⟨(R Z2851 u53 53),Z7194,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4071 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u82 Z1325 82),Z5224,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6811 u99 99),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u108 Z3117 108),Z7389,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z649 u78 78),Z4515,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u126 Z1541 126),Z5486,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2402,Z6921,Z2402,Z2402⟩,⟨Z3427,(R Z7667 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u82 Z897 82),(R (R Z4770 u12 12) u76 76),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u1 Z1663 1),(R Z5723 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z7063,Z2613,Z2613⟩,⟨Z3632,(R Z7800 u99 99),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3692,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z4800 u12 12) u76 76),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1744,(R Z5791 u107 107),Z1744,Z1744⟩,⟨(R Z2663 u99 99),(R Z7108 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨Z270,Z3915,Z270,Z270⟩,⟨(R u71 Z1167 71),(R (R Z4893 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1963,(R Z6721 u28 28),Z1963,Z1963⟩,⟨(R u57 Z2945 57),(R Z7256 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4231,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,Z5305,Z1379,Z1379⟩,⟨(R u108 Z2164 108),Z6853,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3260 u125 125),(R Z7461 u99 99),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4600 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1584,Z5576,Z1584,Z1584⟩,⟨(R Z2449 u107 107),Z6969,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3498,Z7718,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1013 84),(R (R Z4831 u12 12) u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1771,(R Z5836 u120 120),Z1771,Z1771⟩,⟨(R u84 Z2701 84),(R Z7138 u99 99),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4003 u12 12) u76 76) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1209 84),(R Z5005 u78 78),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1995 7),Z6746,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7285,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z490 u76 76),Z4327,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u84 Z1435 84),(R (R Z5387 u107 107) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),Z6876,(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,⟨Z3337,(R Z7588 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z780 u12 12),Z4676,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1605,(R Z5650 u120 120),Z1605,Z1605⟩,⟨Z2489,(R Z7002 u99 99),Z2489,Z2489⟩,⟨Z3563,(R (R Z7748 u28 28) u99 99),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3789,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1070,(R (R Z4853 u12 12) u76 76),Z1070,Z1070⟩,⟨Z1837,(R Z5990 u28 28),Z1837,Z1837⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7165,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4037 u12 12) u76 76) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),Z5197,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2041,(R Z6772 u99 99),Z2041,Z2041⟩,⟨(R u121 Z3055 121),(R (R Z7355 u28 28) u99 99),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z602,(R Z4423 u100 100),Z602,Z602⟩,⟨Z1485,Z5435,Z1485,Z1485⟩,⟨(R Z2344 u125 125),Z6899,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3384,Z7620,Z3384,Z3384⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z4740 u12 12) u76 76) u78 78),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1644,(R Z5686 u100 100),Z1644,Z1644⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7047,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3608,(R Z7776 u99 99),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3860,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1126 u118 118),(R (R (R (R Z4873 u12 12) u76 76) u107 107) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u117 Z1914 117),Z6326,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2865 117),Z7200,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4087 u78 78) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1337,(R Z5244 u120 120),Z1337,Z1337⟩,⟨(R u57 Z2086 57),(R Z6819 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3206 126),Z7417,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z654,Z4531,Z654,Z654⟩,⟨Z1554,(R Z5496 u120 120),Z1554,Z1554⟩,⟨Z2411,(R Z6925 u99 99),Z2411,Z2411⟩,⟨Z3443,Z7676,Z3443,Z3443⟩⟩,⟨⟨(R u84 (R u82 Z904 82) 84),(R (R Z4774 u12 12) u76 76),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R u1 Z1675 1),Z5738,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2625,Z7073,Z2625,Z2625⟩,⟨Z3642,Z7815,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1001 84),(R (R Z4807 u12 12) u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1757,(R (R Z5799 u107 107) u120 120),Z1757,Z1757⟩,⟨Z2667,(R Z7121 u99 99),Z2667,Z2667⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z3974 u12 12) u76 76) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1174 71),(R (R (R Z4901 u12 12) u76 76) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1972,Z6732,Z1972,Z1972⟩,⟨(R u121 Z2949 121),(R Z7265 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4259,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,(R Z5340 u100 100),Z1388,Z1388⟩,⟨(R u108 Z2177 108),Z6860,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3293 126),(R Z7468 u99 99),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4615 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1589,Z5602,Z1589,Z1589⟩,⟨(R Z2453 u107 107),Z6976,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3505,(R Z7733 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3754,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1021 84),(R (R Z4837 u12 12) u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1787,(R Z5851 u120 120),Z1787,Z1787⟩,⟨(R u117 Z2758 117),Z7143,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4011 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1220 84),(R Z5015 u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2012 71),Z6751,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3019 57),Z7299,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z509,Z4347,Z509,Z509⟩,⟨Z1461,Z5397,Z1461,Z1461⟩,⟨Z2310,Z6885,Z2310,Z2310⟩,⟨Z3352,(R Z7592 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z794,Z4687,Z794,Z794⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5655 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2497 108),(R Z7017 u99 99),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3569,(R (R Z7753 u28 28) u99 99),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u54 Z1086 54),(R (R Z4858 u12 12) u76 76),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z1844 u44 44),Z6018,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2831,(R Z7178 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4042 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),Z5208,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2052,Z6785,Z2052,Z2052⟩,⟨Z3071,Z7364,Z3071,Z3071⟩⟩,⟨⟨Z621,Z4439,Z621,Z621⟩,⟨(R Z1496 u125 125),Z5458,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2377 126),Z6906,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,(R Z7636 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4744 u12 12) u76 76) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1652,(R (R Z5695 u100 100) u120 120),Z1652,Z1652⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7055,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3613,Z7782,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z4877 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1928,(R Z6546 u28 28),Z1928,Z1928⟩,⟨(R Z2876 u120 120),Z7221,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z387,(R Z4100 u78 78),Z387,Z387⟩,⟨Z1361,(R Z5253 u100 100),Z1361,Z1361⟩,⟨(R u57 Z2099 57),Z6833,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3231,Z7436,Z3231,Z3231⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4547,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1562,Z5514,Z1562,Z1562⟩,⟨Z2417,Z6931,Z2417,Z2417⟩,⟨Z3449,(R Z7691 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u82 Z915 82),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R u65 Z1695 65),(R Z5744 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2633,Z7077,Z2633,Z2633⟩,⟨Z3649,(R Z7824 u99 99),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,Z7846,(R u1 Z5 1)⟩,⟨(R Z942 u20 20),(R (R (R Z4790 u12 12) u76 76) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1723,(R Z5771 u120 120),Z1723,Z1723⟩,⟨Z2644,Z7098,Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z4883 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u54 Z1940 54),(R Z6646 u99 99),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2888,Z7242,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z398 1),Z4195,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,Z5270,Z1369,Z1369⟩,⟨(R u121 Z2126 121),(R Z6843 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3246,(R Z7447 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u7 Z714 7),Z4567,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1577,(R (R Z5529 u100 100) u120 120),Z1577,Z1577⟩,⟨Z2427,Z6940,Z2427,Z2427⟩,⟨Z3458,(R Z7705 u99 99),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1006 84),(R (R Z4819 u12 12) u76 76),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1762 u100 100),(R Z5810 u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2674,(R Z7129 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z3986 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1191,(R Z4965 u78 78),Z1191,Z1191⟩,⟨(R u7 Z1981 7),(R Z6738 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R Z7273 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4283,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1393,(R Z5361 u100 100),Z1393,Z1393⟩,⟨Z2206,(R Z6867 u99 99),Z2206,Z2206⟩,⟨Z3317,Z7476,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z751 71),(R Z4639 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1597,(R (R Z5622 u107 107) u120 120),Z1597,Z1597⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6986,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3522,(R Z7739 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1047 u53 53),(R (R (R Z4844 u12 12) u76 76) u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1822,(R Z5866 u120 120),Z1822,Z1822⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7153 u99 99),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4022 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),(R (R Z5039 u78 78) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2030,(R Z6757 u99 99),Z2030,Z2030⟩,⟨(R u57 Z3030 57),(R Z7322 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z531,Z4383,Z531,Z531⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5409 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),(R Z6891 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3372,Z7606,Z3372,Z3372⟩⟩,⟨⟨(R Z808 u78 78),(R Z4727 u120 120),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1637,(R (R Z5672 u100 100) u107 107),Z1637,Z1637⟩,⟨Z2507,Z7036,Z2507,Z2507⟩,⟨Z3579,(R Z7762 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3837,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z1107 82),(R (R (R Z4865 u12 12) u76 76) u120 120),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R Z1897 u53 53),(R Z6142 u99 99),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2843,Z7191,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z361 71),(R Z4059 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5221,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2071,Z6791,Z2071,Z2071⟩,⟨(R u108 Z3105 108),(R Z7381 u99 99),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z644,(R Z4492 u100 100),Z644,Z644⟩,⟨(R u126 Z1533 126),(R (R Z5478 u107 107) u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2391 126),Z6914,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3422,(R Z7650 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u84 (R u82 Z891 82) 84),(R (R (R Z4750 u12 12) u76 76) u78 78),(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨Z1657,(R (R Z5706 u100 100) u120 120),Z1657,Z1657⟩,⟨(R u82 Z2596 82),Z7060,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3619,Z7794,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z950 84),(R (R Z4797 u12 12) u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1734,(R Z5780 u120 120),Z1734,Z1734⟩,⟨(R Z2660 u99 99),Z7104,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z267,Z3885,Z267,Z267⟩,⟨(R u71 Z1161 71),(R (R Z4889 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1955,Z6715,Z1955,Z1955⟩,⟨(R u57 Z2939 57),(R Z7252 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4215,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,Z5301,Z1375,Z1375⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6849 u99 99),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3257,(R Z7454 u99 99),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z722 7),Z4587,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1581,(R (R Z5556 u107 107) u120 120),Z1581,Z1581⟩,⟨Z2441,(R Z6961 u28 28),Z2441,Z2441⟩,⟨Z3472,(R Z7712 u99 99),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1767,(R Z5820 u120 120),Z1767,Z1767⟩,⟨Z2683,(R Z7134 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3998 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1205 u20 20),(R (R Z4994 u78 78) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1990 7),Z6742,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z7280,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z4311,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R u84 Z1429 84),Z5371,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2212 u44 44),Z6872,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3322,Z7572,Z3322,Z3322⟩⟩,⟨⟨Z773,(R Z4662 u120 120),Z773,Z773⟩,⟨Z1602,(R Z5640 u120 120),Z1602,Z1602⟩,⟨(R u108 Z2486 108),(R Z6996 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3547,(R Z7745 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1056 117),(R (R Z4849 u12 12) u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1830,Z5958,Z1830,Z1830⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7161,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4028 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1265 121),(R (R Z5048 u78 78) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2035,Z6762,Z2035,Z2035⟩,⟨(R u121 Z3045 121),(R Z7346 u99 99),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4412 u120 120),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1479,Z5424,Z1479,Z1479⟩,⟨Z2336,Z6895,Z2336,Z2336⟩,⟨Z3378,(R Z7613 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4737 u12 12) u76 76) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1641,(R (R Z5679 u100 100) u107 107),Z1641,Z1641⟩,⟨(R u121 Z2535 121),Z7044,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,(R Z7769 u99 99),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3854,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u82 Z1114 82),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u117 Z1903 117),(R Z6266 u99 99),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2862 117),(R Z7195 u99 99),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4076 u78 78) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1326,(R Z5232 u120 120),Z1326,Z1326⟩,⟨(R Z2080 u120 120),Z6812,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3119,(R Z7413 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R Z650 u78 78),(R Z4518 u107 107),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u126 Z1544 126),Z5487,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2403,(R Z6922 u28 28),Z2403,Z2403⟩,⟨Z3428,(R Z7668 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u84 (R u82 Z901 82) 84),(R (R Z4771 u12 12) u76 76),(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨(R u1 Z1666 1),Z5727,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z7065,Z2619,Z2619⟩,⟨Z3633,(R Z7801 u99 99),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3694,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z4803 u12 12) u76 76),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1746,(R (R Z5793 u107 107) u120 120),Z1746,Z1746⟩,⟨(R Z2664 u99 99),Z7112,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨Z271,(R Z3939 u107 107),Z271,Z271⟩,⟨(R u71 Z1169 71),(R (R (R Z4895 u12 12) u76 76) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1965,(R Z6724 u99 99),Z1965,Z1965⟩,⟨(R u57 Z2946 57),(R Z7258 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4247,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R Z5310 u120 120),Z1384,Z1384⟩,⟨(R u108 Z2166 108),Z6854,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3261 u125 125),Z7463,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4610 u107 107) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1585,(R Z5584 u120 120),Z1585,Z1585⟩,⟨(R Z2450 u107 107),Z6970,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3500,Z7720,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3750,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1014 84),(R (R Z4832 u12 12) u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1773,Z5842,Z1773,Z1773⟩,⟨(R u84 Z2707 84),Z7139,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4006 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1210,(R Z5006 u78 78),Z1210,Z1210⟩,⟨(R u7 Z1996 7),Z6747,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7290,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z491 u78 78),Z4331,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u84 Z1438 84),Z5391,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),Z6881,(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨Z3339,(R Z7589 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z782,(R Z4683 u120 120),Z782,Z782⟩,⟨Z1606,(R Z5651 u120 120),Z1606,Z1606⟩,⟨(R u108 Z2491 108),Z7003,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3564,(R (R Z7749 u28 28) u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3792,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R (R Z4854 u12 12) u76 76),Z1076,Z1076⟩,⟨(R Z1839 u44 44),(R Z6002 u99 99),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7166,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4038 u12 12) u76 76) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),Z5201,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2042,Z6773,Z2042,Z2042⟩,⟨(R u121 Z3057 121),(R Z7356 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z609,Z4427,Z609,Z609⟩,⟨Z1487,Z5436,Z1487,Z1487⟩,⟨(R Z2345 u125 125),Z6900,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3385,Z7621,Z3385,Z3385⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R (R Z4741 u12 12) u76 76) u78 78),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1646,(R Z5691 u100 100),Z1646,Z1646⟩,⟨(R u121 Z2547 121),Z7048,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3609,(R Z7777 u99 99),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3861,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1129,(R (R (R Z4874 u12 12) u76 76) u107 107),Z1129,Z1129⟩,⟨Z1919,(R Z6410 u28 28),Z1919,Z1919⟩,⟨(R u117 Z2866 117),(R Z7217 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4091 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1341,Z5246,Z1341,Z1341⟩,⟨(R u57 Z2089 57),Z6823,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3209 126),Z7418,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z657,Z4532,Z657,Z657⟩,⟨Z1557,Z5498,Z1557,Z1557⟩,⟨Z2412,Z6926,Z2412,Z2412⟩,⟨Z3445,Z7677,Z3445,Z3445⟩⟩,⟨⟨(R u84 (R u82 Z905 82) 84),(R (R Z4776 u12 12) u76 76),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1680,(R Z5740 u120 120),Z1680,Z1680⟩,⟨Z2626,Z7074,Z2626,Z2626⟩,⟨Z3644,(R Z7818 u99 99),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1002 84),(R (R Z4808 u12 12) u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1758,(R Z5802 u107 107),Z1758,Z1758⟩,⟨Z2668,Z7122,Z2668,Z2668⟩⟩,⟨⟨Z296,(R (R (R Z3975 u12 12) u76 76) u78 78),Z296,Z296⟩,⟨(R u71 Z1175 71),(R (R (R Z4902 u12 12) u76 76) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1974 u118 118),Z6733,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2951 121),Z7267,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,Z4263,Z436,Z436⟩,⟨Z1389,(R Z5352 u100 100),Z1389,Z1389⟩,⟨Z2187,Z6861,Z2187,Z2187⟩,⟨(R u126 Z3294 126),(R Z7469 u99 99),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4618 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1590,Z5603,Z1590,Z1590⟩,⟨Z2454,Z6980,Z2454,Z2454⟩,⟨Z3506,(R (R Z7734 u28 28) u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R (R (R Z4838 u12 12) u76 76) u100 100),Z1023,Z1023⟩,⟨Z1788,(R Z5854 u120 120),Z1788,Z1788⟩,⟨(R u117 Z2761 117),(R Z7145 u99 99),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4014 u12 12) u76 76) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,(R (R Z5018 u78 78) u120 120),Z1222,Z1222⟩,⟨(R u71 Z2013 71),Z6753,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),(R Z7300 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4359 u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1464,(R Z5400 u120 120),Z1464,Z1464⟩,⟨(R (R Z2316 u46 46) u61 61),Z6886,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3353,(R Z7594 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z804,Z4689,Z804,Z804⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5658 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2498 108),(R Z7020 u99 99),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3570,(R Z7754 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u54 Z1092 54),(R (R (R Z4859 u12 12) u76 76) u107 107),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨Z2832,Z7180,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4043 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),Z5209,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2053,(R Z6786 u99 99),Z2053,Z2053⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7370 u99 99),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z625,Z4443,Z625,Z625⟩,⟨(R Z1497 u125 125),Z5459,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2380 126),(R Z6907 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3412,Z7637,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4745 u12 12) u76 76) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1653,(R Z5696 u100 100),Z1653,Z1653⟩,⟨Z2560,Z7056,Z2560,Z2560⟩,⟨Z3614,Z7784,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z4878 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1931,(R Z6550 u28 28),Z1931,Z1931⟩,⟨(R u54 Z2879 54),Z7232,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4111 u78 78) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1362 u28 28),(R (R Z5255 u100 100) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2100 57),(R Z6839 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7437 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z705,Z4548,Z705,Z705⟩,⟨Z1564,Z5515,Z1564,Z1564⟩,⟨Z2423,(R Z6936 u28 28),Z2423,Z2423⟩,⟨Z3451,(R Z7692 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z928,(R (R Z4782 u12 12) u76 76),Z928,Z928⟩,⟨(R u65 Z1703 65),(R Z5750 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z7079,Z2634,Z2634⟩,⟨Z3651,(R Z7825 u99 99),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,Z7848,(R u1 Z6 1)⟩,⟨Z943,(R (R Z4793 u12 12) u76 76),Z943,Z943⟩,⟨Z1724,Z5772,Z1724,Z1724⟩,⟨Z2646,(R Z7100 u99 99),Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z4884 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1951,Z6666,Z1951,Z1951⟩,⟨(R u54 Z2890 54),(R Z7249 u28 28),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u1 Z401 1),Z4199,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1370,(R Z5280 u107 107),Z1370,Z1370⟩,⟨(R u121 Z2128 121),(R Z6845 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3254,(R Z7448 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z716 7),(R Z4577 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1578,Z5536,Z1578,Z1578⟩,⟨Z2430,Z6941,Z2430,Z2430⟩,⟨Z3469,Z7706,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z4820 u12 12) u76 76),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1763,(R (R Z5815 u107 107) u120 120),Z1763,Z1763⟩,⟨Z2677,(R (R Z7130 u28 28) u99 99),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3990 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1196,(R Z4990 u78 78),Z1196,Z1196⟩,⟨(R u7 Z1984 7),Z6739,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R Z7275 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z464 u12 12),Z4291,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1421,Z5367,Z1421,Z1421⟩,⟨Z2207,(R Z6868 u99 99),Z2207,Z2207⟩,⟨Z3318,Z7478,Z3318,Z3318⟩⟩,⟨⟨Z754,Z4643,Z754,Z754⟩,⟨Z1598,Z5627,Z1598,Z1598⟩,⟨(R u108 Z2481 108),(R Z6993 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3524,(R (R Z7741 u28 28) u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1049 u53 53),(R (R (R (R Z4846 u12 12) u76 76) u100 100) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1824,(R Z5867 u120 120),Z1824,Z1824⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7155 u99 99),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4023 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),(R Z5042 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2031,Z6758,Z2031,Z2031⟩,⟨(R u57 Z3031 57),(R Z7325 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4391,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1473 u61 61),(R Z5416 u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2325,Z6892,Z2325,Z2325⟩,⟨Z3373,Z7607,Z3373,Z3373⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4734 u12 12) u76 76) u78 78),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1638,(R (R Z5673 u100 100) u107 107),Z1638,Z1638⟩,⟨(R u57 Z2509 57),Z7037,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,(R Z7766 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3839,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z1108 82),(R (R Z4866 u12 12) u76 76),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1899,Z6162,Z1899,Z1899⟩,⟨(R Z2848 u53 53),(R Z7192 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4063 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),Z5222,(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z6808 u28 28),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u108 Z3107 108),Z7383,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4496 u100 100),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u126 Z1535 126),Z5483,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2396 u78 78),Z6915,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3424,Z7654,Z3424,Z3424⟩⟩,⟨⟨(R u84 (R u82 Z892 82) 84),(R (R Z4768 u12 12) u76 76),(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨Z1658,Z5712,Z1658,Z1658⟩,⟨(R u82 Z2602 82),(R Z7061 u99 99),(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3620,(R Z7797 u99 99),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3690,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z952 84),(R (R Z4798 u12 12) u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1735,(R Z5787 u120 120),Z1735,Z1735⟩,⟨Z2661,Z7105,Z2661,Z2661⟩⟩,⟨⟨Z268,Z3886,Z268,Z268⟩,⟨(R u71 Z1163 71),(R (R (R Z4891 u12 12) u76 76) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1957,Z6716,Z1957,Z1957⟩,⟨(R u57 Z2940 57),(R Z7254 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4223,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,Z5302,Z1376,Z1376⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6850,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R Z3258 u125 125),Z7455,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4590 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1582,Z5571,Z1582,Z1582⟩,⟨Z2443,(R Z6964 u99 99),Z2443,Z2443⟩,⟨Z3473,(R Z7713 u99 99),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R Z4828 u12 12) u76 76),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1768,Z5827,Z1768,Z1768⟩,⟨Z2694,(R Z7135 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3999 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1206,(R (R Z4995 u78 78) u100 100),Z1206,Z1206⟩,⟨(R u7 Z1992 7),Z6743,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7281,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4315,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u84 Z1431 84),Z5376,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2280 108),Z6873,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3326,(R Z7578 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z774,(R Z4663 u120 120),Z774,Z774⟩,⟨Z1603,Z5642,Z1603,Z1603⟩,⟨(R u108 Z2487 108),(R Z6998 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3548,(R Z7746 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3776,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u117 Z1058 117),(R (R (R Z4850 u12 12) u76 76) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1831,Z5962,Z1831,Z1831⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7162,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z334,(R (R Z4030 u12 12) u76 76),Z334,Z334⟩,⟨(R u121 Z1268 121),(R (R Z5055 u78 78) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2036,Z6764,Z2036,Z2036⟩,⟨(R u121 Z3046 121),Z7347,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4415,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1481,Z5425,Z1481,Z1481⟩,⟨Z2339,Z6896,Z2339,Z2339⟩,⟨Z3380,(R Z7616 u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4738 u12 12) u76 76) u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1642,(R Z5680 u100 100),Z1642,Z1642⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7045,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3596,Z7770,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3858,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1116,(R (R (R Z4870 u12 12) u76 76) u107 107),Z1116,Z1116⟩,⟨(R u117 Z1905 117),Z6270,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2863 117),Z7196,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4079 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u82 Z1328 82),Z5234,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6813,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 Z3202 126),Z7415,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z651,Z4523,Z651,Z651⟩,⟨(R Z1547 u78 78),Z5493,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2404,Z6923,Z2404,Z2404⟩,⟨Z3430,Z7673,Z3430,Z3430⟩⟩,⟨⟨(R u84 (R u82 Z902 82) 84),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨(R u1 Z1672 1),Z5730,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,Z7066,Z2620,Z2620⟩,⟨Z3635,Z7809,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1755,(R Z5796 u107 107),Z1755,Z1755⟩,⟨(R Z2665 u99 99),(R Z7118 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z289,Z3947,Z289,Z289⟩,⟨(R u71 Z1171 71),(R (R Z4896 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1968,Z6725,Z1968,Z1968⟩,⟨(R u57 Z2947 57),Z7259,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4251,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1385,Z5321,Z1385,Z1385⟩,⟨(R u108 Z2173 108),(R Z6856 u99 99),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3263 u125 125),Z7465,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4611 u107 107) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1586,Z5586,Z1586,Z1586⟩,⟨Z2451,(R Z6972 u28 28),Z2451,Z2451⟩,⟨Z3501,Z7721,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3752,Z35,Z35⟩,⟨(R u84 Z1015 84),(R (R Z4833 u12 12) u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1777,Z5846,Z1777,Z1777⟩,⟨(R (R Z2713 u100 100) u120 120),Z7140,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4007 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1213 84),(R Z5007 u78 78),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1997 7),Z6748,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7297 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R Z4335 u107 107),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R Z1443 u76 76),Z5392,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6883,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3341,(R (R Z7590 u28 28) u99 99),Z3341,Z3341⟩⟩,⟨⟨(R Z783 u12 12),(R Z4684 u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1614,Z5652,Z1614,Z1614⟩,⟨(R u108 Z2493 108),Z7014,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3566,(R (R Z7751 u28 28) u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3822,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1079,(R (R (R Z4856 u12 12) u76 76) u120 120),Z1079,Z1079⟩,⟨(R Z1842 u44 44),Z6006,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2825,Z7170,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4039 u12 12) u76 76) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),Z5202,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2044,(R Z6783 u28 28),Z2044,Z2044⟩,⟨(R u121 Z3059 121),(R Z7357 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z611,Z4431,Z611,Z611⟩,⟨Z1490,Z5437,Z1490,Z1490⟩,⟨(R Z2346 u125 125),Z6902,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3386,Z7622,Z3386,Z3386⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R (R (R Z4742 u12 12) u76 76) u78 78) u107 107),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1649,(R Z5692 u100 100),Z1649,Z1649⟩,⟨(R u121 Z2548 121),Z7050,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,(R Z7779 u99 99),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3862,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1132 7),(R (R (R Z4875 u12 12) u76 76) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1924,Z6470,Z1924,Z1924⟩,⟨Z2868,Z7219,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z370 71),(R Z4095 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1355,(R (R Z5249 u100 100) u107 107),Z1355,Z1355⟩,⟨(R u57 Z2091 57),(R Z6829 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7427 u99 99),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z663,Z4536,Z663,Z663⟩,⟨Z1558,(R Z5500 u120 120),Z1558,Z1558⟩,⟨Z2413,Z6927,Z2413,Z2413⟩,⟨Z3446,(R Z7689 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u84 (R u82 Z906 82) 84),(R (R Z4777 u12 12) u76 76),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R u65 Z1692 65),Z5741,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2629,(R Z7075 u99 99),Z2629,Z2629⟩,⟨Z3645,(R Z7820 u99 99),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1003 84),(R (R (R Z4810 u12 12) u76 76) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1759 u100 100),(R (R Z5804 u107 107) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2669,Z7125,Z2669,Z2669⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z3982 u12 12) u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1182,(R (R Z4903 u12 12) u76 76),Z1182,Z1182⟩,⟨(R Z1975 u118 118),Z6735,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2952 121),Z7269,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,Z4271,Z440,Z440⟩,⟨Z1390,(R Z5355 u100 100),Z1390,Z1390⟩,⟨Z2200,(R Z6863 u99 99),Z2200,Z2200⟩,⟨(R u126 Z3302 126),(R Z7471 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4619 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1591,Z5606,Z1591,Z1591⟩,⟨Z2463,(R Z6982 u28 28),Z2463,Z2463⟩,⟨Z3517,(R Z7735 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3757,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,(R (R (R Z4839 u12 12) u76 76) u100 100),Z1025,Z1025⟩,⟨Z1791,Z5855,Z1791,Z1791⟩,⟨(R u117 Z2764 117),Z7149,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4015 u12 12) u76 76) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1225 84),(R (R Z5023 u78 78) u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2018 71),(R Z6754 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),Z7301,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4363,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5403,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6888,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3355,(R Z7595 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z4691,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1633,(R (R Z5660 u100 100) u120 120),Z1633,Z1633⟩,⟨(R u108 Z2499 108),(R Z7021 u99 99),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3572,(R Z7757 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z1103 82),(R (R Z4861 u12 12) u76 76),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1893,Z6054,Z1893,Z1893⟩,⟨Z2833,(R Z7181 u99 99),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4046 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1282,Z5211,Z1282,Z1282⟩,⟨Z2054,Z6787,Z2054,Z2054⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7371,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z637,Z4447,Z637,Z637⟩,⟨(R Z1498 u125 125),(R Z5461 u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2382 126),Z6909,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3413,(R (R Z7645 u28 28) u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4746 u12 12) u76 76) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1654,(R (R Z5699 u100 100) u120 120),Z1654,Z1654⟩,⟨(R (R Z2584 u18 18) u58 58),Z7057,(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,⟨Z3615,Z7785,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z4880 u12 12) u76 76) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u54 Z1934 54),(R Z6562 u28 28),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 Z2881 54),(R Z7238 u28 28),(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4112 u78 78) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R Z5256 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2115 121),(R Z6840 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7438,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4551,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1566,(R Z5518 u120 120),Z1566,Z1566⟩,⟨Z2424,Z6937,Z2424,Z2424⟩,⟨Z3452,(R Z7695 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z935,(R (R Z4783 u12 12) u76 76),Z935,Z935⟩,⟨(R u65 Z1704 65),(R Z5759 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2637,Z7080,Z2637,Z2637⟩,⟨Z3656,(R Z7826 u99 99),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33000 ok33000)
