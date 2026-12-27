import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s31266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441003) (lf 57349) (lf 57349)) (node (lf 10805813393) (lf 8265006121918684200988) (lf 10805813393) (lf 10805813393)) (node (lf 97926681079912863791333380) (lf 963870382929657910) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 136347898544234) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1155085) (lf 1026915282369413164) (lf 1155085) (lf 1155085)) (node (lf 11879620745) (lf 918828887084318764) (lf 11879620745) (lf 11879620745)) (node (lf 42336231399437) (lf 1035947767908483130) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 1130493677161185312) (lf 2056437) (lf 2056437))) (node (node (lf 29139004465171) (lf 918839886428602432) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 1116987273641803820) (lf 16040452267) (lf 16040452267)) (node (lf 1540295950055694358) (lf 1035933474525855808) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 3187075) (lf 7453232280287582666764) (lf 3187075) (lf 3187075))) (node (node (lf 87421711769747) (lf 125353654567012) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526453) (lf 8412697181293080428596) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664121374) (lf 8265105231896812109908) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244337))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 954848890023739420) (lf 12013854883) (lf 12013854883)) (node (lf 7822338331541218279556) (lf 1116992771199942710) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16712016101) (lf 1103492968507588616) (lf 16712016101) (lf 16712016101))) (node (node (lf 7527046280383705464964) (lf 1026919677798285323) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 32438747504683) (lf 864785693569187884) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989323) (lf 136347898544186) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 1130534359360454692) (lf 2007269) (lf 2007269))) (node (node (lf 10537312389) (lf 1026930672914726923) (lf 10537312389) (lf 10537312389)) (node (lf 11879686289) (lf 918833285130829876) (lf 11879686289) (lf 11879686289)) (node (lf 2040023) (lf 8412679177889687191624) (lf 2040023) (lf 2040023)) (node (lf 3195149) (lf 828750302432985110) (lf 3195149) (lf 3195149))) (node (node (lf 1279038238836817932) (lf 774704901707366428) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058205) (lf 1116991671688314932) (lf 12685058205) (lf 12685058205)) (node (lf 15101321437) (lf 1035944470984310868) (lf 15101321437) (lf 15101321437)) (lf 3244351))) (node (node (node (lf 9463472261) (lf 954848888546885643) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 9150611967044938924060) (lf 15369347237) (lf 15369347237)) (node (lf 7047028805) (lf 963880277192015930) (lf 7047028805) (lf 7047028805)) (node (lf 876589) (lf 1130531059214909452) (lf 876589) (lf 876589))) (node (node (lf 2214731789) (lf 981884783653765174) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 8486421102795223040044) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 8486421113790339317824) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 1130534359763107882) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671546515) (lf 963886877818667092) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 8412580087702768582708) (lf 1482805) (lf 1482805)) (node (lf 1558297154224209946) (lf 1117002667207360584) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211543) (lf 828752502127362080) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 8412526031313100505116) (lf 1302559) (lf 1302559)) (node (lf 11732696716321784971294) (lf 7527136373262611120182) (lf 11732696716321784971294) (lf 11732696716321784971294)) (node (lf 15504007363) (lf 1035945569153761366) (lf 15504007363) (lf 15504007363)) (lf 3178833))) (node (node (node (lf 1188989884648439812) (lf 819749693805658123) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12282355879) (lf 810742498040643628) (lf 12282355879) (lf 12282355879)) (node (lf 58829979639883) (lf 112158642372666) (lf 58829979639883) (lf 58829979639883)) (node (lf 17248936169) (lf 138001058545686) (lf 17248936169) (lf 17248936169))) (node (node (lf 1204243) (lf 119852807700491) (lf 1204243) (lf 1204243)) (node (lf 846773498580074636) (lf 963864886713696300) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1744981) (lf 963875880487796800) (lf 1744981) (lf 1744981)) (node (lf 2056381) (lf 1130534361507938372) (lf 2056381) (lf 2056381))) (node (node (lf 1319061) (lf 1008926169741606923) (lf 1319061) (lf 1319061)) (node (lf 828762948696850582) (lf 918833287144243252) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101304989) (lf 9150566957436944203852) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 999900283755282474) (lf 3244321) (lf 3244321))) (node (node (lf 14966579351) (lf 864776894657544220) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 7822338321638029361206) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 1026943867457142880) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391835)))) (node (node (node (node (lf 548869) (lf 3342703) (lf 548869) (lf 548869)) (node (lf 12953329809) (lf 9150449837458353291292) (lf 12953329809) (lf 12953329809)) (node (lf 125907840311491) (lf 8412697182392592056374) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755017) (lf 1130485978969063432) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000833945388945089052676) (lf 1116987273641295883) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15637717129) (lf 1026915279751823404) (lf 15637717129) (lf 15637717129)) (node (lf 630797) (lf 1026943867054456890) (lf 630797) (lf 630797)) (node (lf 2056439) (lf 134702523744288) (lf 2056439) (lf 2056439))) (node (node (lf 46731190509573) (lf 1026926274868150279) (lf 46731190509573) (lf 46731190509573)) (node (lf 11215908654132681342992) (lf 7084369478396991160372) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 2023639) (lf 105561572851776) (lf 2023639) (lf 2023639)) (node (lf 3260675) (lf 909828289194442764) (lf 3260675) (lf 3260675))) (node (node (lf 711654513434574986) (lf 125353654730852) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 16711622837) (lf 981883683269722164) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195679) (lf 8265123246295321624660) (lf 123710025195679) (lf 123710025195679)) (lf 3375413))) (node (node (node (lf 873787397950750852) (lf 3416479) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 55528894275619) (lf 963856089278496796) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503794371) (lf 918839882200645690) (lf 15503794371) (lf 15503794371)) (node (lf 16712016073) (lf 1130531058946473992) (lf 16712016073) (lf 16712016073))) (node (node (lf 1187979) (lf 98963160465419) (lf 1187979) (lf 1187979)) (node (lf 90067113590792198824411146) (lf 7822320301741961707564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 8043681241621995257920) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 138001058676774) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295408773) (lf 963882479772155980) (lf 14295408773) (lf 14295408773)) (node (lf 1466419) (lf 1008905279020417076) (lf 1466419) (lf 1466419)) (node (lf 16711852233) (lf 963880279876485192) (lf 16711852233) (lf 16711852233)) (node (lf 3326221) (lf 999900282413105174) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638235) (lf 7895981168451274506268) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362559535) (lf 900819985864540214) (lf 4362559535) (lf 4362559535)) (node (lf 15101304993) (lf 8412697199984778100822) (lf 15101304993) (lf 15101304993)) (lf 3408193))) (node (node (node (lf 11074117765) (lf 1008892084880637963) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 85770363551772) (lf 99517413499013) (lf 99517413499013)) (node (lf 1477237857281671176) (lf 1035937872303685690) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1957999) (lf 1130494775867523092) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 1026920779927552054) (lf 3288473609) (lf 3288473609)) (node (lf 3288702989) (lf 7896161321232462676012) (lf 3288702989) (lf 3288702989)) (node (lf 5839151171) (lf 7896161332227578953792) (lf 5839151171) (lf 5839151171)) (node (lf 1117028512710705334) (lf 1130514568956166192) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14429905047) (lf 116557561544788) (lf 14429905047) (lf 14429905047)) (node (lf 169328347742228) (lf 864790092957876276) (lf 169328347742228) (lf 169328347742228)) (node (lf 120410684874907) (lf 9150539935839179931724) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 828753601907441700) (lf 3326231) (lf 3326231))) (node (node (lf 6375612447) (lf 810733703289798684) (lf 6375612447) (lf 6375612447)) (node (lf 106115288670369) (lf 8265006136212335362102) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047258211) (lf 8412724223781565628506) (lf 7047258211) (lf 7047258211)) (lf 3342673))) (node (node (node (lf 13490069641) (lf 94567328596012) (lf 13490069641) (lf 13490069641)) (node (lf 1035927981531652258) (lf 7084369473998944649260) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233317385855918090) (lf 1035944469373550650) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140753462165680) (lf 1130531059885998102) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 1812127763) (lf 125353654517818) (lf 1812127763) (lf 1812127763)) (node (lf 401455) (lf 9150566939844758159404) (lf 401455) (lf 401455)) (node (lf 1531270608053633044) (lf 8412697187890150195264) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007261) (lf 1130534361910591562) (lf 2007261) (lf 2007261))) (node (node (lf 1319049) (lf 1117012563684425818) (lf 1319049) (lf 1319049)) (node (lf 1107986675685179542) (lf 8265096207105371308084) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1826911) (lf 9150593979034708475980) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 8560289142783976652842) (lf 3227941) (lf 3227941))) (node (node (lf 53328528777233) (lf 981870486714007580) (lf 53328528777233) (lf 53328528777233)) (node (lf 1728707) (lf 8486421108292781178934) (lf 1728707) (lf 1728707)) (node (lf 61029942616163) (lf 1117015860944126048) (lf 61029942616163) (lf 61029942616163)) (lf 3211615)))) (node (node (node (node (lf 548899) (lf 3424627) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 8486403079600620503068) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 8412724203990356328502) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608659657) (lf 1103473177297993736) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 112710479126669) (lf 819754091852234763) (lf 112710479126669) (lf 112710479126669)) (node (lf 15637880969) (lf 7379562415175108132908) (lf 15637880969) (lf 15637880969)) (node (lf 112713499443340) (lf 123153758814266) (lf 112713499443340) (lf 112713499443340)) (node (lf 2056419) (lf 1130531060557086752) (lf 2056419) (lf 2056419))) (node (node (lf 10182981046450943836164) (lf 105560230330375) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11879702701) (lf 7896026217641687826484) (lf 11879702701) (lf 11879702701)) (node (lf 14430150857) (lf 918844282260521032) (lf 14430150857) (lf 14430150857)) (node (lf 3383707) (lf 828750302298767380) (lf 3383707) (lf 3383707))) (node (node (lf 981871590588432522) (lf 126452293746699) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 2039993) (lf 9150593965840568942644) (lf 2039993) (lf 2039993)) (node (lf 8265145767599913156766) (lf 8412724220483030745172) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3522869))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 8486484144393913319452) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503909059) (lf 1008911876090232890) (lf 15503909059) (lf 15503909059)) (node (lf 7181459499) (lf 1130491476795719692) (lf 7181459499) (lf 7181459499))) (node (node (lf 1302667) (lf 98964502642699) (lf 1302667) (lf 1302667)) (node (lf 783720904639398026) (lf 900814490588217388) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 900825485704495168) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 1130531060959739942) (lf 8523800679) (lf 8523800679))) (node (node (lf 117110136283269) (lf 1035940071326973963) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187603) (lf 1116991671687921716) (lf 3557187603) (lf 3557187603)) (node (lf 1843401) (lf 1008916274808094792) (lf 1843401) (lf 1843401)) (node (lf 3260687) (lf 828752501724708890) (lf 3260687) (lf 3260687))) (node (node (lf 121506840682637) (lf 8486276978811053899804) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362526751) (lf 981884780365168694) (lf 4362526751) (lf 4362526751)) (node (lf 6913040483) (lf 8412724221582542372950) (lf 6913040483) (lf 6913040483)) (lf 3547567))) (node (node (node (lf 13221798021) (lf 85769020735499) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 7084360466799689891884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1908937) (lf 954875276826345530) (lf 1908937) (lf 1908937)) (node (lf 69826438291535) (lf 1130525562193559572) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 401425) (lf 100064014286859) (lf 401425) (lf 401425)) (node (lf 95119232770189) (lf 954857686116761644) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 8486457142587358347328) (lf 14698586323) (lf 14698586323)) (node (lf 25233924214) (lf 138002266783818) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805764245) (lf 981902372551442443) (lf 10805764245) (lf 10805764245)) (node (lf 9002839869819446395028) (lf 8486403092794760036404) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224362949183415074970) (lf 8412679180088710447180) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375389) (lf 882806693175001126) (lf 3375389) (lf 3375389))) (node (node (lf 253975) (lf 7527091322972686172188) (lf 253975) (lf 253975)) (node (lf 1153027620096835744) (lf 9150449851752004452406) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 57731139018789) (lf 1026940568922259546) (lf 57731139018789) (lf 57731139018789)) (lf 3490133))) (node (node (node (lf 106507) (lf 954857688331354156) (lf 106507) (lf 106507)) (node (lf 15637733541) (lf 7896026213243641315372) (lf 15637733541) (lf 15637733541)) (node (lf 120410282221763) (lf 981902372551442490) (lf 120410282221763) (lf 120410282221763)) (node (lf 974947) (lf 1130494776270176282) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 9329000506) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 9150593961442522431532) (lf 7449468971) (lf 7449468971)) (node (lf 14832804037) (lf 8412724209487914467392) (lf 14832804037) (lf 14832804037)) (node (lf 8523735135) (lf 828747002958528520) (lf 8523735135) (lf 8523735135))) (node (node (lf 1269787) (lf 1035951066443415563) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 954862085505450036) (lf 12416639157) (lf 12416639157)) (node (lf 53332690034719) (lf 9150611993433217990732) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227943) (lf 909834889216999492) (lf 3227943) (lf 3227943))) (node (node (lf 87046201075363972919820304) (lf 85769020981276) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1613893) (lf 8043735279319965663286) (lf 1613893) (lf 1613893)) (node (lf 15638257891) (lf 9150621013826612281444) (lf 15638257891) (lf 15638257891)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 8412634117704157593628) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 9150611981338590085174) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016103) (lf 1130500272620437512) (lf 16712016103) (lf 16712016103))) (node (node (lf 112711552835717) (lf 954862082686615563) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044936279761125512) (lf 8043645201829859950636) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1695823) (lf 125352782102586) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 1130500274499485732) (lf 1859763) (lf 1859763))) (node (node (lf 14295408787) (lf 105561572507659) (lf 14295408787) (lf 14295408787)) (node (lf 12953460909) (lf 819754095341912116) (lf 12953460909) (lf 12953460909)) (node (lf 16711950551) (lf 8486457146985404858440) (lf 16711950551) (lf 16711950551)) (node (lf 3260681) (lf 1044936278552674324) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 8456585227) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559221) (lf 9150611980239078457396) (lf 12953559221) (lf 12953559221)) (node (lf 1004422578034032798) (lf 8486529211176512684116) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3440955))) (node (node (node (lf 4630618117) (lf 810733698323546123) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565667) (lf 9150593952646429409308) (lf 125905692565667) (lf 125905692565667)) (node (lf 126458200129730) (lf 1116998268757737530) (lf 126458200129730) (lf 126458200129730)) (node (lf 58830516477995) (lf 1130500272888872972) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695919) (lf 864791188308672523) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 7896125292435443646508) (lf 1417261) (lf 1417261)) (node (lf 12396644405983100600336) (lf 7896125303430559924288) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 7986798647) (lf 1130511270018580522) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777031044682629126) (lf 112158642372615) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12148170899) (lf 7822284277342989189172) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 1035937872572366920) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 999900282681540634) (lf 3195157) (lf 3195157))) (node (node (lf 8117414157133615939732) (lf 6715425576528734748700) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8523309111) (lf 100062672142390) (lf 8523309111) (lf 8523309111)) (node (lf 6913024035) (lf 8486529212276024311894) (lf 6913024035) (lf 6913024035)) (lf 3490121))) (node (node (node (lf 1122313) (lf 85770362912779) (lf 1122313) (lf 1122313)) (node (lf 10847144912192639614982) (lf 8043591158634331406380) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638012041) (lf 1026932871938015290) (lf 15638012041) (lf 15638012041)) (node (lf 13503584176538181550126) (lf 1130493676490096662) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10805715081) (lf 112155286781963) (lf 10805715081) (lf 10805715081)) (node (lf 846773498580123812) (lf 8412679162496524402732) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14430134467) (lf 8043744292016778559552) (lf 14430134467) (lf 14430134467)) (node (lf 9445854497302812360888) (lf 138004280049768) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805764233) (lf 1035945568885194763) (lf 10805764233) (lf 10805764233)) (node (lf 3691405335) (lf 7896125296833490157620) (lf 3691405335) (lf 3691405335)) (node (lf 14832853197) (lf 963882478899740748) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 1071957877524906022) (lf 3490077) (lf 3490077))) (node (node (lf 10805829783) (lf 8412535038512355262492) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 8412616117599299239990) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 1117012562409242714) (lf 125909316706469) (lf 125909316706469)) (lf 3424599))) (node (node (node (lf 1155211) (lf 1008900880973791243) (lf 1155211) (lf 1155211)) (node (lf 12416508041) (lf 819749697295401004) (lf 12416508041) (lf 12416508041)) (node (lf 981897982089117834) (lf 117654858416186) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811059) (lf 1130514567479771162) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 9329164346) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 9150611975841031946284) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 8486529200181396406336) (lf 1761367) (lf 1761367)) (node (lf 2105569) (lf 828743704692031500) (lf 2105569) (lf 2105569))) (node (node (lf 85231410240267290920763402) (lf 123153758814219) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184567) (lf 8486466143189543338036) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909938767) (lf 1117004865827848268) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244331) (lf 1071967774337515594) (lf 3244331) (lf 3244331))) (node (node (lf 123705863954589) (lf 7527136358968959959068) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042054213) (lf 954863183674900534) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638257831) (lf 1117018060370149476) (lf 15638257831) (lf 15638257831)) (lf 3391845))))) (node (node (node (node (node (lf 90117) (lf 3457387) (lf 90117) (lf 90117)) (node (lf 12953329821) (lf 8412580074508629049372) (lf 12953329821) (lf 12953329821)) (node (lf 117111478853827) (lf 9150548930943806783542) (lf 117111478853827) (lf 117111478853827)) (node (lf 1908841) (lf 1130480481410842632) (lf 1908841) (lf 1908841))) (node (node (lf 24740152582149) (lf 1035922479140667403) (lf 24740152582149) (lf 24740152582149)) (node (lf 15637815461) (lf 954857684640153644) (lf 15637815461) (lf 15637815461)) (node (lf 5167996941) (lf 119853881704506) (lf 5167996941) (lf 5167996941)) (node (lf 2007267) (lf 1130494776672829472) (lf 2007267) (lf 2007267))) (node (node (lf 46731190509587) (lf 954868679756480519) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452263) (lf 94566456573996) (lf 16040452263) (lf 16040452263)) (node (lf 1761491) (lf 9150620994035402981440) (lf 1761491) (lf 1761491)) (node (lf 3195139) (lf 828755799320117260) (lf 3195139) (lf 3195139))) (node (node (lf 120407194837147) (lf 1117018059967332363) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526453) (lf 8486484157588052852788) (lf 12953526453) (lf 12953526453)) (node (lf 105785658223678075989245982) (lf 8486466160781729382484) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3260721))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 954848891365916700) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 100064014712886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241481) (lf 1130514566271811592) (lf 15638241481) (lf 15638241481))) (node (node (lf 7527046286980976582794) (lf 1026919680415924276) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 58827831877675) (lf 9150449846254446313516) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 7527172407557188288576) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 1130496976098770982) (lf 2007253) (lf 2007253))) (node (node (lf 12147990677) (lf 1035937872303685643) (lf 12147990677) (lf 12147990677)) (node (lf 1581233) (lf 954862082686664756) (lf 1581233) (lf 1581233)) (node (lf 15101239497) (lf 8486466154184659615816) (lf 15101239497) (lf 15101239497)) (node (lf 3244301) (lf 828753600967917590) (lf 3244301) (lf 3244301))) (node (node (lf 1279039888305586188) (lf 7084324429206577840156) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12684992669) (lf 98964503085108) (lf 12684992669) (lf 12684992669)) (node (lf 17248821471) (lf 116556689129556) (lf 17248821471) (lf 17248821471)) (lf 3277119))) (node (node (node (lf 11074084997) (lf 963856087935844363) (lf 11074084997) (lf 11074084997)) (node (lf 12148056197) (lf 1026906485403975708) (lf 12148056197) (lf 12148056197)) (node (lf 4899512329) (lf 981894675969933370) (lf 4899512329) (lf 4899512329)) (node (lf 827469) (lf 1130534357749841932) (lf 827469) (lf 827469))) (node (node (lf 3288473613) (lf 1008906378532012043) (lf 3288473613) (lf 3288473613)) (node (lf 3020251173) (lf 918828889097732140) (lf 3020251173) (lf 3020251173)) (node (lf 5839167571) (lf 918839884214009920) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 138001058758704) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 981901273039798283) (lf 12282159251) (lf 12282159251)) (node (lf 169328347856932) (lf 8486367063997741006900) (lf 169328347856932) (lf 169328347856932)) (node (lf 1558295504352788506) (lf 8265096220299510841420) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227927) (lf 828753601639006240) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 8486313007608072929308) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 7822284278442500816950) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 1035945570495938646) (lf 15504007331) (lf 15504007331)) (lf 3211601))) (node (node (node (lf 1188989885118226438) (lf 819749699509993516) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 15503646887) (lf 9150395803058917769260) (lf 15503646887) (lf 15503646887)) (node (lf 58829979607107) (lf 981901273039798330) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040927409) (lf 1103489670912180246) (lf 16040927409) (lf 16040927409))) (node (node (lf 1543675923) (lf 119856096297018) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 8265123224305089069100) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 9150548936441364922432) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105589) (lf 1103503968053215306) (lf 2105589) (lf 2105589))) (node (node (lf 1220745) (lf 1008926172627337306) (lf 1220745) (lf 1220745)) (node (lf 1107986675685277862) (lf 9150503893848021368884) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14832804045) (lf 981896877409255500) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 1044936280029069354) (lf 3277089) (lf 3277089))) (node (node (lf 999887088878043286) (lf 900805692213379100) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 14161584323) (lf 7896125297933001785398) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 9150612004428334268512) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3440987)))) (node (node (node (node (lf 286731) (lf 3482023) (lf 286731) (lf 286731)) (node (lf 15101075617) (lf 864776898818342940) (lf 15101075617) (lf 15101075617)) (node (lf 125908377182403) (lf 981884781439172662) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500738633) (lf 1130488177992351752) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017446539126980612) (lf 1116987274916986924) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589961) (lf 94565114003500) (lf 12416589961) (lf 12416589961)) (node (lf 112713566560397) (lf 1035951066443415610) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 138001058627616) (lf 2023651) (lf 2023651))) (node (node (lf 46732801187861) (lf 1026926274868150283) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369121227842879504) (lf 7379517383576880857140) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1761431) (lf 1116998269160849472) (lf 1761431) (lf 1761431)) (node (lf 3293443) (lf 999900281742016524) (lf 3293443) (lf 3293443))) (node (node (lf 8043492070650799079562) (lf 126450951569419) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581241) (lf 8412724202890844700724) (lf 1581241) (lf 1581241)) (node (lf 122610245099727) (lf 8412697198885266473044) (lf 122610245099727) (lf 122610245099727)) (lf 3391797))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 963856090620674076) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503843529) (lf 954868679756480570) (lf 15503843529) (lf 15503843529)) (node (lf 7449960523) (lf 1130534357481406472) (lf 7449960523) (lf 7449960523))) (node (node (lf 1302673) (lf 98965375500340) (lf 1302673) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 8265042159511796252716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 8265042170506912530496) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 1103489671985922086) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295670933) (lf 981896878281670732) (lf 14295670933) (lf 14295670933)) (node (lf 3691421747) (lf 1026919677798334516) (lf 3691421747) (lf 3691421747)) (node (lf 1745097) (lf 8265123239698251857992) (lf 1745097) (lf 1745097)) (node (lf 3162383) (lf 1044936278686892054) (lf 3162383) (lf 3162383))) (node (node (lf 86322065875085) (lf 8043555121041219354652) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362559519) (lf 918834384642457654) (lf 4362559519) (lf 4362559519)) (node (lf 17248821409) (lf 981902373625217110) (lf 17248821409) (lf 17248821409)) (lf 3440961))) (node (node (node (lf 13221601413) (lf 1026906483658555403) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 1116978477951549468) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646789) (lf 109958276907066) (lf 1646789) (lf 1646789)) (node (lf 69826438324327) (lf 1130496974890811412) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 139273) (lf 100062672109575) (lf 139273) (lf 139273)) (node (lf 3020201997) (lf 8043735273822407524396) (lf 3020201997) (lf 3020201997)) (node (lf 5839151123) (lf 8043735284817523802176) (lf 5839151123) (lf 5839151123)) (node (lf 2039929) (lf 1130525564072607792) (lf 2039929) (lf 2039929))) (node (node (lf 118209782145171) (lf 1117009263874179083) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517816152213) (lf 8043681235024925491252) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029675210) (lf 954875279644983372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162395) (lf 1044936279626416164) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 819740897981153308) (lf 2080595991) (lf 2080595991)) (node (lf 869298094524989600) (lf 8412580088802280210486) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 6778806309) (lf 1008926170412744794) (lf 6778806309) (lf 6778806309)) (lf 3375445))) (node (node (node (lf 13490069641) (lf 900814492802809900) (lf 13490069641) (lf 13490069641)) (node (lf 11879637157) (lf 7379517379178834346028) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385788735498) (lf 116555346772026) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15973810352) (lf 1130534358420930582) (lf 15973810352) (lf 15973810352))) (node (node (lf 3422773267) (lf 126450682773515) (lf 3422773267) (lf 3422773267)) (node (lf 7449485359) (lf 981879285223211052) (lf 7449485359) (lf 7449485359)) (node (lf 186922681532436) (lf 981890278997311552) (lf 186922681532436) (lf 186922681532436)) (node (lf 2007229) (lf 1130531064717836382) (lf 2007229) (lf 2007229))) (node (node (lf 1515681) (lf 119855223881739) (lf 1515681) (lf 1515681)) (node (lf 1107986125593821334) (lf 8412670159695316156468) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690034775) (lf 1008918475173527628) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309861) (lf 8781650071668893925418) (lf 3309861) (lf 3309861))) (node (node (lf 53330676293661) (lf 1008892084880883740) (lf 53330676293661) (lf 53330676293661)) (node (lf 1859779) (lf 918834386655871030) (lf 1859779) (lf 1859779)) (node (lf 61029942616103) (lf 123153758896224) (lf 61029942616103) (lf 61029942616103)) (lf 3277151)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506547) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 900805694495195164) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 1008906379203444790) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257893) (lf 1130494775062216712) (lf 15638257893) (lf 15638257893))) (node (node (lf 112711552868493) (lf 98959939239947) (lf 112711552868493) (lf 112711552868493)) (node (lf 828759099600830600) (lf 7527136367765052981292) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 120960038027404) (lf 1035953265466703930) (lf 120960038027404) (lf 120960038027404)) (node (lf 2056403) (lf 1130534359092019232) (lf 2056403) (lf 2056403))) (node (node (lf 10182981059645083369476) (lf 105560230330379) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953460911) (lf 8043600170231632674868) (lf 12953460911) (lf 12953460911)) (node (lf 16711868629) (lf 9150503904843137646664) (lf 16711868629) (lf 16711868629)) (node (lf 3178761) (lf 828753600833699860) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 136347495776267) (lf 1286173) (lf 1286173)) (node (lf 3959840811) (lf 1008905281033994292) (lf 3959840811) (lf 3959840811)) (node (lf 1008928926708973726) (lf 1008922871877861460) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3359031))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 981870487788011548) (lf 11611185315) (lf 11611185315)) (node (lf 15503909071) (lf 1026926274868150330) (lf 15503909071) (lf 15503909071)) (node (lf 7181262891) (lf 1130493675819008012) (lf 7181262891) (lf 7181262891))) (node (node (lf 1695883) (lf 100059450884103) (lf 1695883) (lf 1695883)) (node (lf 95669055742090) (lf 9150485875051465343020) (lf 95669055742090) (lf 95669055742090)) (node (lf 6510207049) (lf 9150485886046581620800) (lf 6510207049) (lf 6510207049)) (node (lf 8523800663) (lf 1130534359494672422) (lf 8523800663) (lf 8523800663))) (node (node (lf 7822230220957683957892) (lf 112159515033676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959873587) (lf 98964502691892) (lf 3959873587) (lf 3959873587)) (node (lf 2040033) (lf 1026930673317609544) (lf 2040033) (lf 2040033)) (node (lf 3293455) (lf 828753601236353050) (lf 3293455) (lf 3293455))) (node (node (lf 103914386137229) (lf 774704904928591900) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523358263) (lf 1008906378532044854) (lf 8523358263) (lf 8523358263)) (node (lf 7181475939) (lf 1008923971389489238) (lf 7181475939) (lf 7181475939)) (lf 3195205))) (node (node (node (lf 73735) (lf 85771235967004) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 7379508371979579588652) (lf 1368103) (lf 1368103)) (node (lf 1646729) (lf 963882476215304250) (lf 1646729) (lf 1646729)) (node (lf 69826438291503) (lf 1130534358286712852) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9731940489) (lf 105557411708939) (lf 9731940489) (lf 9731940489)) (node (lf 103915460059277) (lf 9150539918246993887276) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916739) (lf 954868681233039424) (lf 14295916739) (lf 14295916739)) (node (lf 25233924200) (lf 134705074077790) (lf 25233924200) (lf 25233924200))) (node (node (lf 10134659209) (lf 981902375839809622) (lf 10134659209) (lf 10134659209)) (node (lf 9002857884217955877012) (lf 900818888634728500) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956382669815962) (lf 8486466156383682871372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391773) (lf 909828290939273254) (lf 3391773) (lf 3391773))) (node (node (lf 6375596055) (lf 7822239228152575868956) (lf 6375596055) (lf 6375596055)) (node (lf 1153027619828400288) (lf 864791192469504054) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6778560549) (lf 9150612001129799385178) (lf 6778560549) (lf 6778560549)) (lf 3539285))) (node (node (node (lf 221195) (lf 963864884028997643) (lf 221195) (lf 221195)) (node (lf 12416589991) (lf 8264961094718503436332) (lf 12416589991) (lf 12416589991)) (node (lf 8043708269824413548682) (lf 1008923970718318650) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974931) (lf 1130496975293464602) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 136347495383051) (lf 12013707411) (lf 12013707411)) (node (lf 385063) (lf 1008900882987483180) (lf 385063) (lf 385063)) (node (lf 14295802005) (lf 8486511185782886891584) (lf 14295802005) (lf 14295802005)) (node (lf 1720444884563640414) (lf 828753600028393480) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 50029725442067) (lf 123152416636939) (lf 50029725442067) (lf 50029725442067)) (node (lf 136901614297269) (lf 8043744285419708792884) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825498701911) (lf 1026932873683042380) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 1044942878038360132) (lf 3260711) (lf 3260711))) (node (node (lf 10625756967207516225552) (lf 1116978477548388380) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55530236715075) (lf 8265096208204882935862) (lf 55530236715075) (lf 55530236715075)) (node (lf 16040927463) (lf 1035953267077333092) (lf 16040927463) (lf 16040927463)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 918820093004709916) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 1026920779055136822) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712016101) (lf 134702523547656) (lf 16712016101) (lf 16712016101))) (node (node (lf 112711552966797) (lf 963869282075574283) (lf 112711552966797) (lf 112711552966797)) (node (lf 1044936280432230536) (lf 8265006130714777223212) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 647243) (lf 1117019159478976570) (lf 647243) (lf 647243)) (node (lf 1728691) (lf 138001058660388) (lf 1728691) (lf 1728691))) (node (node (lf 99516339626131) (lf 963880277192015879) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686289) (lf 819754096684089396) (lf 11879686289) (lf 11879686289)) (node (lf 1843415) (lf 954873079279550536) (lf 1843415) (lf 1843415)) (node (lf 3293449) (lf 8191264177221939052564) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 9329164394) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559213) (lf 1026919679543509044) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1026937270387376212) (lf 1843297) (lf 1843297)) (lf 3473723))) (node (node (node (lf 2483200005) (lf 819740897712504843) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436579) (lf 1008892086894460956) (lf 125906229436579) (lf 125906229436579)) (node (lf 126458200178888) (lf 105561572507706) (lf 126458200178888) (lf 126458200178888)) (node (lf 13355938164155175485482) (lf 138001058463756) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 927837191354318986) (lf 918834388870463542) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 26941055131685) (lf 8043699245025388494892) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513252360850833424) (lf 8043699256020504772672) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 7986667575) (lf 1130514568553513002) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044238822162438) (lf 112158642372619) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12282388643) (lf 7896071253637961613364) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 1035937873914544200) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 1044936278955327514) (lf 3227925) (lf 3227925))) (node (node (lf 8117414157133615939724) (lf 810733698726395932) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523309087) (lf 1116992771199549494) (lf 8523309087) (lf 8523309087)) (node (lf 15504023779) (lf 1026938369899003990) (lf 15504023779) (lf 15504023779)) (lf 3162443))) (node (node (node (lf 1188959098322862084) (lf 85771236130844) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144912193109417990) (lf 8264952087519248678956) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1663051) (lf 1035940071326974010) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 1130494776001740822) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456905) (lf 112159514787898) (lf 11879456905) (lf 11879456905)) (node (lf 792728653582860428) (lf 8486466138791496826924) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 8265105220901695832128) (lf 14430134419) (lf 14430134419)) (node (lf 2056411) (lf 138004682702958) (lf 2056411) (lf 2056411))) (node (node (lf 1319063) (lf 117654858416139) (lf 1319063) (lf 1319063)) (node (lf 30239992635415) (lf 8043699249423435006004) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853149) (lf 8265123241897275113548) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 828759099868315690) (lf 3522845) (lf 3522845))) (node (node (lf 14966595743) (lf 8486322014807327686684) (lf 14966595743) (lf 14966595743)) (node (lf 5570601027) (lf 900819988146356278) (lf 5570601027) (lf 5570601027)) (node (lf 128108474179749) (lf 119855224012890) (lf 128108474179749) (lf 128108474179749)) (lf 3473751))) (node (node (node (lf 1269899) (lf 1008900883859898412) (lf 1269899) (lf 1269899)) (node (lf 15637880999) (lf 819749698637578284) (lf 15637880999) (lf 15637880999)) (node (lf 1679437) (lf 1117010363385823290) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 1130525562596212762) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 900825483422728203) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 1026915281496997932) (lf 11879702695) (lf 11879702695)) (node (lf 1540295950055694418) (lf 1026926275271098432) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 2105537) (lf 828747003226963980) (lf 2105537) (lf 2105537))) (node (node (lf 85232590831888008332066826) (lf 123154631475296) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515703) (lf 963869283418030132) (lf 1515703) (lf 1515703)) (node (lf 69825364451415) (lf 112158642618444) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260715) (lf 1071978769453793374) (lf 3260715) (lf 3260715))) (node (node (lf 12953329823) (lf 7822284264148849655836) (lf 12953329823) (lf 12953329823)) (node (lf 55530236715013) (lf 954863185017077814) (lf 55530236715013) (lf 55530236715013)) (node (lf 16040911075) (lf 1117019159479009382) (lf 16040911075) (lf 16040911075)) (lf 3359079))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 15100813469) (lf 8486367050803601473564) (lf 15100813469) (lf 15100813469)) (node (lf 125907571876035) (lf 963870384271835190) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755045) (lf 1130484879457419272) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42334217805837) (lf 1035922481624170540) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416491657) (lf 981879282807029804) (lf 12416491657) (lf 12416491657)) (node (lf 630853) (lf 1117012562409111610) (lf 630853) (lf 630853)) (node (lf 2007251) (lf 1130496975696117792) (lf 2007251) (lf 2007251))) (node (node (lf 46732801122323) (lf 954868679756480523) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 1116987274044571692) (lf 1450033) (lf 1450033)) (node (lf 1827031) (lf 1035933475868033088) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 8191120057635816423436) (lf 3227907) (lf 3227907))) (node (node (lf 120407060603027) (lf 125352782102535) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184565) (lf 981883681927544884) (lf 136902151184565) (lf 136902151184565)) (node (lf 123710025195735) (lf 963886875604074580) (lf 123710025195735) (lf 123710025195735)) (lf 3309873))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 8043744272225569259548) (lf 15235113123) (lf 15235113123)) (node (lf 8412670170696942895236) (lf 1116992771602710582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2040041) (lf 1103503963624030216) (lf 2040041) (lf 2040041))) (node (node (lf 7527046286980775231620) (lf 1035926877187244043) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 32438747488291) (lf 864785694911365164) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449862223) (lf 7822320312737077985344) (lf 7449862223) (lf 7449862223)) (node (lf 2007221) (lf 1130500274633703462) (lf 2007221) (lf 2007221))) (node (node (lf 14295474325) (lf 109958276907015) (lf 14295474325) (lf 14295474325)) (node (lf 1450129) (lf 963869282075623476) (lf 1450129) (lf 1450129)) (node (lf 16711950549) (lf 963880278534307912) (lf 16711950549) (lf 16711950549)) (node (lf 3260685) (lf 882806692101259286) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397525) (lf 7379472334386467536924) (lf 88521223397525) (lf 88521223397525)) (node (lf 864795044384964764) (lf 1116991672091082804) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321377) (lf 1117009264277127252) (lf 15101321377) (lf 15101321377)) (lf 3309887))) (node (node (node (lf 13221568645) (lf 963856091493089308) (lf 13221568645) (lf 13221568645)) (node (lf 15369412773) (lf 1035913684658733084) (lf 15369412773) (lf 15369412773)) (node (lf 57729259970569) (lf 1008916274136809530) (lf 57729259970569) (lf 57729259970569)) (node (lf 827437) (lf 1130485979774369812) (lf 827437) (lf 827437))) (node (node (lf 139277) (lf 1026920777309929479) (lf 139277) (lf 139277)) (node (lf 26941055082509) (lf 9150503889449974857772) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 9150503900445091135552) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 1103489672657010736) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 1026937269984591883) (lf 14429642899) (lf 14429642899)) (node (lf 169328347856916) (lf 864790091615698996) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245066955) (lf 8412670172889455689804) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 828755800662294560) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 810733701947621404) (lf 2214846487) (lf 2214846487)) (node (lf 4362477601) (lf 7896071254737473241142) (lf 4362477601) (lf 4362477601)) (node (lf 1035953273856082082) (lf 117656200757334) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3244369))) (node (node (node (lf 1122437) (lf 94561892663303) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 810742499382820908) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 1008922871206674490) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17248936113) (lf 1130514567211335702) (lf 17248936113) (lf 17248936113))) (node (node (lf 1812111379) (lf 123154631229498) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 8412697176895033917484) (lf 3288719403) (lf 3288719403)) (node (lf 186922681647172) (lf 963875881829974080) (lf 186922681647172) (lf 186922681647172)) (node (lf 2105565) (lf 1130525565817438282) (lf 2105565) (lf 2105565))) (node (node (lf 1515669) (lf 1035947767908483083) (lf 1515669) (lf 1515669)) (node (lf 1107986675685277846) (lf 918833288486420532) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14832803997) (lf 8412724216084984234060) (lf 14832803997) (lf 14832803997)) (node (lf 3326241) (lf 1071957877793341482) (lf 3326241) (lf 3326241))) (node (node (lf 1318945) (lf 918820090991296540) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 8043699250522946633782) (lf 15235326147) (lf 15235326147)) (node (lf 1099005867796758692) (lf 1026943868799320160) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3490139)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 8265006124671624773776) (lf 7527172387765978988572) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111747322053) (lf 9150566945342316298294) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257893) (lf 1130491476527284232) (lf 15638257893) (lf 15638257893))) (node (node (lf 81000834017453136398098442) (lf 94566456066059) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15637881009) (lf 1116987273641410604) (lf 15637881009) (lf 15637881009)) (node (lf 120960038027460) (lf 123152416636986) (lf 120960038027460) (lf 120960038027460)) (node (lf 2023635) (lf 1130514567882424352) (lf 2023635) (lf 2023635))) (node (node (lf 46732801122309) (lf 1026926277485690944) (lf 46732801122309) (lf 46732801122309)) (node (lf 1369129474381430800) (lf 7527091336166825705524) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14967038103) (lf 8265060189303468556360) (lf 14967038103) (lf 14967038103)) (node (lf 3318163) (lf 8191264172823892541452) (lf 3318163) (lf 3318163))) (node (node (lf 981871590655615114) (lf 126453166194790) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16711688377) (lf 8486511179185817124916) (lf 16711688377) (lf 16711688377)) (node (lf 122610245099679) (lf 981901274113589332) (lf 122610245099679) (lf 122610245099679)) (lf 3424565))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 55528894275589) (lf 8265123215508996046876) (lf 55528894275589) (lf 55528894275589)) (node (lf 15503909065) (lf 963875879145439290) (lf 15503909065) (lf 15503909065)) (node (lf 7449960491) (lf 1130485979237498892) (lf 7449960491) (lf 7449960491))) (node (node (lf 1433745) (lf 1116991671687872523) (lf 1433745) (lf 1433745)) (node (lf 90068884532267570048622602) (lf 8412616112101741101100) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1827023) (lf 8412616123096857378880) (lf 1827023) (lf 1827023)) (node (lf 8121147479) (lf 1130514568285077542) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670533) (lf 1008918476045942860) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959857203) (lf 1035926877187293236) (lf 3959857203) (lf 3959857203)) (node (lf 2040021) (lf 981894677043822664) (lf 2040021) (lf 2040021)) (node (lf 3211535) (lf 1071957876451164182) (lf 3211535) (lf 3211535))) (node (node (lf 88521223348365) (lf 8264916049926136627228) (lf 88521223348365) (lf 88521223348365)) (node (lf 8523358267) (lf 954863182198292534) (lf 8523358267) (lf 8523358267)) (node (lf 1153045214564941984) (lf 9150566962934502342742) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3506497))) (node (node (node (lf 11074183301) (lf 1026906486276390940) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 6715425585324827770924) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012101) (lf 1117002666804314170) (lf 15638012101) (lf 15638012101)) (node (lf 61030076833871) (lf 1130500273425743892) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288604689) (lf 100062672109579) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292645) (lf 8265096202707324796972) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586627) (lf 8265096213702441074752) (lf 6107586627) (lf 6107586627)) (node (lf 206716307161192) (lf 134703329247300) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 118209782210711) (lf 116556688949255) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424759972) (lf 8265042163909842763828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956933029675162) (lf 8043744298613848326220) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195163) (lf 828755801064947750) (lf 3195163) (lf 3195163))) (node (node (lf 253979) (lf 7084369465202851627036) (lf 253979) (lf 253979)) (node (lf 1153027620096901296) (lf 8486367065097252634678) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047258181) (lf 9150593986731289870426) (lf 7047258181) (lf 7047258181)) (lf 3391829))) (node (node (node (lf 1646729) (lf 918828891312324652) (lf 1646729) (lf 1646729)) (node (lf 12416508069) (lf 7527091331768779194412) (lf 12416508069) (lf 12416508069)) (node (lf 113813212455107) (lf 1117009263874179130) (lf 113813212455107) (lf 113813212455107)) (node (lf 17181819056) (lf 1130491477735243802) (lf 17181819056) (lf 17181819056))) (node (node (lf 5570256915) (lf 7114014727) (lf 5570256915) (lf 5570256915)) (node (lf 3154468903) (lf 8412724198492798189612) (lf 3154468903) (lf 3154468903)) (node (lf 14295916741) (lf 9150566950839874437184) (lf 14295916741) (lf 14295916741)) (node (lf 1810621) (lf 1130534363252768862) (lf 1810621) (lf 1810621))) (node (node (lf 1515657) (lf 119856096591962) (lf 1515657) (lf 1515657)) (node (lf 106115288719541) (lf 954862084163272756) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690034767) (lf 8486529206778466173004) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162407) (lf 882806693846089776) (lf 3162407) (lf 3162407))) (node (node (lf 10625612834976808796176) (lf 1026906483658801180) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 918834387998048310) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012188368994) (lf 1117015861346893920) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 900805695837372444) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 8486529194683838267446) (lf 125907571875973) (lf 125907571875973)) (node (lf 16712016103) (lf 1130496974085505032) (lf 16712016103) (lf 16712016103))) (node (node (lf 95118293049477) (lf 864790088797028363) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044936280432230564) (lf 7822284272944942678060) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 990904631520952460) (lf 125351439925306) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056371) (lf 1130494776941264932) (lf 2056371) (lf 2056371))) (node (node (lf 10537312403) (lf 1116998268757737479) (lf 10537312403) (lf 10537312403)) (node (lf 1450159) (lf 8264961099116549947444) (lf 1450159) (lf 1450159)) (node (lf 1761493) (lf 918844283602698312) (lf 1761493) (lf 1761493)) (node (lf 3211529) (lf 828755799856988180) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 136348770959466) (lf 18143888236565) (lf 18143888236565)) (node (lf 3959775259) (lf 8486529193584326639668) (lf 3959775259) (lf 3959775259)) (node (lf 1008928926708908190) (lf 9150593983432754987092) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359035))) (node (node (node (lf 1409392645) (lf 774704900767711243) (lf 1409392645) (lf 1409392645)) (node (lf 12148056227) (lf 981870489130188828) (lf 12148056227) (lf 12148056227)) (node (lf 117661570236610) (lf 1035933474257109050) (lf 117661570236610) (lf 117661570236610)) (node (lf 61030076801099) (lf 1130494775330652172) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1433759) (lf 100059450884107) (lf 1433759) (lf 1433759)) (node (lf 94569476931722) (lf 900814491930394668) (lf 94569476931722) (lf 94569476931722)) (node (lf 6510190665) (lf 900825487046672448) (lf 6510190665) (lf 6510190665)) (node (lf 8523800631) (lf 1130500274902138922) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 1117004865827602443) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 7379562419573154644020) (lf 12282405043) (lf 12282405043)) (node (lf 2040009) (lf 9150611991234194735176) (lf 2040009) (lf 2040009)) (node (lf 3326223) (lf 828755800259641370) (lf 3326223) (lf 3326223))) (node (node (lf 6936696433977169445004) (lf 9150359765465805717532) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8523358255) (lf 1026920777309962294) (lf 8523358255) (lf 8523358255)) (node (lf 7181492323) (lf 9150593984532266614870) (lf 7181492323) (lf 7181492323)) (lf 3227973))) (node (node (node (lf 188423) (lf 1116978477548142603) (lf 188423) (lf 188423)) (node (lf 10846928735012479320070) (lf 7527082324569524437036) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15638012101) (lf 981896874993221690) (lf 15638012101) (lf 15638012101)) (node (lf 13503516619794991923246) (lf 1130488178931875862) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805715085) (lf 109955995090955) (lf 10805715085) (lf 10805715085)) (node (lf 97318390243469) (lf 954857687458938924) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 9150539929242110165056) (lf 14295916691) (lf 14295916691)) (node (lf 17249018089) (lf 138003608961118) (lf 17249018089) (lf 17249018089))) (node (node (lf 12416376981) (lf 1008923970718318603) (lf 12416376981) (lf 12416376981)) (node (lf 9002857885867424645268) (lf 900818889976905780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101305051) (lf 963882477557563468) (lf 15101305051) (lf 15101305051)) (node (lf 3440925) (lf 999900283486847014) (lf 3440925) (lf 3440925))) (node (node (lf 778271) (lf 7896026204447548293148) (lf 778271) (lf 778271)) (node (lf 9445602263833815416992) (lf 7822320307239519846454) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13134550210374361710628) (lf 1026940570264436826) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3359063))) (node (node (node (lf 352267) (lf 963864887586111532) (lf 352267) (lf 352267)) (node (lf 11879637129) (lf 8412535047308448284716) (lf 11879637129) (lf 11879637129)) (node (lf 927853687049044106) (lf 1026938369496236090) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974899) (lf 1130500273828397082) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 136348770959418) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 8486529189186280128556) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 1008911876761583680) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105593) (lf 1044936277747367944) (lf 2105593) (lf 2105593))) (node (node (lf 50031738724379) (lf 1117015860944044043) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526455) (lf 8265105214304626065460) (lf 12953526455) (lf 12953526455)) (node (lf 53332690001951) (lf 1035940071595622476) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309863) (lf 1071964475802632260) (lf 3309863) (lf 3309863))) (node (node (lf 10805829789) (lf 85770363158556) (lf 10805829789) (lf 10805829789)) (node (lf 46734412161093) (lf 8412670160794827784246) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 1117018059967381604) (lf 131407277777063) (lf 131407277777063)) (lf 3490145)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 9150503880653881835548) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 1035927976967716918) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241481) (lf 138001058430984) (lf 15638241481) (lf 15638241481))) (node (node (lf 6346382602072256233604) (lf 981883680853491723) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1044936280432214152) (lf 8412580083304722071596) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 778319) (lf 136347495776314) (lf 778319) (lf 778319)) (node (lf 9224480056518695862450) (lf 1130514568150859812) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108525670547) (lf 963880280748900424) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450157) (lf 864790088797077556) (lf 1450157) (lf 1450157)) (node (lf 16711868617) (lf 954873080621727816) (lf 16711868617) (lf 16711868617)) (node (lf 3326217) (lf 828747003898052630) (lf 3326217) (lf 3326217))) (node (node (lf 1279039888305635348) (lf 136348771008632) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953559197) (lf 1035926877456089140) (lf 12953559197) (lf 12953559197)) (node (lf 6510338081) (lf 9150611997831264501844) (lf 6510338081) (lf 6510338081)) (lf 3506491))) (node (node (node (lf 4630683653) (lf 85765799510027) (lf 4630683653) (lf 4630683653)) (node (lf 12148121765) (lf 8486529180390187106332) (lf 12148121765) (lf 12148121765)) (node (lf 126458200178882) (lf 918844280247222330) (lf 126458200178882) (lf 126458200178882)) (node (lf 876645) (lf 1130514566540247052) (lf 876645) (lf 876645))) (node (node (lf 1187857) (lf 954863182198259719) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 8265060173910305767468) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513262256589733904) (lf 8265060184905422045248) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 16712130791) (lf 1130525563669954602) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256777044239291965446) (lf 112159515197516) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282388627) (lf 8043645206227906461748) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275530) (lf 1117002666804592712) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277077) (lf 1071957876719599642) (lf 3277077) (lf 3277077))) (node (node (lf 8117414155484147122316) (lf 7084360458003596869660) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11732417493144888000542) (lf 100064014319670) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 15369789635) (lf 9150611998930776129622) (lf 15369789635) (lf 15369789635)) (lf 3195211))) (node (node (node (lf 9740205138888510980100) (lf 810742494416699403) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 8412526040109193527340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50032947060803) (lf 112157300195386) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040911023) (lf 1130496975025029142) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 116553870163979) (lf 11879587985) (lf 11879587985)) (node (lf 846773498580123788) (lf 963864885371519020) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569923) (lf 8412679173491640680512) (lf 14698569923) (lf 14698569923)) (node (lf 2105595) (lf 1130514570298343492) (lf 2105595) (lf 2105595))) (node (node (lf 1237129) (lf 1117010363385823243) (lf 1237129) (lf 1237129)) (node (lf 3691307031) (lf 8265060178308352278580) (lf 3691307031) (lf 3691307031)) (node (lf 15101305045) (lf 8412697194487219961932) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 882806693443436586) (lf 3178785) (lf 3178785))) (node (node (lf 10671579287) (lf 819740901202378780) (lf 10671579287) (lf 10671579287)) (node (lf 6644342851) (lf 9150485880549023481910) (lf 6644342851) (lf 6644342851)) (node (lf 1099005867797004484) (lf 1117012562812010586) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3490135))) (node (node (node (lf 1400971) (lf 1026915279751708679) (lf 1400971) (lf 1400971)) (node (lf 15637733513) (lf 864785690750566444) (lf 15637733513) (lf 15637733513)) (node (lf 5167996997) (lf 1008926169741606970) (lf 5167996997) (lf 5167996997)) (node (lf 1666396739890462770) (lf 1130531060154433562) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7748434236364146507923) (lf 918839882200645639) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 1035922479409578028) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248672278) (lf 9150611986836148224064) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248821441) (lf 828750301761896460) (lf 17248821441) (lf 17248821441))) (node (node (lf 85232590957989897477251082) (lf 1035953265466703879) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622839) (lf 963869284760207412) (lf 16711622839) (lf 16711622839)) (node (lf 69825364418639) (lf 1117004866230616140) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178801) (lf 8560289160376162697290) (lf 3178801) (lf 3178801))) (node (node (lf 15100813471) (lf 7896071240443822080028) (lf 15100813471) (lf 15100813471)) (node (lf 55531042086981) (lf 8265105215404137693238) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577847527) (lf 126452293779558) (lf 16577847527) (lf 16577847527)) (lf 3408231))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 286725) (lf 286725)) (node (lf 123708011454621) (lf 864776897476165660) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289283) (lf 8265123229802647207990) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273498697) (lf 1103464381204840456) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 80999653353768227677749252) (lf 94567328989228) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637880997) (lf 1008900880973905964) (lf 15637880997) (lf 15637880997)) (node (lf 5167947789) (lf 119855223881786) (lf 5167947789) (lf 5167947789)) (node (lf 2007219) (lf 1130500274231050272) (lf 2007219) (lf 2007219))) (node (node (lf 29139004465157) (lf 1008911876090232843) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737416622125) (lf 819754092120686644) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967038103) (lf 1116998268758081600) (lf 14967038103) (lf 14967038103)) (node (lf 3252619) (lf 882806691430170636) (lf 3252619) (lf 3252619))) (node (node (lf 120407194820755) (lf 125352782102539) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515701) (lf 9150566944242804670516) (lf 1515701) (lf 1515701)) (node (lf 123710025195727) (lf 963886876946251860) (lf 123710025195727) (lf 123710025195727)) (lf 3326257))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 8486466129995403804700) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167501956) (lf 900825483422728250) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1908937) (lf 1130525561388253192) (lf 1908937) (lf 1908937))) (node (node (lf 81605370723245044590002182) (lf 98963160465415) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831861283) (lf 7527172396562072010796) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695947) (lf 7896107289032050409536) (lf 1695947) (lf 1695947)) (node (lf 2023543) (lf 134702523793446) (lf 2023543) (lf 2023543))) (node (node (lf 12147925125) (lf 109960491778120) (lf 12147925125) (lf 12147925125)) (node (lf 12953460881) (lf 981883680853540916) (lf 12953460881) (lf 12953460881)) (node (lf 1843413) (lf 9150548940839411433544) (lf 1843413) (lf 1843413)) (node (lf 3293453) (lf 909828289865531414) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397517) (lf 7527046286976412385308) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362559543) (lf 864791188308705334) (lf 4362559543) (lf 4362559543)) (node (lf 141302345490593) (lf 8265123247394833252438) (lf 141302345490593) (lf 141302345490593)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 981870486713761803) (lf 10000375941) (lf 10000375941)) (node (lf 15369281669) (lf 1116978477548781596) (lf 15369281669) (lf 15369281669)) (node (lf 7047028745) (lf 1026930672914726970) (lf 7047028745) (lf 7047028745)) (node (lf 630829) (lf 1130491477332590612) (lf 630829) (lf 630829))) (node (node (lf 2214731785) (lf 1026920777309929483) (lf 2214731785) (lf 2214731785)) (node (lf 3288703013) (lf 918828890439909420) (lf 3288703013) (lf 3288703013)) (node (lf 6107619411) (lf 918839885556187200) (lf 6107619411) (lf 6107619411)) (node (lf 16577650871) (lf 1103492971191943216) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282224791) (lf 1035944469373550603) (lf 12282224791) (lf 12282224791)) (node (lf 1387137825643986964) (lf 9150449850652492824628) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245001371) (lf 954875278302806092) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 882806692772347936) (lf 3293463) (lf 3293463))) (node (node (lf 270367) (lf 9150395794262824747036) (lf 270367) (lf 270367)) (node (lf 175926222913568) (lf 8043645207327418089526) (lf 175926222913568) (lf 175926222913568)) (node (lf 1876069) (lf 1117010363788755030) (lf 1876069) (lf 1876069)) (lf 3260753))) (node (node (node (lf 1187977) (lf 94561892663307) (lf 1187977) (lf 1187977)) (node (lf 127005875364007) (lf 819749694074175532) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 1026937269984591930) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17181819112) (lf 1130525562327777302) (lf 17181819112) (lf 17181819112))) (node (node (lf 5570207763) (lf 125351036928011) (lf 5570207763) (lf 5570207763)) (node (lf 3288719399) (lf 981879283881033772) (lf 3288719399) (lf 3288719399)) (node (lf 186922681647124) (lf 8265123235300205346880) (lf 186922681647124) (lf 186922681647124)) (node (lf 2105533) (lf 1130531063375659082) (lf 2105533) (lf 2105533))) (node (node (lf 12416458889) (lf 1117012562409111563) (lf 12416458889) (lf 12416458889)) (node (lf 9076626847213796245654) (lf 8043735278220454035508) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 1008918473831350348) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 8560199070791429079082) (lf 3178789) (lf 3178789))) (node (node (lf 53328528793629) (lf 954848888547131420) (lf 53328528793629) (lf 53328528793629)) (node (lf 1663171) (lf 8412634131997808754742) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1035951068054077536) (lf 1892455) (lf 1892455)) (lf 3539291)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 8412616103305648078876) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 981884782781349942) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835916005) (lf 1130493675550572552) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 95118293082253) (lf 819754091852234759) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637815433) (lf 94566456180780) (lf 15637815433) (lf 15637815433)) (node (lf 990904631520952460) (lf 1117015860944044090) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023603) (lf 1130525562998865952) (lf 2023603) (lf 2023603))) (node (node (lf 10182836931262867980292) (lf 1035933474257109003) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879702701) (lf 7822239241346715402292) (lf 11879702701) (lf 11879702701)) (node (lf 15101255893) (lf 8412634141893413404744) (lf 15101255893) (lf 15101255893)) (node (lf 3514795) (lf 828747003763834900) (lf 3514795) (lf 3514795))) (node (node (lf 981870491076804746) (lf 1117019159478976523) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 16711688377) (lf 1008905279691817012) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708973774) (lf 981901275455766612) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3506485))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 8412697168098940895260) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14430101699) (lf 981890277923356730) (lf 14430101699) (lf 14430101699)) (node (lf 7181459531) (lf 1130488178260787212) (lf 7181459531) (lf 7181459531))) (node (node (lf 1695889) (lf 98964502642695) (lf 1695889) (lf 1695889)) (node (lf 90068884532267569981440010) (lf 8486403088396713525292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1958095) (lf 8486403099391829803072) (lf 1958095) (lf 1958095)) (node (lf 8121147447) (lf 1130525563401519142) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136348821) (lf 1026932871938015243) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187619) (lf 98963160514612) (lf 3557187619) (lf 3557187619)) (node (lf 16711950537) (lf 981894678385999944) (lf 16711950537) (lf 16711950537)) (node (lf 3244303) (lf 828750302701420570) (lf 3244303) (lf 3244303))) (node (node (lf 103914654638221) (lf 8412490002516081475612) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362526767) (lf 963870381587251254) (lf 4362526767) (lf 4362526767)) (node (lf 1859683) (lf 981902374967394390) (lf 1859683) (lf 1859683)) (lf 3522881))) (node (node (node (lf 13221666949) (lf 1035913683047514123) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436549) (lf 810742494819418156) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490495625) (lf 109959619084346) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324303) (lf 138001058529300) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 270353) (lf 100064887128118) (lf 270353) (lf 270353)) (node (lf 97318390292621) (lf 8412670155297269645356) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430150867) (lf 8412670166292385923136) (lf 14430150867) (lf 14430150867)) (node (lf 206716307161192) (lf 138001864130628) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 963870386419851410) (lf 116556688949259) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9002857885867424759956) (lf 8412616116499787612212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956933029609626) (lf 8265105227498765598796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244315) (lf 828759099599880230) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 7379517370382741323804) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620096901280) (lf 864791191127326774) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 7047258149) (lf 1008926171754922074) (lf 7047258149) (lf 7047258149)) (lf 3424597))) (node (node (node (lf 1138699) (lf 954857684640038923) (lf 1138699) (lf 1138699)) (node (lf 11208532105) (lf 7822239236948668891180) (lf 11208532105) (lf 11208532105)) (node (lf 120410416455883) (lf 116556688949306) (lf 120410416455883) (lf 120410416455883)) (node (lf 17181769904) (lf 1130493676758532122) (lf 17181769904) (lf 17181769904))) (node (node (lf 10134659219) (lf 7114014731) (lf 10134659219) (lf 10134659219)) (node (lf 385067) (lf 8486511174787770613804) (lf 385067) (lf 385067)) (node (lf 14295916693) (lf 981890280339488832) (lf 14295916693) (lf 14295916693)) (node (lf 1153058959936684220) (lf 7231754255613330292744) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 828750302433935496) (lf 1026943867054456843) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12416639157) (lf 9150539922645040398388) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701915) (lf 1026932872340865100) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211559) (lf 999900284157935664) (lf 3211559) (lf 3211559))) (node (node (lf 10625756950164884652048) (lf 1035913683047759900) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235375299) (lf 7896161326730020814902) (lf 15235375299) (lf 15235375299)) (node (lf 13208400238713586335782) (lf 1035953265735155812) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 3422871587) (lf 8043699236229295472668) (lf 3422871587) (lf 3422871587)) (node (lf 125908377247941) (lf 1026920777712959542) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908967) (lf 1103478674856214536) (lf 1908967) (lf 1908967))) (node (node (lf 112710479093893) (lf 900818886352863243) (lf 112710479093893) (lf 112710479093893)) (node (lf 1044931881714614408) (lf 7896071249239915102252) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 120960037978252) (lf 1117018059967332410) (lf 120960037978252) (lf 120960037978252)) (node (lf 1859795) (lf 1130496975964553252) (lf 1859795) (lf 1859795))) (node (node (lf 12147925139) (lf 1116998268757737483) (lf 12147925139) (lf 12147925139)) (node (lf 12953460911) (lf 8412535051706494795828) (lf 12953460911) (lf 12953460911)) (node (lf 15101255881) (lf 8412670170690432434248) (lf 15101255881) (lf 15101255881)) (node (lf 3227913) (lf 8191120062033862934548) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 8456585223) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414162721943142426) (lf 1026919678201331764) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008928926440472734) (lf 1008922873220038740) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391803))) (node (node (node (lf 2483134469) (lf 774704907143184412) (lf 2483134469) (lf 2483134469)) (node (lf 15369281699) (lf 8412724189696705167388) (lf 15369281699) (lf 15369281699)) (node (lf 126457663258818) (lf 105560230330426) (lf 126457663258818) (lf 126457663258818)) (node (lf 61030076604459) (lf 1130496974353940492) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 100064886734902) (lf 1695903) (lf 1695903)) (node (lf 95668988559498) (lf 7822338316140471222316) (lf 95668988559498) (lf 95668988559498)) (node (lf 6510157841) (lf 7822338327135587500096) (lf 6510157841) (lf 6510157841)) (node (lf 7986798679) (lf 138001058709546) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256632915856606773254) (lf 1117004867103031372) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170915) (lf 7527136372163099492404) (lf 12148170915) (lf 12148170915)) (node (lf 1117015867253227720) (lf 1026930674659786824) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3178773) (lf 8191120065332397817882) (lf 3178773) (lf 3178773))) (node (node (lf 8117288054694580748428) (lf 774704906270769180) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 3959873583) (lf 1035927976698921014) (lf 3959873583) (lf 3959873583)) (node (lf 6913024067) (lf 1008923972731666518) (lf 6913024067) (lf 6913024067)) (lf 3457353))) (node (node (node (lf 319495) (lf 1116978478823964700) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 7822230229749414133804) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495625) (lf 1008918473160097850) (lf 13490495625) (lf 13490495625)) (node (lf 13503584176538449985582) (lf 1130491477466808342) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 11879456909) (lf 112155286781959) (lf 11879456909) (lf 11879456909)) (node (lf 103915460010125) (lf 8043744281021662281772) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698602707) (lf 954868682575216704) (lf 14698602707) (lf 14698602707)) (node (lf 16712016057) (lf 134705745166440) (lf 16712016057) (lf 16712016057))) (node (node (lf 1237141) (lf 1008923973604081750) (lf 1237141) (lf 1237141)) (node (lf 1499191) (lf 7822338320538517733428) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 9150548943038434689100) (lf 14832853205) (lf 14832853205)) (node (lf 3473693) (lf 1044936279760633894) (lf 3473693) (lf 3473693))) (node (node (lf 10805829787) (lf 8264961085922410414108) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 8265042165009354391606) (lf 1597507) (lf 1597507)) (node (lf 128108474425541) (lf 1035947769519194202) (lf 128108474425541) (lf 128108474425541)) (lf 3408215))) (node (node (node (lf 614411) (lf 981879286095626284) (lf 614411) (lf 614411)) (node (lf 15637815463) (lf 8486322023603420708908) (lf 15637815463) (lf 15637815463)) (node (lf 981897982156300426) (lf 1035945568885194810) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 811091) (lf 138001058578458) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 8456192011) (lf 10403111059) (lf 10403111059)) (node (lf 909359) (lf 1026915280154820652) (lf 909359) (lf 909359)) (node (lf 9003002017000365523092) (lf 9150593972437638709312) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018049) (lf 8781650052977196253192) (lf 17249018049) (lf 17249018049))) (node (node (lf 50031738740763) (lf 1117015862219309152) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526455) (lf 8412679166894570913844) (lf 12953526455) (lf 12953526455)) (node (lf 69825498701855) (lf 1035940072937799756) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195179) (lf 999910180299456586) (lf 3195179) (lf 3195179))) (node (node (lf 106113677910173) (lf 7379562406379015110684) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505183301) (lf 8486457137089800208438) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577798375) (lf 125352782151780) (lf 16577798375) (lf 16577798375)) (lf 3514795)))) (node (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 918820094346887196) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167502018) (lf 1035927978309894198) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908965) (lf 1103489669972656136) (lf 1908965) (lf 1908965))) (node (node (lf 7526974222789667537028) (lf 1026919677798285319) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1400875) (lf 8486367059599694495788) (lf 1400875) (lf 1400875)) (node (lf 909391) (lf 8456585274) (lf 909391) (lf 909391)) (node (lf 2040053) (lf 1130525563267301412) (lf 2040053) (lf 2040053))) (node (node (lf 117110136283283) (lf 1026930672914726919) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460909) (lf 900818886352912436) (lf 12953460909) (lf 12953460909)) (node (lf 1761481) (lf 8043744296414825070664) (lf 1761481) (lf 1761481)) (node (lf 3178765) (lf 8191048005539336503318) (lf 3178765) (lf 3178765))) (node (node (lf 1279039888305635340) (lf 6715389547731715719196) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685058221) (lf 1035926878798266420) (lf 12685058221) (lf 12685058221)) (node (lf 193520556818464) (lf 1026937271729553492) (lf 193520556818464) (lf 193520556818464)) (lf 3522875))) (node (node (node (lf 4630814725) (lf 864776894657298443) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 1026906484061798428) (lf 11611185285) (lf 11611185285)) (node (lf 1646665) (lf 954873077803057210) (lf 1646665) (lf 1646665)) (node (lf 876621) (lf 1130525561656688652) (lf 876621) (lf 876621))) (node (node (lf 1140957193) (lf 954863182198259723) (lf 1140957193) (lf 1140957193)) (node (lf 3288703019) (lf 8412634126500250615852) (lf 3288703019) (lf 3288703019)) (node (lf 1513262256589701136) (lf 8412634137495366893632) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 16712130775) (lf 1130531061228175402) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546408279781031942) (lf 963886874261880843) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 819754100241744018) (lf 8265006135112823734324) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1558297154224275482) (lf 109959619362888) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162391) (lf 8191264180520473935898) (lf 3162391) (lf 3162391))) (node (node (lf 8117414157133615890572) (lf 7527082315773431414812) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11732696719620319854622) (lf 7379562420672666271798) (lf 11732696719620319854622) (lf 11732696719620319854622)) (node (lf 15369789603) (lf 1026938371241181270) (lf 15369789603) (lf 15369789603)) (lf 3342667))) (node (node (node (lf 9740205138888510980100) (lf 810742500255236140) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282290339) (lf 8486313016404165951532) (lf 12282290339) (lf 12282290339)) (node (lf 58829979623499) (lf 1117004865827602490) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 1130500273559961622) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 792721505079361672) (lf 117653516009483) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 846771849111306380) (lf 9150548925446248644652) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569875) (lf 8486466149786613104704) (lf 14698569875) (lf 14698569875)) (node (lf 2056413) (lf 1103503967650562116) (lf 2056413) (lf 2056413))) (node (node (lf 1515671) (lf 117657073336406) (lf 1515671) (lf 1515671)) (node (lf 11437512780695877238806) (lf 8412634130898297126964) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305037) (lf 981896876067078220) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 909828291207708714) (lf 3211553) (lf 3211553))) (node (node (lf 14966579355) (lf 819740902544556060) (lf 14966579355) (lf 14966579355)) (node (lf 1614019) (lf 900819989488533558) (lf 1614019) (lf 1614019)) (node (lf 1099005867797004452) (lf 8486529217773582450784) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3359067))) (node (node (node (lf 1663115) (lf 1026915279751708683) (lf 1663115) (lf 1663115)) (node (lf 12416589989) (lf 900814488306401324) (lf 12416589989) (lf 12416589989)) (node (lf 5167996941) (lf 1026940568519524410) (lf 5167996941) (lf 5167996941)) (node (lf 2023669) (lf 1130534358689366042) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 918839882200645643) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 9150620983040286703660) (lf 11745452199) (lf 11745452199)) (node (lf 1540295949585891350) (lf 1026926276613275712) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3162371) (lf 828753600296828940) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897410068490) (lf 1035953265466703883) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622839) (lf 8265123228703135580212) (lf 16711622839) (lf 16711622839)) (node (lf 105784551419033653416149022) (lf 8043744303011894837332) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211569)) (node (node (lf 123708011454623) (lf 8043645193033766928412) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926090784102505085681668) (lf 8412679167994082541622) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911015) (lf 1117019159881777254) (lf 16040911015) (lf 16040911015)) (lf 3457383))))))
set_option maxRecDepth 524288 in
private def p31266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xae437086950d121b7471d90b5075a42bc1c9807b203e0d945e783cd06260acc75b50b5854242d480f8392a15f1a0434890af06ea0df41b78d091a0e2d1435486cf0686180c11385df219942be340869118462f3c857838d06863084113822b0d521b3c60b86030bbd38ee15086950d1238ea865c6950d120a841cb83331c770cb41c9901f216a0eb471d90cb04da42bc1b58bcea197407c03d86e10d021b6c34a86890dba0d945e78b19079e0d3c0eb80f1032138ee34a86891c7642bc7d98365163138ee37086810d2a2d145e7836f06990e4e15c86dd1ce601f415982f9060219b2150c2a1072638ec86583ad219e39dc859826d04fe382c7388e7500a6032481087018e021db2868c4450066017a867ce6f057639d473b86810d220a342ef90cd179e305c11590aea19b0dd41b78b45045633ea865cc23216f0dec73b4e3b87260ee41d38d09071639da1c9c393216e0ee41d38d09218a0e2c71d50c986460f42863c29f079241147198e3905823a6271dc6e10dba0f3c0eb90451c760b0474d50c58dc21b7485f8227071a0e047008ba321870d0c860c7910f62208c7c250b7a03e0e4c34a8689216a0eb485b8227218209b41b58bcf215e0e3461083430d5242e2860d01f0dc21a5434486dd218142de80f86e10d2a1a2436e90b721830d945e790bf86460f3285bc695216e0dbc7d98bcea16f407c85a86e10d021a4436e90b716322f3c1c68c210d5242ec15d822b0582305c2ef828d07a238e485ec1d7208942ee1a190b98f221ec441186d0a16f1a0434a86910d120dac1ba827b0bbe191467d50b58d021a54348868918460d941b5826d04f6177c3228df6a1670a2c1428e75057639ba80fc1dd203d42c603d86db01e206ac0c750af86ea0e0458c41ad81aa06b2856ce730c6e39e27cacf951c1542ae17282e71d4542a6250909aa13f034c83d5017815602c480b503d8556029c81e87769c67427c7198e36a14f00b402d50a58db63ed475d50a3826e3972850c0c90186380a84fc2c5057a3a5a84ec7610e2f205438b509b9f6a3ab284cc055014e416c09f5097814e425639587018e021df4186509381a2029a3c0c82d0f291c1e3c087070e2e016a848c0cd01923832847c343211b3fdc36750618e4241841854e33857638ca845c02f00b53fe67fc86cea113209c390508780920272842c2eb20cd420e0a9907aa1031dbc4138776a0b341643b8507f840e0f52286c4ad0a1941f639588250e3d41ee03c80410139054e37086df02b2054c0dc50798e5e029a83bc20f056d41d610a8256a0e703a43c2c7850ee541c631384368a1b1b6c286506f80460ada836d0451d0d14362868598a03f01ec80f506b8b4a1652834c6dd0cd9419e053872b0e021df418550658e8604da831c05b000a04da830c8270efd417e82d80a6a0af415c053505d902a1d0a82dc74320b3205439750578e621e167d681368e1b1c343c250558c6e3992829c07300ea39ca828d0511d3506b603c81ad202d414615d8eb6a09f209439f504d80aa00c4063904b80b6029c80dd01b0e25412610f82b6a05740ac3b65047839604da822c1a7206d410e413874ca0830b8481fc21b056d40f6413872ca0771d740f7503983da029c80d875ca06f1b6c0c6c07b0319394e729819700f2390a81ac7010e26016a819c25520631d144028772a05f04dc02d902d8e7e40ae41287128e73209c39c502986460f527d2c07f1f49409e3868774a04b1dd4053870d0e65407e36d901ea04701ec80f5021842a095280fc0f70321407618480a70efa406e412872aa0331b6c06883090efa1c0439580a70936404a729c193032a065c7298e43202f011c04e50158db61284809cfb51dd13e2e7c586cca0231b74333500f8db6403603d8190a0170c8c3374fd79fae1e52804c4e710571f44368870f8e1e2082388c7111055401e19190058df619ba801c14906cd02460488496a0030fc424b4fff8d5618243664ffd82ea06727fdc7d1065a1c3c3c783449ff30d147fbc8190f1720a43c54ff590321b427f6c6a51fd91f563ea87118e22205c3684ff38e021f0425d4ff18986139a7f7c6b709f53fb619a834e9fd703fc1a24fe98d3e1bd431286d89fcf19ec1a24fe58d521b427f1c1eb0b3d3f863e784e69fbf131429f4793905a1e4a7eec7cd10521fc27edc4c70a7d3f664158fd7905a1e227eac32b06892046408867c8f9f20743e747df8fbe20b43a84fd38f963f4641687de9f9f13ec3e58fcd905a1f527e5cfc70d393f263aa878d903a1e3218bc327062e02ea7e3c023004a17127e2c39d0ddd3f0e17f82b09f83158c20b848c9f7f206c40e87f28bbb1a842ee4fbd898613927ddc017004a10827dbc4ad1f6d3ee61f38f969f6f14147cf4fb580fe129c1f384789f671a941c0839906993ec625681e10a1a16427d7c39b0ddd3eb640287449f5717c42fb869c9f5302cc0144fa7894e10d27d2c4a908f13e8e333866f05fa12c405d4fa18abe124a7cfc1db0b213e7624d84bc9f37157c24b4f99816a08327cbc07f094e11ca7cace230a76389a2c9c6a5048a17922c7c593016e163a7c9c24f047600a27c8c56707461bba7c7c5670ddd1fe641487f88d0b1a4c3428f8d8abe1bba7c5c8171f1320b44154f878d5a1b427c2c6af0da13e0e26984d500513e0610f82ff04d13dfe2b584c70a79) (ReplayFast.packedGroup 6 0x1b6c8919127225209b47da8ed0a2531b6c7da8e9ca24f448c87190a500ea448c89081d703821b6c177904d2225448e871912102e20a1c0eb81c100ee448c31b8e8505ee3adc1369125a09a3a5a891c357224644942ff8ea104da3b6a892c0b7016a09a432f82191d41448e03b90e32242075c0e080b7016a422c7498ec105de4132890c00b02e20a1c80f8e5b21c6397488f8e650c6e441c735511f8db63ed2883c0b7016a422e2ff865ea0ef167425f4253816e02d42fa865e8017075c0ef901f038202d4029908b0016395c73380c705e6440c1299107014e1cbc40a8771016a02c4810825520ee3972129d01f00160bcc0eb8e57018e422c34a868904a60dac02986e10dba0f4472f83c511724422005c1d700b2002c88f80c721223a1a88fd08b038244761798bd6a05f02d4058902104aa41dc7424bd780a6418c3f6877504aa0034003902e8017422c0ef81c1016a02c402982f317ae002c83187ed0eea408412a911ba0ee3af2831c0530e361d1c8314bd785e6422c0eb81c1016a014c06380bf1c6242c48788e471d0a038c3c2902080170bcc84581c1016e02d40298bd7100a1cc43b9825504b6002c2f380a70cbe4466252901497af422c80f86950d12094c1b58171050e075c88c911117ae0c7488d5059a0b2096a88dcbbd072629ec1518e8497af422c80f86950d12094c1b581d703be02dc05a86df0dba1bc42bd856f1d26197c74885ad088e2ff42168bd6a233422c80f86950d12094c1b586db222e0c8c5e34e919d22198c74951178db6303c88ac3ad1761444e7da8e8ca2231d8c3a281c10162014c36d8137027a03842b5818f032607ba887c0a7077e1cc4886c8050f45442e74282cd1d0144060e080b100a61b6c09b81ed01c24402845c35d03ae407c02986e10dba395c06382f321160f4487f83c52212234c1dc8918a213407c0eb8e57078a077c73391030382425a845d01f211638b401681df1cce440c17981d71cae031c0e08053016a441c8255035a06a1caa845d01f03be399c88182f303ae395c06381c100a602d488380a70e56209438990b121163912883c07500e23974882d0f11c59440e36d84a11f6a3992880c193031d43fe1ae8e5ea1fb03a40e58075072a0d740bc90db20ba1d3a87dce991d6a43e603e903ea1ef0bf432f50f5a1ea39fa166c21b059943d61ca8ec08f6b20543da50f384360b72878c079059e0aca877d07d014d43b641390eb8e5a029a874c2fd0ccd42f606380bf1d0642f471a50e781ca038c738901f1cb543961ca8eb4a1c701f417f50e18f560f1a166c07d059a0ad286fc053017e021c02e90dd8e2e1c8a86dc0e9026d4366263856b0a7d435e2b58de48f2f20a43cb50d580a6031c0e281ed026e41743b050d38f921e9c39450cf8fda1c9a16ac07901ae0b5484347ab8f9a1eaa17fc21f05fe0ada866c7ed0e154316053901ba03601720aac6e10dba05540a883cea16f1314804470f8e1e1f42824cfbf0b3d206e35486ce8fc320a43f047cd903a206a3bfc733014d0c4e41487cc85430cb41a2428785420c4c143877e9f671b7471dc65f1337185c3374287a03e431437086db0dba38ec7d9899b218e0f341e881d70322411401182dd05c20adc14383010cd13ece86286e10d2a1a241b5836504c24124136837505b2432a71dd0c50dc21a5434483c321960e341b5836504c241247d9477fa16e38ec1c6c3c3071a1dfc64f4e3b8dba1b8418990b71c76431a85bd0b70d2a1a2413090c2a1972a2c58183ad154142de18982a1219642dc73850cba18a1b8436e9049219a432c5458b03075a2a841ba83cca1971b8486550cd8dc2266c865c2d904da39da863c38d186d266e4cd8a8aa16f0c4c37086dd04a638ec85b50c58dc201f403c82dd110d42de8628c9f186e0ecc85b8bb8a18b1a54344838d21870dec1b150b380ae408412a90771ce542be3b882549f6709b416c431385420c741898b03075a0c8c550438d9f660e9c1c64fb398460eb45e7499b96060ee453c438d87723422189c31d15150a8618982a1193e1a0434a8691071a39dc13f828d1cde177c64a822b165e3ecc1b7899a871b327c34a8689203e42bc1b2838ca15f407c64f86950d1209cc1b5838d97720ecc1918c3686270a8464f86810d2a1a443448313203e42bc1c690b3186e0ecc5dc836b06de09b413d8b2f1d32177c1158c94a1670ae41c98eb5203e397c85786e10dba0dd41e88bb903ae431c1ae826d1d490e3685782b907261b8436e90b3186e0dd41c6838107a22ee464e8b2f03ae0cac8228e33044e430a85acff7068542ce857901f193e1a5434486dd07662ee41b5827b0cdd42be80f8c9f0dc21a5434486dd079a0d944cdcc370eff0ecc5dc43139cee39d44cd83131cde0aec739830120d10c4e1508e7511e20ae413682851c1603241898e711cea0ba447788ed193e1dfc739499b85d20a8447788f111da327c15c82b31ce60aec8598e6f1c1609b40648e710eff085415787790eee205441387710efe40841d9830c8f2b0cb41a1439380f61e52189c21b05690a8615c86e10dba0a84189833307720e9c4cd8d09072639cc15982f91c770e2c1e6439393360ae434a901f218a3ecc5d183930f2b0ad41598023016a403a1c9c6810d22397474b835d04563a8c75b8df704f6177a189c2a121961e5441688170f12)) (q (ReplayFast.packedGroup 6 0xae423c901d09463b9274dc05305e60d7406487011cfa01cc00581c1016a02c48398e491d361bc4252910e9d37406487a82b905651c0605b80b50cbe179c380825a9cfb0bcc00581c1016a02c484d90b30eea1db43b887ed104a2054399871b0efa1e841df86f11cfe39f473a80c9061939f600581c100a6198c73e80cb093a111c053800300bd07e605a8e49072a43ec74d83c920ca2f4c0ba856f139a07e45e44e9b9d6e0b3474d4e498db639245d8509785ea014c0649096a23b0b9c05b80b50cbe179c3808256a22f0adc7425111886e10fc02f51019052203e407867ca1ab0c74159507380a60704839902e8af31c9412c81350016070434a868905e60d741b59117071a15e484d90af21aa3b2c0648bd6a1cf070436d90e704b61dd43f68733014e118489b50e7816e02d487350d586ba0bcc0e080b7016a014c8678bbd21aa1fb43ba825b21cf179c325865f1dd94356029874721b5433e03982f3016a02c4029839502ea3af415b82b321e2083c15c8e3f04aa02fc0168087219e1dd2857c35d05e642ba85ec2b9055142be0ed80730382014c36d8fb51d1a118406580a70e5e20543b8902ea13739ec0ed8e6c8af30d7488b82f3001602dc05a909b0af21bc41d6857b1cfe2ebc32f85f3085a39f42238ba88af3002c0e080b50162014c46890af0af2032c053872f102a1dc485950af91a2002c0e080530db63ed473c84a10196029c84c872f001a2054857509b826a002c2b481e3222e39241d6817503ea277a724cbbd0ade07f45d9472584b204d400586db0d2a1a247388e8303b60dac75787251c92421e36d9117074e0ecc643472584b23a0c0ed8eaf215202d409a86950d120dac0058e7100e6070405b80b100a61b6c3928ea3056e0acc01382b908f23ab429d9065063e3a940649132a0cb1b6c5e38cef1d2b0ee4617472584b23a0c0ed8eaf001639c436d83950e4a30bc724c53b21351c9612c8e8305de076c75790a903ee1c94752873f87923aa2392c00b1ce201cc0e080ab0162014c064901d05720af415d8e35210e3a52383c053217909660e0873f04b2031c88e42598e7e079409a800b03c6096406381c1016a014c73880e921b61c9486a87431c6a064c0ca88151c921e8480b87071d460bbc3c1c39507791cfe0f281350016078c1ae8e711d521cfc3c147078572014c87882d11d4a3a5417480310e0e0c223c1c7251c6a002c7388259018e070405a80b100a607b48268763076e0e544028ea30f060acc87882b906123a92392c00b1ce201cc12c80c7038202d40588053032e07b48268763072a2014751872505660ae40168086a09b03a4039906502f1096612c835d209942ae063806380a6018a832c6db0e9e1d3440a88270e861d7c09c81ef09f2166c2c7504d84b2079400586e10dbe0e9c1d98ea9209a05940dc504d801639c44fa873f832a05947244259818e04d400581c100a6413412c8e7100e6436c39f8745104a2014389873120ca029c8558e95217b00c402d50ab818e02ac058805300b600ac0168e3505aa027475282d12155429e0169100a0cb1b6c34a868906d6445c1c6846121350966063800b038244448328e7504b239bc16690bd1ce50966063800b038202dc05a805304222f5c83182f50fda39fc3ba8258a0cb07048889065018e014c86d873f104a1c4c87390a71c71444606382e717ad439e02981c121b61d1440287730e7e209438980c7016e02d48738bd700b60bd400380311d42096612c85e70cbd44060cb80869d433b041668ea0a1cf070406390bd85da2f5a826d04d0dc21b7c0f2800b0376419602981c120ca436c39f88250e261d144028773018e070405b80b500a62f5c02d82e705da0bd4003803121f6096487885e70cbe3b02832c0c70016070405a8bd705ce0bb473a90f11ce541360058193018e04d40e080530db639c403980e921b61d143a18805102a1cc43a7817902f6426c03981c10d2a1a241b5838d07521184053400b838202dc05a80b10db61a54344901f03be075c0059121209a41941b590bd1d5e3a0c895912f1d460e4c15b82b90046009c0c7847903263ab403b90e7078a445c752911121e2201471a8725010d439e89590bd03da43543b190e7100a392439290b1010e38d2832d0e3220244b424e9064a25b01d403b90a4a0cb438c826912103ae0704029912d1d0a031c89f80a70e5e44e440a800520c944fe87180b7016a0bdc8458ec0a273075c8718e85018e44e2896c0cb209a44840e08053225a001409b82ef20bd44f6029904aa25b070402980cb225944ee17780a6a273014c81a51239c6242c47235101a1c6413489081d703be07040298e8f1d7a031c03a82ef2246029c395872f104a20543ae874322020f1476a82731d95448e0ef86db22694136890800b03ae077c0e086db22463abc74790e31d7a3b5403a82ef04da3a7c8269135a26a44de7da8ee4a26b02dc05a84a321163bb2898c6371dc9448e00581d7038202dc05a80b100a61b6c89190bd1d0642a4895912f1d460e4c15b82b90046009c0c7847903263ab403b9131104e1c840438e3521e23a941e2913385d24072898c72d0ebe029c1d781eca25f002c89590a9217a07040298075225b0bbc825512b805a00bc71a90b11c91434602990d0a1531b6c8545123893a448a894c2f71d81449e1e2830ca247) (ReplayFast.packedGroup 6 0x70402990b2a13707e48718e85001639cc0e080530dc21b7c71b81bb032e426c75e90b383c2397486d904d074e07b284dc6db0de214ec51a509785de44a2838c7170f894056156864708cd003e1778395001e00440bf8463055d2f4e25186db213612940ed913684a741a40fc86dd04a5096639580a684a7094c33741f980160704029825903f2076480a90711ce23a0c75790a900e6031c053872b104a1df45e991271d492f4e0fc81d920e23a0c063800b1ce201cc80a81c100a6096475790a9014e1cac41287c117a6198c758859d088e12fa838d015016e02d45e9865f0bce07e40ec82590016014c8388e7b1d1e01cc0639097215f1b6c853cfb509363b9284bc1c1014e1cbc40a8771016a02c43929075223541c680a80b7016a2f4c32f85e703f2076400581c10162014c36d90711cda031c24e9095056e009c10784790e4a01dc73c5095a0a639cc10a8724a0e3405405b80b517a6197c2f381f903b2070402986db00e641c483980cb0e4a12848895073816a02c41078215222d41c60399015016e02d45e9865f0bce07040588053018e41c41078007042a0adc85284a1209541c624e8724a04b029c1e29094a0330e5463e501585e602d405882ef05d23a8c86a8ea497a72f4c734c2f705e63aca5e9c0cb03f2076412c800b038202dc05a80b100a61b8436d86dd17a63acc73f8e931dda405403980a70e5e20543b88e691d820adc013820f08f23ba429d825506ae421c86490649cd3002c73f80730382014c80a80a70e5a209c3bb874d01561b6c1ca821505520ae4729817d0a76404a5e9c0cb04b2002c36d8bd31d5e39ec7348ebd072a40642519136a03339a475e8215001639ec03981c100a61b6c053872d104e1ddc1578e9b8c6e44da734c00b1cf601cc0e080b7016a02c402986db056e009c107821b08f23a7c772803109463a6a5e9c0cb03f2076437086db0dba39a41e89019204a2f4c8388e831d5a3a943789072a0e341c436e86e103b20f4405a80b10db6083c10882b721f61bc47428ebb20e70f1429d8ceea0e312940e0805300e6029c39788150ee21b7437081d907a209541ab86f120e241cc746853b210d41c63789073078a41c4843507380e6129436d8cef212e41c629d8ec8a04b1b7437081f903b20f44252800b038239c47368e750de20f1448c9096a03307e40ec8e69094a002c0e080750bd639c47368e75078a425a734c4a50196002c36d8e69050e39c480c8fb52159406600581c1016e02d40588053056e43c4013820f1c5e01c40168e9b814e39f6392872b0bce209438991109cd3129406581f903b207040298073014e1cac41287130bd639a4383910a9cd3129406581c100a601cc05385eb17a61cc440287eb0e56209438f80b501621bc4734853b1d760acc87882b9214e38f2734c1c11c9316742c04bd3816e02d405886db08b611e401382b7214917ae37883950afb18b464f43bd8db60ef22bcc63719050ef62bc8e8c83f309640fc800b038202d405880531caa396c7338073077a440c2be8e5d056e009c5e98e6b05ea17ac39280c9017e441472f45eb816e179c2f590711cd12f4e0fc800b1caa096473380b1016e02d42be8e5d1cb60acc88183bd00e60704029865f0bce032c39282e7063a397a392d02504ad15f60fc82591cce440c72d83bd0016395403981c1016e02d402982ed0afa39ac32f85e704ae1dd43f687330196029a2bec1f904b2399c0058e550db6447c73285798a7618dc3788dda84b7192c5dc425983f2078472d83bd0016395403982f303b6395c06381c1016e02d402986db04b2096c735865f0bce095c3ba8fb50fda3994399828d8936029a12dce61078a397c1de800b1caa01cc17980c70382014c12d87750fda1ccc24f80a684b70bcc12b85eb051a39a212cc1f903c2396c1de800b1caa01cc17981db1cae031c34a868906d6070405b80b500a61b6c12c82570bce15e432f8e5f1cd63ed473284a3014e1cac3968825104e1c7c3bb825b1cba0e5431b82ae8af30ef40058e5500e6395c06381c100a61b8436e830507a2431c88e8e6b0c9a425a1dec0b50162083c10a82b71cb909660f081f903b6395c063800b1caa01cc72d82f30382014c3ba87ed0e66029c36d8fb504b1096e00581e11caa01cc0ed8e57018e02d405882b321e20ae48538e2c84b3126c73241f9838202d402986950d1204d412c87250af20bcc1ae836b1cfa3a6c0fc80bf04b6076c839902f1c621dc487888151d0a1e843c1425b86ba04d400581e3203203a41ae82f3016e02d405880531c920e540ff825b04aa179c10782110cbe0adc87d8e971d8238dc37882d503ee2f4a0ffc1c10db61dd43b887ed102a1d1c3d0813f077e15cc2bd906503fe301a0fcc35d1cfa03a403982f3026a002c0e08053077a078c80c81f9042209543ba87710fda205439987470f42029c09f857d077d0ef60e0835d05e639f4039805303b641cc81787750ee21fb440a87330e361e8405383bd072a442c84d803100be111c748509b8db6128c88950198016078c76a8ecb079241948678ba69d370964392857906ba04d434a868906d639f41798053060a03243808e9b20e64064776507386ba39f437086dd03b60f4483290af179d406603982f30db6406475e839517622ef48738bb8a033070405b80b501621b6c15b82b3004e))) (q (q (ReplayFast.packedGroup 6 0xbdc053872d104e1d343bb87bd02e6438c80a8ebc82e705dc15f8eed094601cc0e6805305ee029c39688270eee3abc0b98ebd0c6e0e5410a82ae82e70afc0bb8eed094601cc0e6805305ee029c0b98ecb00fa0bdc83382b9056a086c1638e9e82e701f439688270e061cac412871f057e01cc02982f921e20acc15b8e3f0572083c0168659010e11740b98012900f0f8406b8496857f1b6c7da82be8cb300b40454657814e1ccc3f688070cb10afe0bb853b057e392488c8073039e032c02982e3014e1ccc3f688071dd20be476486f10cae190483342bf8a76032c0bb8ee92232073c039800b057e393c75d8ee90dba0e5437888f90176324406e866c99231b7c36e85ad1d1a16746484e4f80a601f417f82b71d5a009c107821b05ea3a7405380311cf90afe29d80cb02ee0afc724cebb0a7617ac77442bf816605dc29d8ee92232073c039805305fe0adc756821b05ea3a740538031206905de36d8fb502ee3b9403980530196126c72482e305fa0c047658ebd039a0afc8334e4982ee12bc7248ebd039a05dc772865f0bce126c065807300a60bbc053872f102a1dc484590751d5d392632f800b0dba01f415980bb0642266a0aac05305fe0adc757821b05e6055474f48e5819202fc71c4253857e0aa20bbc25306060bf4171853b039e05dc03986db11ca3ed40298ec91d5a032c24e8215014e1cac3968825104e1df43bb830b0c820aba472c253060214ec852464f8b3a2392129c00b0dbe1b6c12982ef0c9e01fc255847708f202ec1f08e4f092d193e29d81cf00e6014c065849d014e1cbc40a8771095e197c2f3908b20ea3ab21c6c00500b9094e29d81cf00e6094c1c690a484a73aec03e82ff056e083c129417782ee193c7244e4f81ae3eca724c073072a3af403e82ff06020e3415b8eaf1dca083c17980530196126c39287358bce12bc32f464f8a7605dc0398395220a01f417f8301056e083c129838d80fa0c0415b80270db612ac23c425380a63ab425780cb093a0bcc32f81f98bce1c920aac0a70062406a005c0cb03f202dc05a86db00163ed484590c88017002c0fc90e320a6070405b80b500a6094c0aa81d903b63a6c72780a70e5a209c3a687770f7a422c36d8fb5071a3944233d0171cd50e3636d90a51d7a3b04156c6f10c56376a0aac253001607e48719053038202dc05a80530db605540f08e9b220e0e347da82ad08ce1d34413872d014e41541ca8c87190641343278e9288cf0e540be42ad816a02dc0fc8e9b0016438c82981c100a60ab423380a6871b441c12986db0326392439a8395190e320c327838c8e6b064c7249107016a02dc0fc81551d360784129800b21c6414c0e080ab00a61b6c053872d104e1d343bb87bd0e6a3ed4728ce51202f03a41ca817e9ca7002402e4e519cca003c2354e49a20e02d405b81f902aa3a6c0f090e3055a39420aac1f902aa02d405b8e9a82ab441c0fc8e4f04a6002c87190530382014c0538731100a1fac39688270eee1d3482981c103c605540be83950e6220143f58e851d7a3b043788e4882ab070405581550e6a1b6c1ca8c8719063ed437891308e6b3a4c7298395057205fc00682a882ab1b6c74290fb1d7a3b04378858103d60554677457d8e6a029a129c00b03f2438c82981c1016e02d402986db04a6076c74d91051c9e029c39688270e9a1ddc3de91071f6a0ef41ca90151dca1bc42be5015872a391631b800f20292f4e733853b1cc90ef6776853b2025094e0fc81c1016e02d436d83bd03c2094c74d8e45202e3ed4845839520aa41345e950559cd6128c732504d80a6413280bd0e321160ab274dd0e32116425a722c253077a078400581f921c6414c0e080b7016a014c36d80a70e5a209c3a687771f6a422c2338e4502f2003407482af20aa39aa722c3bd04a60e54233c72f102a1d0c39588250eba07e487190b31d09094e129910708cd2f4e5e98e9288cf127c1c6c49b20250ab685284a31d81094e0fc90e3220e425c1de81e1220e05d40c9800b03f2438c82981c1015602c402986db014e1cac396872f104a209c40a875d0e9a1ddc3de87431ca23ed41298e931d1a003c31b8467055a11ec04282b9014638c2129c17302ea064c0f08253001607e487190530382014c36d8195032e391487390db09f20d5c2c7859b03e63a6c316838c9d370d5c8098633071939167228e2d05aa42f2728c00b03f2438c82981c100a6029c39788150e861cac412875d04a642947428e5d1d82426c16a9124877b002c0f181f91c9e438c882800b20a6070402986db072a0bbc05383bd0e5a209c3a68777220e05e4002800d055e394474d8eec9ca3002c0fc90e320a6070402980a70e661fb4403872b104a1c4c12986810d2214ec80986f104d609dc867805f0bbe19643038c989c9f02dc05a86db2116446489a43bd832607e4871910505de0e5400590530382014c36d80a70e5a209c3bb9107077a3bb47478fb5032a065c7728e511c7e18dc80b82b905590ef636d853b2026393c7da83bc9c9f06540af81571c9d404e36d9012a20f441c0fc5105a14a14ec75e5103816e02ac05886df0db60274051801b009611e424650fb9d0a065472550bd9cba38b472c9017042642f2873c0530271433e13982771db143260fc90e30016431e14390ad1cfd11ae31b846aa167002c0fc90e31ce6) (ReplayFast.packedGroup 6 0x32c24c80b90166001c14380530db639fc7da90ad1cf20b340bb82b300ee39bc71782b9014e00c423f907d011536ae31b8e5c99030d7409b493d9d26411472142ad895e0ab4003800b125624f46408e7d0021320617e84af0cbe179c15680cb000e002c02986950d1239f4864831704a603ac1b5901f1ce20bcc84a492b8dbe1b6c03d807900fe38bc249892b1cf124f60058325206923e634a868904d209cc1b2480f85de0bcc75147fd80f640dc0c880f1101e02ea156c4af1c9e0bf406584af0cbe179c3fe82ef053e001c14380530dbe1b6c7da82ad00f601e47388e790926126c22f88db127a0eec84a42ad8db6032c2578fb505fa198c32f85e70ffa0bbc03a80070016014c73e80bb04a6004406e80a70e5620943e088f91d5a3b9c22382ac91f3198c0658649000e0a1c22f8f9d0976111c775859d1d211ff6003800b0dc21b7c36d87fd21c639cc03d9037032203c42579035101f035c06e81be8ffb032c17e8007001612bc32f85e70be643248528ea31d7e01dc24d82f3088e39f412982ac861b001c00586db1cf23aec837819084a707440ea8e67203e39ea0b9c0a71fe61caa003c0cb000d03b618a80ba81d7421c832405f878a419202dc6db226d003e24c8e3a800b0014006c05300b5001e003849f0936004447c901280130e541ae8bb0800f002436e866d0012001c25785f4800f0734007817300e6014c17480a70e5a209c3a68777000e0e540bf800d04a5001e00486dd0cde003c17484af1c76001c2f9843f088610dc1ef8eb8801f1924004817300e6014c36d86dd039a3ed42578e3b1d92393c75a90e51d4a392410a8c83190e4054053863919021cb433786b1104e180c2f6874d0ffa05fc41480ed01d6203a003c07300a6029c39788150ee21cb4413874d0e5620943be871302e63a8c02f8005000e05fc12a83a706190026004800f0932127c24d8e4f2025160636d83950de2321a007c1cd001e00242c08e4f21c605cc74f85798db63af47768fb5072a15e4772458180e6014c007800905f63a6c0538581001e393c0044581801e002417d90e302e605c400586db0b02037405d88e312da1bc487a45818e6220143f585690012438c0b986db20321bc46438581072a1674742492b88fe24aa638cddb1b9615cc6d547bd8db6321c63e857318e1003e0e6800921c612bc84b807300a6029c0b986db0dba003c3de8e41072a320c643864b190217e43334e41895a3af23ded0e30db61bc46438ddb072a18ac852446ba0b2029a233c2ed2041055641387bc8013002400586db02aa0afa1c6c07d05f202ea0fcc07f08ed055625680098012004636d849d214d00260e6815502e601cc00580530db6002473480a70e6220143f580111d5e3acc3788c8712da16041ca859d1d463a0c17c80dd0175004636d8fb500e6073402980a70e5a209c3de8173071a00440fc8395190e11ac0e6807302e61cb4413874d2032056c23341f98e6220143f5872d104e1ef40e6817300e6426c7284011887e01cc0e6805307ae00440fc8436871b1cb4413874d0e56209438981cd02e601cc0298e531c820e541c6817e88d711ac8594e418db63ed439688270f7a05cc039800b1ca23b843788d2f18864294232844b08fa3ae2621c2f9219100260e6817300e6002c02986db05fa197c7da86630bce43240048e411d5e3ac4751844705de0e540538c8718861cac216882518e21f042b984be9c8307340b980730016014c36d82f3014e1cb441387bd055a111c7738ebf08ca11fc1ca8e4111c6035c05d42ad80a6029c39588250e26017c003872480130734039805300120ab475884471d46406c89d50c980fa0acc85ec3210175406e029901a855b00440e6807300a60bcc3924155893205cc03980530db607342578e69014e1cb43988827100a1ef43f58fb502aa003c156909b072a11ac64390b38de23b9284dc6df0db63b843788581096a11946b190a502ee124a770cee51d7a11940bb847f1c7d0ab60298173095e126403981cd1cd2029c007800b0e5a209c3a68731100a1fac36d8fb5055a055421f872f102a1dc41eb80111dc213e421c85e704ad3b860e68499055e42cc733850b02b6426a007c72d104e1ddc3a681cd00e6404c728800f1dc10ab636d8eaf1d5a0ab475941558db63ed439688270f7a05cc36e8e531dc205543788d2f0c4e199a0aac1cd093202e4059817300e60552770c72d104e1ef43a681cd093202bc059817300e6404c7288465072a11ec23e847f02fa3b8472181930096027a0aac1551dca11ac75e50b38de2160a729c72b104a1c4c72950198dba1b7c2d681730db63bb47498e510b3a406284dc6950d12426c0a7815f06c5426e0e680b9016601cc01180e101de0adc0bf817b072a43ea84cc0a720b604e22fac6dd0be9422e36d905580fe11e2826c35d0c6e2ee281ac2fb017539163a687770f7a391280bc4430971405602981f8855f073403982ae9ca7014c7294e45872a0bbc0e680731c8917d6181865f0bea19ba750c3c513ed05ce0b98e9f801639f636d84ad057d394639588250e261c1c7504e4f8606422a5ebc35d17ad392617482f31d4923e600588f89c771b741808e3a91f31b6c22ec4b1057f14142cc42af81d20d7484c41738db63ed4065817282ef0be48784173857e3b940bb82bf1dda128c0398053039a)) (q (ReplayFast.packedGroup 6 0x1b8436f8493037604fc1ca830d02a60d7474185791c69054e72b85791c5904fe7428ea31c6e397423f819706ba2742041c6950d1205341b58009000e078c041813f01d605a47ca413f83ee0c7c88140838dbe04fc24985f5072a0c34041835d02a517d636d8ea31c6e441423f835d17c9053600480b50162435400481e103b201cc407814d0bd60e541de864f1d5e08542fa464f83b21b8436e853b01d60a2c1e745f580ae07840ec80b5016e197c2f381c1215e1ff474745eb8dba1b7c2d686db1d0a441475e859d180e373c1dc8c7c8b0338fc7478579832e11fc4f243bd8dba1b7c2d680070db63e547138e0d0b3a31f2186c6db17722ec422f8baa829b00240f086dd0dbe07642d686950d1205341b1828b000e3e547138e15072a1ef215fc0071c2a0e541de41538e7e03aa004c009000e0c32004c07302a6002403e82f905660ae40bb82cd0dba07345eb80071c46016e0038e2b0946384c02b805a855f277c129c9cb075a27320a9c009095e310a09fc6df09261b6c5e98e2d08fe31546b183b917c9016e0038e131c1e380c179803708fe0314015d0ef0115002600481cd03a2094c2868e548013414c02d8009218e054c34a868906d6203c36d839500563ab47328ee900ae0854074835d177a2ee4378864b1dca097425685990eea13e43f68747027d00ae1ca86950d120dac40786db077a036c01582af057e320c005863706ba3aca15fc395077a036c01586db057e020a23cc28b1cc10abe34a868906d612b449680830af203ac2c083c91db5020e29d8bd306ba3aba015c3950db622cc45b8bb11772118429d800b0c6e118c0748eb31dda12b410a859909f20abc09f87450e86201440a87090ef61d3c00982a902f200ac04182b903260274721447793960ecc4f043bd800e384c704904d1c55054e00490c70d2a1a2402d836b101e001c36d8e151d463974760805701d20d740a984ad0b3213e409f8745100a1dcc1408e97042209520a9c6db1d7a44143788c0e8013002423c8e788013016c0a984af1cfa0bf434a868906d61b7c00480db017601e424986db072a22dc47188f111b62f4c22f835d1d59002634a868906d6001c36d8e131c123e54004415385fa1a54344836b000e1b7c36d8e151d763a8c72e80db06ba12bc05d8079119e2304249845f1175016e2fa864f218e23e40ac85f50c9e431c49e88f9101e1434863905302a60ef42f5805a877b0e5428680db0db6128c31b88ed190623c429d8e4501763a3c413872d014e030423b8e3e82a70e5428680db0db63a4c1de88e30176054c23b89e9032e390a495c6df0dba24aa5ebc28f0ccd24ae2d6892a927b193c2fa88f902b217d432790530a1a24b64968ee51dd20e543788c90925b1b7436f85ad0932203c4968eaf1dda3a3c02b80cf21da3912496c53b12571b6c1ca858118fa167474948f9800e1b6c7118e2b072a18dc641850d1f29193e0ad864e91cb0a2c1b1464f85fa001c36f86dd0c9e0a1c73c8e0b1cda036c25780bb0a1a01e449585ad1cf6124c22f859d1259193e17e85f5101e414c257865f0a1a179c3278eaf1dca3a3c02b821509361ff606787248c9f1b7436f850d0b5a0bf400387fd1f2a14ec06d83951d1a193c05d47fd8dba1b7c28685ad072a142c3de473d819e3a322fcc007019e38322fac0071c2a0a2c75b447781b6054c187907a861b382c1458e7685f70d5c00380eb1f2a0a2c768853b1da90a3608788050e7900c625885f4800f1b6c7da8006801736ac7354007800e00c48344007806212bc2fa84af0062001c80f830d006212bc003807b203e002c17d86db03223ecc18080e11c92014c23b859909f217e47518e5b1d5a01d409c8745100a1cc414645f9895e1b6c0058031000e01ec0c880250dba239425786db001611dc2cc84f90062001c03d901f05f606447d9830101c2392402985e70bf241d403a82150eea40543f68747093639941ae813e88ef00c4257800705f63ecc1808e4900a611dc751912b1d5e01d4854904a88ef00c4257800700f6407c00582fb0db606447d98301004a39242fc88f90ffa11da47cc6dd11cb10dc403c4510cdd1ff610a807500a6179c80a907509421dd473387ed06ba418a2fccbd71cb9001e0038e79000e38ec23cce730c660a1a23bcbd71cc90c36003800b0db607440e3825320d6395a17dc00b018e032483688e4855b0bbc1748eb480630ab400586df0db600c43fe90e305f617e4186807f08ee11e440390348ffb1b6c7da82ad1cd200c400586db0d2a1a2447c901f0bf20dac15f82f9203e001c14382530ffa24f4852805b1d5a3994378835d177a0a8c1888a7a927b1b6c03d800b0322038480f8007050e014c03b84a30c6e3a8c72e835d026e1d144028731014e031c05f8e85208a38da3fec00704a61b6c03d800b0322038480f80531d823bb4720807522321d1440287310ffa029a47cc00b18860c323fec0c7017e24f22fcc6e10dbe1b6c3fe430d800e431a018c0b901660ab4003800b0db612b4129830d21c6425c018901f0322008c47c85f920210c3600384ad04a60ab473480cb017202cc00586db0062407c0c8802301c20adc7da8499000e0a1c029830d00ea029c39788150e86390431b8ead19023992720c0531cd63204759430d893202e40598053061a3a8c72e807706ba029c82d90a28063) (ReplayFast.packedGroup 6 0xd400780870e42209c3968082801f001c15c82bd07263852005d0e31222003c005425d80ee407c0038e1921223824706805503a20f1412e8e0501c60aa40ef8e270942029c395872f104a20543ae874303e604dc09c83570ad603aa154c007203e382402a80770db640dc0c981ed0ec21d8c40a88050e861cc409c80a709f2126425085991c4d09760038e151c321b848588e0305ba0af431990ca829b01dc0a6425781c604da018c007006209cc13a8e1c82fb00ec00940318012407c34a868906d600c40eb904502e20a1c80f817d02d2078a0bec3c9051605f20d6c1ad1cc1078e0038e1c82fb03ac00386df1c26388c704835d08be124c0be40318012407c34a868906d600c4145831d07261b8436e83cf0012407c34a868906d6203c76880eb203e05dc0b882870dbe01dc230845f1d6e39840e881ad02fa124c8588ea920421dd43f687330e8e029c09b80e3019e391a0d6c35d1d5105f60d68bc082ef015402b8e5a806305c4143901f00f6001c36d8e131c463834704805705e601dc0e3835d006238ac25186371c2a0e4c166817705f20adc15c8e0f1c06008c06080370056403c22f81df181e1bc4713403180ee015c00382fd0bf2126c053872f102a1dc4018825d041e085415b8e1480630bf439a4009800e00240188e0b04f239da018c0090dba095c0f182a9072a095c00490e3000e41a4018817d04da38720bec0071c321b8436d8e0f05b205f2018c00700623e52154c00921c6001c70a82791d6d095e004827504ad07660ec80ba84af001c1398e1c83ff050c07e41f7819a030471c41e384fa19ba007c4af1c9d0026004800f000e05a47054009801e39c402b8e7900ee00247248e750dc21b741e88e6d038e03340f181f71cfe128c81241f7819a0f147388057050e1a5434481f708c2017c1ab836b0e0214320fbc077019a071c02b902483c700240078e711c9239d473680cd1cf201dc0e380571cf6127481241e18602197a0d6c30d075a2fb20bec2bb1509004603e86e120820aca007c6dd001219b40be8009002201f418082b7001e083c72486950d1202dc0ec865f06d6179c0b481db03b2001c7098f951c4e382402b908704ae03a41ae81fe82fb1b84004801100fa0c0415982b704360b8400780d5035904fe0689066801f0044180807d05660ae40048e49039a01cc09f8ead1d923a3402b83c5019a003c80e413f80120044180813f016e3eca09fc6e100fa0c0415982b704360b8415c8e49039a01cc003800f027e12c405d80d302fa386209fc6dd0dc20f4472481cd00e604fc0be80d3035b12bc05d417d800e384c706909100ae0f1480e413f8dbe1b6c36e8e871d9614ec2d6859d19ce31f41d68dce8023004405b80b50cbe1b74004899a80230024008813f000e05a4711413f9d760e5476486e10db61b741e88e8d078a117436d8c2f18763b942bd856f185a146c618405b8e62029a008c009002205a402d8ea3072a002475286e10db61b741e88e83078a30bc29d845d1d5d016e004801102d2016a041c49b2125016e00480111c921b8436d86dd07a2016c22e80d300ae07340398083072a08540a6872d104e1d343bb82a9057241ec09f819302fa05e40748bd2829b126c05380d1019e3a1a09fc0d32105020e36e86df0b5a1b6c75a8e851d7a0f1429d859d19cd016e36e86e100120f4436f86db0d2a1a2424981bb00b612c42cc850706d604fa02dc6e105ba1b7c36d86dd0b5a016c1ca85810a7627a462a8c7d185e2a1404281eb1c61016e36e86df0b5a3ad471b8e851d7a11fc1e2859d1979004672481cd00e6001c7098e151c32015c068849b072a0854053872d0e62209c402874d0eee1e8c15482b9057a0aec7018e0f00f2012400881ad01aa381404e80e5032605e2008c395039a001c36d8e0d077a0f1425885990f060d742838e088013002405880b50022016c86a90c680b739c417980571cf201dc0e080b7016a02c432f85e70936020c0bb82b71c5e083c02d40839cf2126c05a80b70cbe179c73881c1010603140678e2f1cda07d40fb408385e6015c84a405b818a1c92008c011000e388c1458ed08023002405a80b101060acc15c8177059a004403981c100b5020e34a868901060dac008814c82a7015c87e414d829a0afa02dc05b029b0a3c8084083801207840ec80111cd2070437086df0dba020c0a981e302ee124c0dd828b079e0bec0a641e380e617ac1ca81e31dda3a3c25186371c8a033c413872d11da029a0f1c53b1255054e34a868911c9020e36e86df0b5a001c36d8e2b1f2a389c70686f10b3a373a008c0730012070405b80b50162198c32f85e701063ab4773805705e6004473280e906ba054c10a878504b9054e86a8eba8023070405b81d903c23a3439e8ee50022029c39588250f8241dc21f84411dba0f7c28584348107002405a80b121aa020a0a6c0eb061a05d415740838d2a1a240a6836b001202d405b865f0bce01cc0e0880f0106076c09f8153072a078c72d8e8300aa03a424d80cf014e1cb4413874d02f2064c0fbc31d2205078e0ed800703c60d7423c8e0883c7085402b80b5016e197c2f3866303821b7c34086db0d220c345dc8bb104ba1234230877507be012c3f68733014e17e42278281086a14542ef842482a7076c03981c11d0a3a8c72e849b019e015c1ae846a827f)))) (q (q (q (ReplayFast.packedGroup 6 0x23967f2899091c71bec81448db8fe21fcc18987cd09ce19cc36848b7825a095a459c5bf0b7a00a2441d00109c920b626882ac90531a8437747fd80e601d41cf87fc904f0c4485e4825872e23aa40ec54312c9205609782fa9027042c0d0481180e601dc2aa855d1015203e498880d8c7e262a405c96510131f744a3480592fe18f44c5480387461ffe441864113151ff647588a50ff70cb41cb47f784360ac21e6c31907991fd603980710fdf07ac0cf47ed87320f3a3f5c7990fcb1f3436847dd898a150a3ecc07901aa02ea3e8c559055d1f261ef844b08691efe025809e8f7b07e482a83e11f351eee0e881cd03aa3c7a240c0c3090200e401540418082027a3dcc58b09ae0ab23dbc1dd01ee06223d9c0fb03111ec626b85550b0a0ab23d7c0c50072121c04547a7835e1bba3d2c02501e603d421e87a38bf617f434e479f8aca1bba3c8c3eb07d21a723a3c3a10369118e2af848c845f08bc23187468f0b1c2c210478384221c1c81582548efb1a2c0d6477b866a06d23bbc49f1ef217cc3bac44d086d1dce24e82588ee300b4221848700ba1db686e80888ed71c7423384be8ed319943774655a09e40ea23ac4750ca91d8e2b186ee8ebf0e8c16f436984260aac1b482308eb70144210475983de0224844875e8ea7121c044474d85ae1bba3a5c3df08411d1601384228e871b9c337473f84b240ea39ec71700b91cee25783df086d1cd612c80ea8e670f7c22684248e63012406a82d7035e0272397c4fb0e5b154c1e5472b8e2e018a393c71700191c961ef84248e4340b4006470b87ca0f8c34e4709839e0962382c00d205a0d42381c49f09750da62fc877886c30d843478368805701c4015446b80ae11aa380c0cb202d1bfe24e90768db30ba4893468180e2437a32cc0710cb10186029806080bb014c02e417980e605e212ac05704a9022e038808a855701d4155417b80e605ea0bfc07302fd021e03880868273015409c413b80aa04ea09ec055027904de02a813688cb01dc232446980ee11a2044c07101110236038808c8cfb20744084663903a1f62327c8290ea50ef640a83bc8bf320543b445f5902a1cea12cc82504b10d5641283548bd720943dd45e58f621eba2f1c7b10f3d17863d887908bbf1ec43ad45818fee1fd22bcc7f70fc9154e3fb87dc8aa31fdc3e8454f8fee1ee22a6c7f70eb1152e40588028a1b202c3ff44f790161eda1e4c82d079111e641687fa88eb1e9c40444738f4e1fba233c7a70f91118e3f6876a88c320143f5445d900a1d8a1aec82706b90f4e41387b28797204c33e43c9901a19f2009c70900250ef6382801286bb1c0c00943558dfe004a1a9c05708cd0d460748055208d059e0e18166869f01f47e1434d8b4a3eda186c07f08e5029603c80a4814301e405043098d42177a17fc6a506a10bee3528352858301fc23a42b780fa0ada158c07d05610ace03e82b2856b01f415a42bf8db6153215dc6db0a9d0abe36d8550855b1b6c2a5409f80f2027a04ec0790139028e03c80a285531a842f242798d42178212ec6a10bc5095e35184f683ef1a941a741b78d4a0d520dac6a5069906b634f86d8831701ec0c5418980f606220c7c07b031d064636d855282fb0f9c7d34007800e38a20bbc76103d9059e03980e5032a05e20a6c1b70dda06d2075c7c10979029e2ca859709ae1542041c7ed0f49017e1e986e7079500c67a9835d1e4d00462b98ad6801f1e9c3df400b904a1d2a004c05f1da20024018800b02d2003a005c0090062017c0f1807702e21a54344901f06ca0a1c36e86e1079a03ac230801121c609bc156800b055a3b0c74581d100aa03341e290512039002e03b901f1cae397c04183c50015004600481710d2a1a2480f805f06ca0a1c36e80310dc20f34075846103c601dc03d8177035a3924008814d016a07040b38ec302c63a2c81f80cd078a40740538ba70e5e0a8c40a8e4b0e86095a0b3d01f1cae397c0669108829b407c72481ad02ee01ec36d819101c239840e8813720b6053202fc0310012407c003805f1c463b247328279050a392402a8ead1d3a0d7410882550eea1fb4393816703ae411481b8e3d032601c406182c5006e021a0b3c0090062017c0038e2304f23ab41428e9d0422392480f8e6500aa0d7412a876d104a1df434a868906d63b240b882870dc21b741e88e8d019a0f145d3830905460ae41c98eba80bf017c13c828502ce004636e86e107a2407c0bb86950d120dac02f807702e20a1c72480eb08c2118c22f808303a20aa405a80ab00223a1c7418e8106ba41cc81787750fda1ccc38580a70186448c071817c80230744724901f02ee0044858825d019a0f14053901d0e560ae4412907b0eba064c0f6401183ee004415783c51c664072157ce391d323ad4160803700550aa680f81771c92020c03d86db0322038407882a91d063a04723835d042200ec12a8013219a1dd2154c6db00f60644078903703260744724901f02ee097406683c5207109760bb8ea51c9a3a6487f82112066095a041d01f1cae397c72c81c7019a0f1480e82b905760e4c72e405f80ee05c4143901f00f6001c37086950d121b7470c8e09001e0ba402a81d107a24244706825d078a0e4c17f82b906d64074230805e801f01dc0eb9037034a064c822901f000e386470490a11c063814174805503a2) (ReplayFast.packedGroup 6 0x130c7f743798d820de4317496587462592740c78b068939fe806814c9cfb156c3774e7b8496202c0da472d8d6e1cb47f74e7781f603cc0dc473d8e7a1f1273acfa9086d39ce25784369ce302bc056865e9cdf0f841864e6d81ca06640bd4e6b8a8e3ee23dcc55908de1ee2729c4ab07de0b02728c7df033d392635586cc931b133c4bdc6c70d3925b637e8fae92bf147c49449578ce619d472449538ac216b24a0c371131d24a626b89310559123e2dd848e901f0c242ee8051101d247619c811f05f523c61d1809b05b9101620284150051222e02580a490eb3d347a986371eb121a635e862f8dee06b2042c62f0109211603c807d04960b7a317c07900fa0c6411e82da8c5308f40db461180da0a72042c08511e221a222acfcd09f9021622a853308aa3944317838b1116215c7348937010a184415189948c2301e403e8f02891f18442ee44558c5e115444586411329115629086f7091e11541ce869f1ca621d47c7893288ab255c247838b08aa390428986291089115622a8e3f106d11564ab848f071611542908629816602c403d89530b2239ba22ac38b0dee01e401080150a4239ac43a8941035a18a448e8455125202141fa84211e0d11562ac845492af123c1c5807f00f615a44af85211cd60aec4ab85590c5224a425a891c92bf0e2c37b848f1cda1afc460c95312ae15bc4af485b80fe01ec2ad82ba891f123c1ce838b0dee0f3a247c4f9131a0e2c05980b100f6123c2c889631e720ee4460817510b5258e4bd89630ae625b24bdc56b0af625ea737c1751e7139b631281ac891f13e437b838b1c8239ac0d68e6d08aa397c37b81ad1266115603f80791cde11542474e6f80fe01e401080150c36109424a46298dee18a40d64e6d8ab2397c2ac89329cd702cc058807f00f61a342cb81909cd3157c72a4e6784160f521e5c3cb0aa21392732c567092524ce32389328c5f18bc43d86410c8a260243dc61f200d18be1c5886310f618ba43bc245061118be43883330d5e18ba318cf111e1e065c77c462f80fe01f436888191cba21b443b9101110e18bc3188f5e90ef01fc03d84c1098a1f4443b487b90f6218a730c8190f160a8243dce6100f201ec43d8837073a04940de487b9c8221dc0ba8f8510321f84293851510f6436443a4e618ac6397e4368e5d8c7e221a72dc24105b539461ce807900f63942478c64111e1396686083449caf20643c587949cab01fc03c84929ca701fc0044e518ac2081c0dd49338c8224ca727c45f0a79393626284e69c8301fc03d85571c81392e3c785511fe139262738e47868a39162f087d29c8701e403e82dc9c8313441574e3d873638f271fc64110a538f603c807d1c7d263671e886290bf217c32088aa910b263432088849c7f0c6416e48c191820ee44b64e3d8c82233a71dc56f0a7d38e626b82ae9c6f00b402e90dd0cb10f3e10183ce9c6b01e403d815702b605324a3c39b128d38ce868902d026d38c602580a09c5f19c433b84fa85971e2c16583488447088c112869c9c5b1f843f8859e9c5716942cb4e2980ae08441aa477587be1dd2713c2c120aa388e2ac87fc9c3b037470cc1db01753856257843a9c2700b423f80889c1f17fc1344179839603a40bc4e0da0e212ea705c0fb201938261ae8714801b00bc0064e0580aa4262701c051005136ae830808a829f077407b814e992314144c8c4ad087524c62538930827b071482f813c931f0cd41d081f692e3143c28b842092cb159c04d81be92b33e24379494786320f52487c23d03690e0e095838303ed239637b86ee914b1574377484f8d82186c401c6f503591ff626b82be8fdb03c40c4438591ca251c3fe898f070a14cc4b843859006213c3fe898f00e601c44ac87f50342067c487810b03ca1bdc45283850fd925663fe898f13221d54331852112b215cc2618c9091cb1ff4296898e9007200c4b287fd131e23944b88dab0a5a251a6d5c9910ade01dc039892d0fc6198c3fe898f098a324429089589923264435984fa91cb1ff4299898e9007200c2ad86db0ffa263c34f88e492630f9c21b48eb81360b82213c6210611107e20f801b084d239637a86ee9023012c245880f87c21082406c7d3065617841a1480b8d320972402c56f0b3d1ff63fe8804901319dc27247ff862613923fec80f12e21be447588e510321f8440789711022203449887ff0d421ff437747ff80e601dc36d880b12ca105c40447fd91ca20643cb87fd0ffd32062688256903b092c17d480b80e601dc34986db04ae202a407c81d101d209630e85dc903b1ffc03b88e510321f8403988eb103a251c3ee89650ab20c4c3cb864f00ea1ff4640884f013620944414c8180e601c43fa81a1121e042c452824b12470e0c0db481d932201cc03b881d125a25942ab82570822105c49184b5126131f6363836498870c8c02f4c3b8ae6167a1f1c6970612177402883e308412f5e19a82fe97a7105c12e4bc18f321e341504bbd8d8e05241b2499b8ad20afa476c6f90ddd23ae07f88eb11da251a475c0ff00e601c4475884f03421d543e688e491d703fc4c886a9025e229436888190f160a84475498b8b7e00a24bfc6e70ccd24f637d8666925b15bc2a0481d80e601dc26084d1103924ae03980770fba244626288f99fc21f8a476c07300ea239440c87970626139c412c67b1049)) (q (ReplayFast.packedGroup 6 0x45c61fc84e4a2df0c74809516d80a210928b5c64b0d621bca7fac32b22023fd28b4c64115d12b9631e864115c92d6e31f8b5a9abb18fc6ae51678c8a2c0a8b2c64115f5458e06a809ca2c343a4867515f8956199a723ce4709d545762b986f2a2b318248ac515b87e243928acd1590da111e623c88169d47089c1f88ea2a2b3207c28685eca27718f489d515786561ae41e451558c82368a8a9ccd322a3190454a498b85520c2420d898aa29f453c8a886451b354546320914f959e453631e8ad0a1d343a4337514b8c3e19ba87bd0f70cdd451e2a986b3228d45264d286411425451e261857309f5451670086411609450e3628366a28319046835075898641d47ea513f9a121904552513794a219045a250cba19618f489f50cba26e28fa115c22b1f0b432c7c2513f8c8a26ca85dc32b217544ee3208a9ca27318f489bc641135d44ae37a912aa26b02040d14f5f86463d7a899d1032263449c897ca610c8a2e5a896c1e5078d03b619280ec9bc337845a4512b8d821894894c37d0359449e31e864114b9295e52b864116d944963248666a24719243365121809202924d3c63f134d447e1958342a23b18fc3208ac4a2371bd430d8666a23309ac33551178c8218fc52a510f860a19ba6b7c4ab01752bde8878af70c8a190c5614af795ee191c6b751138c8e286a888cb010c8e35e2887c63f0c7a190455f510b94c2191c5b0510984ba0c2430e8420a20f012404f50f1865643c2882c63f196d351631f863d1a8939263028e48a207042c83bc95720ed433618e90cc9bc3192c5a14d67a20637843218d66a20718fc31e8d64a1ff18fc31e8d70a1fb18fc31e8cbea1f718fc5ab50f58216255c86050f1844e0d0a876c2c121cf0fbc1f090e58c3e1772825c5bb209543865af863f172d3f9e7f384e8a1bf0c7433750dd8c8635e286dc63f197d43563218b60a1a30f9c25382c0943318f431f8a18a19f12ac32f50cd84820b62865c32b2169432641e881311b924ae085892aa18f0f143788918a18341a436850bd823a00a27fbcff70da53efe2cf8fbf0d9942e62b98da8916f158c20c88b691cb0e6c47250b382ea0a1a858c1710ff542be26290ad813642a644186d2a14f103c74550a5a1c21b42851c63d1ba9428631e8dd2a13719ec1a15099863a0b8284bc6af0d9d42560fa80ba9107159c40c83131105424e41986f29d3716d43558e9aa1230a847fb881aa10712ac1809082a10f0fbc1f085dc844b089410d8308a1070adc0139054a0fb103c247507b87e2177283bc6d1202f20643c58313202d41d672284e6a0e742d4369506f8c261772836c621206d3abe3078eaea0d718f45cd4d7f8ade15cc6bf50699d2e2062832c4db0d391eae1e387ab0d9d40262619008a0c718f4678467f8cfe1bba830c4ab1ebd239634f88e49faf1fec7eb8794a0bf16d4325863aa0b70cb42da83c8a0b30eb464b505390361b343568b7ca0a3042c7f8504d87f23ef2804c10b2011412e3098308a0131ab4804504780a2125a74ece9d1f093966195810b1cb1411620d824d04b941060eb80baa07f0c7c7af503b8836125a6efc6091bbd04f602a813ca0730ddc1b0503784820aa281ac241061140ce0858ea39d4613aa817c1eb033940b631e8cd2a05718f469250298c460aa2812c61f061140860eb820ca03f0c6c170501d9b2218f46c9501b971618f45c750198c3e0aa280bcfe709cd405631e8b40810f0334043475981821d623d2c4af0f493ebe3568fae9d7b039475e4eb3806e3aca4c6c6a313191d4e06287529c57076c71550138df219ba3b8c0c50ee11bfe06786fe8db3033436c4681805a1a02200c49b08013c9e0ef8f26a023077c76d4f0181ae3c0275fc0351d7d3a2e2b38e8a928f1bec4a3438387320e0a707c3031c1d196605f86589cf301cc36d80771f6a39e2807c6db031e00940c680b720aa0022422c39f108939763238e5c9283048c4a042919fe6239a145c28b052219aa7f9c07300ea1fea7f0c4ad0a0a1f22387c70f1f0d3f0e1a1867b09c93ede34d83669f6701340994faf898613fa7d3c6b70d5a1acc6ff4f958d8e1b1421c4a0f969e345c0858a0e9f1f084417982548083034c0204f8b89a20afa7bdc69d0e163de62e180289eef1aa47c586f29ebf1bec336440187b211f4232434f8be639ca10fc21f069d00fe01f84410ba21002793c4a90a8e165273dc39f1cf53c3e2b083a311d93c0e10c82689e030b3c77cc04b01393bb62b381be810f066c04345f98e4617e41184eeb8ac6095a774c4c509c93b9e26287fe8e231c443794759806a1d62772c76f04a93b860f78edd8eca119c25e4edb8a8e062a768c07100ee3c02765c6d3019313140644ec988f61082761cf7b1eee18dc7b04087858a021a760c1d3026d1f563ea84fa9d7f066c06080889d7b00d40cc81109d7717d43a7475983361d6275cc5dd1d6b1a5c12b454f8d9a153c2244eb3858a022a758c6f90b593abe2dd85dc9d5b084412a4ea58e1e1b4a751c7d30bc20d22064c70f09c9001606482e704b2381438980049d3f42e41504e9d90321e2c7ea4e9b8d9a0f2440b4e998b760c222a7c54f10413a5e3c583489d271b4c748c70f1f793a3e35486f29d1b1bec7e24e8b8136125a743d0490da53a163c583429cc339843694e099c120172741c03300ba10041e987148c5f) (ReplayFast.packedGroup 6 0x487e33386e7243d4a5e94b9299848e1d2a94bc61f20960c242de8e7325291d4e0b58752a52b187c3728666a527019c06f52398da2206418992391f0a4992931d26318194a462b28125236d4a3e2df823906114a3687191930c01089611282b6a4b71a643458362a327197415b500d83ae40326c0d1931b02373292bc6670962197a90cd25b1a1544261d692569f4f16fc8844b35966a3f9440c878b0f2a486461844d98d8e13627d2cfa71f494a2e738866ca5130b7c1708311056d4a1e55092858c7e2a4a941cb9f0c122d52940c40b09a6095a93fc6470c823172922c3ad24472a2c31f8a80a0cb191c3208cc29fb31b0c8324aff95a62ba42628afe9b5b2d1c9118c391fb236b28eed245075a477293ece710cd549a603f9268a4f71b9c33452758db649d293ccc690c9631aa93bc3b3075a299a93acb0112f5321e6438ee918dd49ce3c5927107721e545845271963a3e145d3526f874e2c6a8e9c68d23a54856909817c85f3061490a42b385f20aca4bdc4d712f549b69098434a4d7029c15d4e7f80a217723a9c017024239fa01cc0390ea549a61f08028a21300640139108981b32141dc8c0ca4cf038c09c5265981e3ba45fd508ba1160022186c3ed0619498e91291931d86341a2ccc0ab0b31498626283caa3834704157525f895a10da92ecc350c12309a921d2431609496e65083a718494966618856f185d495e1d986f117623f7c5d64fd99fb21e5292ad1411545494e5e3856f179149462ad84df030a4934927d1d7055d49362ad921d057e0b040c28fa8a497060c15f4bd18d8a2c0434e445fa44a2f42018cc251c0235f46ee845f00612ea61d68ba8a4931aa43688711102e15a47c48f39246148e65b88ee9171148de91b9238a48f134490e524599aa0eb463652439c020a8c6504f658d8e41927b0c3090d3206d2794c337067200a2580c33b1e512bfe5808aff151a298c56985b50d620cb41e54f3d828a05ba79cc4d724393ca619e802882a73d847aa8f2902a63ce2796cf3d1eca3d640a98f2c9b5b1bcc3588c9b075a340a388c6a90e21001602b800497a330e41dc8bd09b0315cc6d64d7f9afe36023c1c0cb0f054906663863f1a1148fe48e82fb066e00a291ecd6b08be373a91ccf7724760ee491c523b979e192c5e65239986e192c61a4de19bc22d1291bc81b102e0eb41d98f89177245ac5db52358d420c040f082b70956009c1128009084219843cf41f5830204540fa814ca4671b1c26d833d0d3948c691886f291db1584476523187660eb45d9856f176147766478c850ade4772801c6c7200548be637879516e148b66508fd7174948ae04d8e64a45305241b04d89824606da5d7c3ad07662eba064cd0b1a0a32d466b8cef01923ffa6c0cd810af63622913cc2b07722f0a912c3b3075a2eea911cced0ade33da910c0f301ea1a7235ac6a90d69487e0b581bea12b080484a521d8ab60ab290dc32d06562eca90ccc27096a30a290bce5710352cd659f8b35096a2cda90ac4df057d3e963558dc288db3e843de846d1f49484e3618600a4230f7c21c52038d66480a907d1bf0d99254e0f2856912a548368fd81b49807434c25e46b58d661ad46014599815e1662564c4c51591482e0f29048a413190c56352078c162cd27bcc5c11ef14816206848ca4073f34263857b09fa04d41b55201880e095a8ffc0cf02e547f61899174a17f1bec85f445588aa205a8fdc235048600a2471c38b11c5474636391d0a3f3190467d51f795f219046fa51f5a1a612e28f9c6450c7a2c02842c0d121093fd63578ff4a3e30c94335514d8c8a4532230c05b08c215fa8f7c0971dd945968b28df68cfb0cac35d867ca3db0fe46a551eb8ce614fa008c56f002147a61fc8ee8a3cf12a42c851dda3ba3f7a8f2c56b0b3d478e3c8843ca3c302bc2cb5175905e45d213cc24504f1136626c869ca3bf294c3208b52a3bb1f8c3e78ee8a2eb1acc2b99174a3b710142ee51d987e20aa28ebc4a9058147561fa8fbca3a7135c8d551d186f6400a8e7c64114d9445e88b86470c7e2b4288bcd470c822ada885d117221547360dc81bd01aa0282773c019004e1082573cee715ce18fc3208aba9c77131471d51cb8c3e472612382a8a38f102412e51c58d5e1aac5fb51c3881e209281dc567012e40ea8b4d1691bb147062548596a37f1aa435786ab183d46f60928256a37746ec5c4856b16f946ee2b9856f16e546e60578590a36f01ec03c81bca36b1abc3568bc4a367105c8d8c3e10581447688e863f0c822b1a88ecb030c8e35ea888d11d222146be36282630b76184c3004ae795ce191c6af4feb898219ec7f551ad8b7e16ec73a51ab8c0246a62578434a34f15cc7bb51a58822123a7f5cfeb04ad468e113908e8c3318640d648698c3221a28d0c4fb0cc61f8a8cfc6a90d5e308a8cecff70691466e023809ca333305c3218beaa32f191455051958b7e439285cc56f2171464e2bd856f1b6946463208a64a31f09d4335518d824a3ae28c5c0ff21811eae0f587aa9b6315ec6d85189a0921b428c3c5bf046e0c22834c6d1044e41a2837c5bb20dd461635486ab1aed460e2da9158a3031b0c34e517f895619aa8bec63f17cd3dee3628f7a9593131c564517ba1ce3e5a896c305225945e63218b56a2ef440c50140918ace02428bad1250de545ce57386451ba1))) (q (q (ReplayFast.packedGroup 6 0x42de301886d0d5618143048abf154e09140da82ff06120aa48c386ed01fe101420880f1156e0fbc85b8aba87cb09148c3859306120bfc1f2804f022e00a24c7c12f131d10ae27c869707de10ac86882ac8857077c2dd8abf0c162a9c21585968c971aac32586f287df1a5c15f82af07de475a887d10f078d1fa62bf817b20861fa28a0c1fb00bd44fe37d83230c3e19a2862c64513593a4637d914a86db0db47f643d187360c7c37d83d08f4f3a447f241d783ae06220d8c1b10f4d1e1e02990c48617034418584bb08ce1e1a884c02f01ca0654063817b243a017287bc0e5038605ea7c5c5571f15433e72582a0a09341247c3509d81c6132c27e505782ea4362802c10b1fa93ffe26184fa83db031c0f6909d00b93f2620888249f5341247ff4fa3821613aa7b2c22723393d8634c868b06cd3cf619683c89e5b155c3774eb3813e0b8273bceb504b9395611182b69c570dc40fb4087806a021a15ac617056936261d08d889c1f189c8034dad8ac64812643c0c31d650be62ad82f895ff015482b477789361dda4c5c1c524cd258e221803300b9243e18e823d053921de1cf890e90b7131c0ba853e902317748c384048f0b042c1504731873e1bba332c04f08410dae7e482a085fb149c5fc418185fa38720b2d0f70ccd029e2dd88768063187c01883a1048a3d84184869902ca0bea018c031014e05061d1809b04824262053c0310ace187c05381410df243a4333906f219e12320a0c61f0062159c0538e690ea6461c20480290c3e1be4337832521d2199c10281150a363ac47d184b1030205043c2865f209616ec13591aa862b01e403f849483eb01ec03f82ae828b0d94136836a81932c047b240a78062159c30f80a7082e4632053c0310ea6159c30f91870192177434b86910d3216f40fa814500523ea403d807f0162029c42d41f5819200c42b38fb50919032601887530c3e461c20481f50d2e1a64064814524d200a403d87d0828b159c08a82f9030a03f41578145028211bc2cb40c983ea00c42048753019200748d640f782860d9a064c61f006207d42ec84091316045434c8697019203f40a285368193187c01881f50bb210244c585bb0d161a642d783f110f605c407b8fb501920dec1b240c98a6e032418a8c251bba36946ff8ba50d720cac9304315a3ba4952064d1bf0da2206418987e1062a499406483a7190d0c5618a910924910c5618a92370cca1c4218ad253077249620fac0310ace39540fa42b5862a197433541f580621d4c30f9187081200a418482b50dce1cc426f81850fa2204423790e903e91cc629b89630dce045473287310cde0a0413f8f3c92c74154255897e856b00c43a9861f230e102401481150ace0ad426f81850fa220440de42b5856a14da3c2c68d0d1e03f215ac0310ea6187c8c3840900520c2443d86a1028a3ed415a837b0d872c0463e42b5856a00a2332d23b0772497215ac6c300120fc42b384930cca051426d811507e20ad42b3819303ca069c07e868f02d21e143b48e0f05351e16113866b060a09ac3008f2d0f0a44fc90c91bf21491e163c28aff244a45023c2d1bf0da2208c2f283c724763e146f046658012136c08a822703723cf473b817105021a7433586a70c921e14332845e8d87159c11383f104fe19ac324816b0012136c08a81b91cee05c434e86a70d861e1433292251b591e1691c87849183105c2ee47538836472a0fac07f24d207d405d9095064a4a4a018c61f00620e8c120831d219a412c15482e1009648d433542b38d8a098c8d542698b7a102c2ee415385520c242de8420806300c430f9005223a053e3a99244829b10748e5403184d2149c911906f04d213cc2768031209609fc1358281046e0c94718841d081616ec159861f032647348d5868f0d8a05340d4815b01fa3ea40148e2b1c82054c4b188c0829b05340a7816ea39b145413446658e22492492983b924e100c6911904b050209fc0f1826b046e089c192906f1c6209a420e840b0b760acc19183050aca187c35088ed0dde1994909860124da485425686a70d8a3ea4923811d239a06fc07b81e52482498c01852418da2429440c9273248149168329286a4870d841358309245b1a643458364a44709a42b2861f231a09a4205851508711d4e1d68587a4fe488a134c2690b0e187c3a982a8a43f050c1b24753a00a089c8098752a43b410c38a45878c3e09a4154827f04d61774345869906c609a48e583250142187c154827f05020c5419185dd0b7a089c8ca906f0ea61be42c381151f52197c3334587840a05340b7851b029d09a630f82690df2161c3374ae782ba0d823c2d2432459161e94c83251c620c5413483f10c3e1a8418486910d321a2c3c28015009e08140a6858715ce44722c3c561030602ec2c38eb095cf44447f283e390322b9c88b426984d20f8c94c861f0cde1b7435083090d321a2c3c2804506f60a721f1c3e304d12cd694c904a87c70f8c135827f245214da1f1c61f06121a641bd8bbd0a6d09a61f1861f04d2401459a42698d42187c82583090d221a6434585bf0f0a011414b8269060619aa1f1c32307c62cd61138753a23a44447f28b35248a206493f878b0f2a442a1f1d297064a38c418a861f07c61a8482583090d221a6434585bf0f0a09a4022804f0532487c72986650cbe495c05b921d0ea5) (ReplayFast.packedGroup 6 0xe7c40e477b873e08f43bd508385b60b843769083092535be03f83031add386603f84a91c314a8e0858886a3cf077c8f352a18d1a1a6c1b2523f8c3e0f9227ac10b1ff613aa205c40b083a13d491f411b873e0ce408d881c921f1b6c2ac87318d4a1cc240ac387121d0e861d08814a53f18f464651bd8aca46f294ec22717a54a6e83e80308493092409882faa53309048255297893a075412c4773819e1dca39ec03308861cf2949c4410d4d39261ef8e48a50f12a42a39054a4ff3eb438c8060a4ef41541608559057d49ce838925c8e0f1c4c3835271893e0bdc83c526d80c61c74935c4670dfd1e1e22380cb093a1e1a932c55d04ad17fe2ff9263895e10f20ecc0dd03b149860e382e904b1380e03a82ef20f11c2e3858e02a4bb034425f43ed89520fb2904c5471f693926226834e8bd319149044345863a0d1223cce4908f217a2318cac70c61495e82c8cfca497333c90cc3ad18cd460655291810c8a484e60d91fd99fe0e9c64c51818c8a3c466828bcb1ccb0ee46194d0587660eb45da48579a0a0ecc42b4e5b8a12140c34e4aa5951e29a453e83b915492a3e93b8a7b074e2a3a71fc45f243117a62d885e89c7b3354504810b168d2b163218ac49c6f156c9254c7d8ace12325dbcac71e212ea61bd8c7c8e7b032c39e86a6932b02fc71b49778582475c7cb80b703120afa4b4c0470265252602781328d4f11f4353493792d20b7a493c04b242523e61f08424910f131447c853c8b2b165447a80ba91030ecc5d4487197f631bc1d38cd690d7191c55a485f898647f42724857875a2eda41bc1eb1ff90db6440836d10ae1b2c443803112ee390c4358609110a412c113824510be249c41b90f510e1249e71f864121ea2522435c86b0c82249a486c4cf2301221e4408937110e396c4bb4887910224dc4ca48819102243431e8645110d26060978e64921b215c440860b24ae18f449348819102243447483ad1311220671e88810c82260292cc263053539961d08565236d267600a801f04a225a44ce436d863a396a042c36d01093976122904a9c87158c20b83148ebf01e403e875e92d3005400f8968933b0e8c7214995863a25de4998e5d014d25a618e8250926f01fc03c840f0921215e92e899524b2215c47a8559126d23d636d80b3016201fc03d926a90af26544bb899d016602c44b48595126e15bc03f807b1cca215c93088f502ea18cc79f526190ae01f403d8f3702ea23d2732c07f00f2399292ec0b3004214d42908434a4b302cc01092590a3214bc21a52599cd2496249bc63f126d496649b863f1329495e18e92491c85056602f815906c1396e03c807d1cb549560cb81eea4a713cc21252498dce487a923c6ed0dce103c30e849705520b5433752419262124a91dc263063a185c1bd8294a47308f46c44eb58ac6105c75a8bd294ab009426e87d114aa0ab291bc2df01ae027a11cc5bf04722f4a1a2c39f047a0b62198c33102020d12403c6e3100d48d607181d302713a163fc82179d0a19e42ea42118422085c1a1508d8d5e423488f52238baa19e41a1521f8c4e437a4b1c0cb12c5487631e8dbc947328e40858d94a42b011439252138d421a8c39252058cba19a21b9c373109d1e7e35183a30f3d47ae282817c87db0fb42a290548e8b00643a240a5808e0292064c0c9005106062588180a2531b0489451dd80da0a5a7bdcb011ef507c62ce81f09e5b1a8c36d8f2ca35b15bc7474fcfa1160f840044e4f9f7a130c7e74c43898e393a563d1ad158e310a8e6c0f101ea0afa8e5c56504ad1dee1b7877aa35b066c6214d059a0a30d41dc8bcca17f02fc02e50bb838e033c2be509386020ada77ec37504c60a5277dc56f1f123f448f586f298873bf40ca8efa958f066479745f9806e0b142fc8c86958303a409c417b81d205ea55fc22305612af625485471cdd2ade1ba8c42952707140f64a5583be0622436c5bb0c1e0c223bec4a707ce10f2396c3e123ad1c3e6d185271bd50d7e02a805706bd17a630285ee88570e6c1c590be8807367c2938de4836f04ac0db40a78bd22b143968ab90d5a029c52a860308062a9c3058609157e2b0483785bb2096089c85d8a6d056609a459a44038c06100c8038a928807100c8c68a6c8807029c52a872d157217a456284030c0601b47c388190f1621b41bd842b157e181456082630532089c3be442b86f620948e591870d321a2c2de921f0051100e2f48ac508062b043028abf08222adc1f8872d1572104e3878fbc8807029c52a8abd0bd22b142018a6d08222afc2e78f8488072af4201841310da1b141318b0108562aec563872d157217a45629203102e3e1a215c403082621b458086c50d461cb455c85e9158a1b6c26885570d3a148c2154abd87e22adc3968ab90bd22b143d38ac69503080c1ce88e28efb1e54540472d8a3e17a45628aa70c162afc3048ac120de145459a46a7893612ea2f4c3910bd214b455b45e98bd214cc55e45e98c061bd40d686bf1572130c0538a550d8229b419586bd15821a9c56385730e5a451c2f4909287130e2412291ad036a1b9c3be8308a35b1a6418443e5870e0f92053c0a714da200c549918d87662b1a0fbcf290052045c0fb50b78df2199a401c399070242fa053c0a7158a180c3608802814f0cd41b780a7216e2b02053c603014e2bda401c3731005)) (q (ReplayFast.packedGroup 6 0x2c046064b978d321a3c6ed863d1baa2d86825860d22321802378c5150a5610d40be84ad105a149c5b086f0971f3724135904a8de31bc45c78d63096a373a5c7cc710de22e3c31f8d5a971f15cc25a8d4c970b1ab43548dae96db0464094802896c320b428a85271f8231c45b08b6d16f718f46d44b6d8ae6428a5b0cdc90c7a372a5a9c1431ef503060e180c0968b070c8844a558d664572486c6a3121922a62388a54914f008c45446838d2e229a280c6830a012cbe37d92ba84930e7c1244b198ac64802560c3872471298601690be938b189c8f8497b832a43da4acc377228120c63658830905b155c41641dd83ba408a1c4c621071122ae24f90848eef12643bb48a9802e4942453c4dd23a5229636d897a90631aa47d246f19a3e34bc2b98d2a8caf05f424945fb9cda3aec75e45f58a8e479a060c0c124a915760e58ac08aa71a347db453d83aa1bc432b45018d161a6434892b489fb04b408e8f78850f2e8c14388a488eb14f422d8c7c86f3130c441428d882e09a42ee86970b7e472c45b90bc850f2e8c1438b1907722cba143c28d16a614045c78287096a2d82146c553172e1874957910b050f154c5cb837917420a1c5c28501171e15743248ba3235a15bc27e8474850f2e8c2a98b9706f22e84354828d0aba19242808b8f15020a1c37d88ab0ab220a41cd92470bea2dec8ae84758df611d480545f589ae1a8415690e7125217ec837904b00a22f422aec553227e2e5a2a9c6450856298227ecba30a022e3c35492af0c060f4490586cc8997086c849417789861ab436891891032205c1898fcd1fe23ef427e909d007a071408780cf0bea05da146c56917461aa414644758c0629845d188310c8a1f345cb881b0c362e82146c5010aba13e45c78ba3114e22a414686030c4e2d4c4ac89c5168a154c2c091470b3e2db40f381e9165e14b45d0871108ea0ee4938905d09952d16301882120a645ea4acc62716a618944ac428d8a0215745c78ba3114e22a496e8b4517423e1c38890bb1032205c17b89c506263f344ac8b530a562db426187a723123fc424f84fd038e038c01e80cf051a016a4acc501171e2e847c388210b022e8c21f8031172e451c5b681250a022e3c25a8b610b3e07943228958968b1bd40d69129071e2c641d98b44a5bb15745d1868b25ba2db49708ba10a6a2d4c72783f107f217745cb52e18a022e3c96fcf87228e208296ecba325ba271459783ad07722d1458c86fb079f0e741e752dda17614b45d050bb8a022e3c7c38711104219242c08fe3127a2d122aed0bb0ab94496324866aa17742ec5bd8ba30df614845d091250e2142ee85d917b8c4a2e8285dc60317463ddc3248f5f114911d640d88210b023ddc17b84b30b3e11d485d48118c46204222ac4550d9944be0be848ca073103c3119036966b188c963496d84c640e24acc96514c114062998501174122964ac8b448d0b2cd483745018a0215765a289591745140628086ed0aba157c2aa8b6d16c2190c5cb917b22160c7c34245018a022294143896d16c24356105852e92db11ec885864312da1a845cb48a58d9614c42808031040e2e5c29790d48f631a8c45246859746140437c912f1036206418987b116c2157c246868507e20ab47748b848f634b747de8ee916f61ec45c252dd8df20fd41fe8b53172e1874337512f8df22e76301866e850f271436d8287165e05d45c24959875a2cba297c6f90abe16b2280c6f90a5e199c336861f063a44ba265cfef099604dc280452f8a5e2e842b486490e222e8a3edc41720dd14be28c85690df22dec292852f16da2d4c3ed86150cce2e8c32489590f9641347de8b9707e241ba4acc6b312b11f6e5bd852516da130c2978b530ad22e7435b8fef0fae1f6c189850d25ba446c8268b96a5bb2e742978b530df2192496f92dd172d4b7e2d886070bd94b7630d911b096205921e6c39b0df60f3296dc10b03394b662ac8471081212528cbc63d232d4b5e66b810b141538de2c68e36a5ab187c81a503d80ea40f2929c04f24a539f636d8e7ca5a70cb41a343798c420de2968c63d15614b3e1999100a59b15644af4e579cae3f92965c1c503dd476e34c833d0676476a964c6a1208a49d2963c40f05514b1630286ab211d4b0e0c4818f03be0ab23c8c79108694b0624b855920aa12421e7c377079d4afe30e8308996b0e9c1dc8cb4816302a4058820ca007097c801426186f6098491452bd8c8618fc6fb52bb87363cb295cc8b30496097295bc0f1031548f6023809e89e313c42b1923d0a5a35f291ec63f24794ad63c88438a56714b46f644f189e248f62b18d7b0aba37ac29584b51a7d13c62ab84f10ac6157495a923d0c7e358c29585151a2a3564356856b098e4acc36688171f9a13ea959c60b256635ca95ac563256a18fc2958d14a56b155c27885630aba18fc6b18d6b0c7a35cc83792b3230a1b3440c87e11efe14546ac52b38c0618242ee85bb1aed102e12586ed0816202e40582faa563137c26e8f92a393117c6124e2d8ade38b429f4d819b0237b26c4c3871b113e3637c8f8c914b1be44525099847e4262267c4cf09a60aca408c811230e22cc20291c8a55f1bec18f866ea55b0e7c79482faa557106477549238732248a954c6e5092d0dc619a8371024e0bfa953c33506e22ef2952c37b245106e61d181b8903b) (q (ReplayFast.packedGroup 6 0xd22583c63d050d0dae0ba810b06d52876459824d0551277e28e8ca893972e9c8028b1c901f2c1c4e5810b17591f5659989f5021631ba399c0510bb61cca31cccef1692335c96b863888ef161423b46f1846608fc01445858b0a282c1dc89cc8daf17c43ba46399ff63932316d077185516369378b3285b70c1416d44798d5611e22c2c3ad074e277a283ccbd07ea32aa22fc7b31f960622110c51f04410d9631682aa861f29248818da284430e8c376850704422e8c2c6858b0b0a117c36384d70dda07d41bd8365061e203a18dc3f909e9088618d822117460e8c2c2856908be145431c839f073644ac6b88d69143a35246628b631a260fe43ea8fe286371bb41d18507174616342c5858508be1b1c31c84d703ea0e7c1cd86f106f60d9418783290f6638e440791850dae1b4440c878b0686089c1d186e70636475c16d801b2516027a407c3a30dda22a4580831b013208fc16d46f18dda117c1d1850706f6098c1b046eb8c7a35ea1bec63d18b9088622f837b0a2a2e8c11086ed0746141c2c6845f0d8e18e426b81f5073e0e6c1b286990f6638e41be83f107c24b2436b86eb18be287427a8d488dd71bc43758c5122062792378cbaf196d1bae1d68a1f2206352a1bec69908be18e426b86ed03ea0e7c1cd86eb0dc21b9c12e82270e9a093458085dd25b2180c1be86d7966e2c841d68b6486fb0df43788d7c86fb0ca483942218dda0e8c28a84d706fa00942de88a904421884407437d87461bb4283845f0d8e135c0fa86d716020df41b246d78dda0e8c2838ba308be1b1c26b8017049a0884213869906ca475c36b841b05512ebe88189f8974749245d1845f07461bb43fe87b706c2098c4944b8b971627040f58b4097470dec22f4b97a496367a50bd2d71fca38f222fc51507460e7c1cd8a1708be2e5c1d383ad13be21c40859077239214745ef84f507e20fe483686b4972f117c1cd839f0746145450b8b97075a2c6a5d0c4d7204208342c682be972f117c1cd839f074614541d38a1688bf0e7c1cd845f16122d241d185150772285a1b5c36b25b52d868318cf488bf0e6c2908b6108be342a5c7c3f112f52d861cd839f0746145450b8b61139a440c5e14b618d5e3a7c1dc92d6942f285c6158b1d13c2042c29090771871285e50b8b3307662c1a50bc52116c22e3c0858a16971f41dc5c78ca096c32d845d64a1793ce285c4e54b8f87662eb483b8bba970b27d4637910319412d861d98c6e942f042c1d989f493370a1c4bbc9f1021631aa2cacc67200a27b218dd0e306c10bce17982ef1e990c3e187831b0b2918e628a863912ee25ee30f903692ef492423d84d707461bb47dd822107c225da49ec3f109e90d1e72283468c731454321863f07460e7c29086388faf280c0858cce8fab3f747d145078a0e1edc3fe47bb9b3e440c52146b59e22484a31cca3f050e37d48818d9a8c6f05c44cd46359656319c4f69103192d17ee34786870d2a1a6c72a42238d321a3c34a869b04464a32110d2c3055d03e607d818e8147145429580a3044203e22d9c4c70af613ea07cc6990d1e10e48d58617087103868508dd881671abc3548c048147028c293852b0a2a14b421a80b316da03e407044039ab2190c6df40f9887246a430b893c81c305f421a84ad017202cc8d483290d3613840708fc125562c0415b84030b6648742fd80f9191e4acc1d68cf68bf71ad435d8c248b67341c9128e008807100c8cf86d1102e3f342d984c709f615ac2bd8dea8b6737145d78ce08807100c31e8cdd1a0a36fa201c6ad098e03e47c38819102e44047e685b31c5e15ec20140f9898e15ac27d87d70fc244047bf86350c723daa070c439235218dc2fd87d50f7618fc07080f88fab1eec69284b51aa91eee35684c70ad61f522fdc7bb0bf635e425a8d3c8f77349c25a8d568bf715ac2fd8d7d096a35022fdc6b30bf61bc666283ad18bd18de0be8435095a20b431b8de91b6a36049598d690d6617ea31bc6371bd636cc2bd86a9098e1f5231bc439235218dc31f8d4e8c6f0ca435684c70c7e35ac2bd84fb0fae44042d980e11ac917ee26391a1188503e631e8d5081471bc428a852b086a05f4256882d017210e48d480a30c2e34b433586990d1e180418e827305623b0a070c6990d1e2d82051c6f10a2a14ac21a817d095a20b405c8439235214b42938b97014637344168dcb0bf6372c070860d01f23dda2fdc63d1b9103e67be8637056e3da2070c6990d1e180c3058601171e19aa051c5150a5a14ac0be91a9087210d405984ad105a2db43788b970d321a3c5d080a31eee111c3018ef7231e1802051c5150a5605f421a84ad105a14b48d480b316da1bc421c8b9717422e1424c80b7015e02e434d80a31f823bac95583f1160200a415b8e0b01c203e43dd85fb0d9a0bdc40f84f7089212dc4bd8f371e7e3c7c03a863715fe0ee4641497b80a601cc875904302fe25ec1ca8f1692f725ec7df45fb8c1631fc1dc8c08814714544168b8516da1a6c27082b717ca382c6068ba31602028c68f81cd0bf5028e051804b012a095c37286670c063efc25a8195142d2e8e4168be51c16303434d84e1039a17ec68f80a3207e2e8a051ce31237a028a5f2cf1717ca3c6a68fcf0d17ca3c12606cf371e7e2f9631b84b51abd2e8e25a8be5076632ea5d0c82d01661a6c25a8d612556) (ReplayFast.packedGroup 6 0x41e216dc6f90abe19bc24980d704410a9e30e8a1d251e1012117c68f0d321802110c4931df21232109c2131ae2191c57c42138c8a2b120d0d1f323ed067620b897a82270cf40ff40f98a420e8c0308113039a03e2089c51b00c2088429081a1045e084c64781131b9a05d408587850f1e15340ce42138426018429082211bb218f40e68dd284270a9c117821309c206840f583a30a4205d416d83130fe220145c242db842608bc169c10b1c990a9e1178213021606840f580610442148496d87550f1a1f3c72687851909084e28a80610a42068463683ad1b49068611780610a3608841d1839b0dda06846188ce7140233dc0ba8513199a14743c2810b098a1e243c78fd10a9a15443ee881309d2116c04083f1092a141a0d0c22107360e8c1178061034233b44ff8c2f0a26332c1098ce90636277a109c1a104420e6c1d1806119da144c6658c2f13fe08bc49e906c839b0c740e641a18a4201841cd81a10a2a33520d0c22f00c20e8c1cf839b057206842908c3902ea28220d0c521098a138461c8a09122a38f40d08e4d0ff61f2c3e982ef1fa2177c2f0853f0fba4b6c969856d0ae218cc0f48213207908be2908221073e0e8c03089c7170e2cc40ba822f054e1f847ef851516dd0a9e030839f07360e8c28d822f168e271c5c887f11fc508be1cf851b00c208845c38b910ade2e920e6c6e7229506863cc87cf1c9906761d6902f1bd9044e28a8d9481f3290431e8a4680c303e408980611cc2180c37390de827705245d441138a2a146c03080f9022641dc6324113844203e4030851502760e8c83b811313cd04ee28a80f900c20e6c316411383d6044c1e390a50f5219d474041138dce0c145ce81eb05d20c1437382b90da6467440c8821044e193c2c0819d03463f8c0e68081006e030c24e84890056235c841866c821f220462740f980c2146c110839f073603e40878b29163a2c9c08985151645044e0f588db163d043e28d8221073e01840878b7f0a2a2da408987cb1c99044e376839f0442146c03080f9021e145409d8b7f16d205d47e887dd08b6044c40c864f03420204241849516b904ee5bf8b69098a0fc427485511042044e7f28b92821f08841cf839b05a603e41cf839b00c205d408781eb0226145459c8e4d1fa63f7a089c1eb0ade2d22087cffd0eaa1f3c726810f0a2a2ce2087c51506c903e61cf83a313760e6c1b5406185b605241cf82a70a3e08841d187d50c7213e41cd837b01f2043c0f28169072a0da41df81751e3a3bc411780e3027600bc3aa87411f5a1f3c39c8719022601842228ee8877f2d2c305860917024a645c143698da62064327822f02ea0b4e1b48b3c845f3c74778819f01c604ec01780bf0e41043e1d1822105b60dec07c8149054e0e7c1cd87d50c7213e4087836b05722b1c0ca82d305ae3c7479a8f3101c604ec01d8213045d043e16d814901fe0dec0b783a3044203e415387d50c7213e479080e302761d0439c810e872b0a9c1cf839b0faa0e8c1b5c9bd075a2722087cf2101c63cbc07f8361072a09bc7a28f4105a600ec5db810e81f303e45de4369875a2e221b2c3ad16e10b6e31c839f054e0884589839b0a360e8c4dc8b09162a07ac3ea81750a2a2c3c2628e2d16350a9e28a839b05b60da466987d505b6146c110839b07460da46668ccb13f617e43b384cd0ce618e415c87eb02ea04040838903120a0cb41cb82ef054e0dac1de85410ef21e842bc87e106ca20cc3f88e8f0b3e079c1df47678ce60e6c1d189fb02ea0cb466987eb0c660e5a2fcc39b05b60e8c1b487d50442332c4fd81750a3633342fc88190d960e8c1cf839b142d17e63f0853f06d715bc66b4369873608841d182db021627fc26283690faa0cb41b582270bf2180c369881906263ba41f8825d0b76281c74d8a048bf30aa474c830907e228142d786ab07950dae1cd83a305b6042c3ea8e5714150da616d822107460e6c1b584e102161f5c4ff84c506d2147c4fb436b8a2a0e6c16d830fa05a333a16dc51f0faa0cb411083a30a2a0b6c08583ad142a28d4262836914860c3c304929914890c3e26286d320e6206411383131dd20fc412e85bb061e3a6c52243698c163a948b842318ece08c216dc5150faa0e8c16d83ad14450b6e11085150faa0eb46c787d513c207ac1d6810704420e8c28a839f057205d416d836b0c0607ac0ba83a90c160da43ca878f0f1615343d487ef096a0f1c0618daa86d307ac0ba83a9065a1b9c2fc86d10ce60da43d4910e86d31e5c3f0839706d2150a2fcc1eb065a2064411864f0f2e17943f78397096a0f1c10985f885b707ac19686d320e6206441182270c9e1e5c2f287ef072e0f1c04082da93c3146c1d187d5075a27840858a3a93c31f5428d851512ef0eb46cb43698c660da23eac51507360e7c1d189e10442146c3ea8b2913762c9c59181eb098a25dc1f884e506261fc458fc805166525de1cf83a30d9625dc1cf87d51646088459384c50a3e2c7c8b8860b0aa2208440d8b3292ef25ec31a47d587460e7c31c880f02920e8c1bd86cb073e25dc916863d25aa18d231cc39b073e0e8c31c89e10a2a0ecc3ea49e193c22c74085851518552ebe94c8cce8c7308841cd83a3074e0e7c1dc85150c712e8e18e914a86d7347450a8b5506d634ba50eca1d0bb90b6e14f82da8297052c07e4b638faa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182450acd1d22062852522cda1220629124e3c6cb0a6e05241bd80130c06271c35486d110321e2c365853706f6006c2de8153206a089c5de83290686442a4e3d22d0eb5254e651863f19611d6e2ee875b06112486660863f1a01247e2cb90ed105904164e38e71020a197a3d3d10705b91bce1b686030d8f00a4459863988121772132d2c122be124209dc6cb002604ec13285368b93180c95744fb8ae63f8a132c36d0c06051613484170c5a17742df8b6c8277004c1b681450812106c580813a828b052436380130c060aa42ee8699028908363658013006241bc8258b1d00a216ec362836d0c0614dc13491ab160209945ae80291f062db480781fe821b02bc082c0b70419004e009852709f5019e57d86471ae5004e27d853100ce1e9c5db88310b92182468b8d2100261dec31c40138986182448f892106ae2d3c7c388171f9a41dc086810500263cf462345c9976e019c5c287a7177613ec3018df31b7217247c388171f121bca2e4cd99147a40245ca877b15ea2ea42e446f38d521be485b866f0c920c14379895321492eee67c860919591e9e03386050c1634645db87a71a452ede28d84fa97531be485b916105b52e963058dde972318fc6b64aef95ea19046f749098c8618f46ba45cf9f8e48ca2dcc6450c7a2bf227dc5b91212173c3048d370a5613ea484c90909f6173c30485b9075a14ac623490989f6173c30485b9170a14ac65644fb8b7213ec6f28b8519e20eb464444fb8b722bbc2e7835709f62e444848b9b0ef645925c8c3570b72173c57784fb121216e459683ad17212e7656c86411b752e463bd85b9170f2a243208c94965b0eb459549098d56242464c8987130a367c6df832d20ee130c7c3810d020a206440b91011f9a004a484c3ad18ce4b7c63a44fb95de173c30485b9170a242c67f8c331212333c66e857309f52bbe2e786090b722e1428f8d37188e0eb465645cf8b72019c64985b900ce2e1467c83ad1be517263238d6c8b732e1c28f85b900ce18142e4852b1b41172630280670f4e370a2dccb870a3e019c2dc8fe510320c4c30285cf18ee17242958c6893633f94410858113620eb464549b1936215cc1d68fe313dd26c61d68c768b7316e45c3851f0c0a019c4d8894113870eb459649b18c0a019c4d88b8d0ef6191457749b18a5618140338b91173a270c3bd864513612e762b986051fc61fc42e683ad06263ef46344b9196f21dec3228ada8b732e145c3851f0c0a019c61a8cdf17221aa43028b8500ce16e43228b430ef62a7a5c8c52b19a12e1e03386050c1634ec033860b0c0a2e1465783ad18912b3e2aa86ee94bb29748818ace970b180c803436b86d637225bac4d71c6d2dbe37d836d0c060c5c90280ba96d302ac8f04b5d8d463e0c5e84b55a57a35ca5a5cd7f1d1d04c6371866e823f04c408f4b478b2e077c1574b31994a182c6674b23864a15e258fc6e50cd12c7613192a49637481c5a049f58c1627d2562cb550c162e6a556c2870c7a2dda523ccdd0c7a338251dcd1d0c16367a117c32d044e42d20a3d19706e1019e1bd82630d8a0db430190c306c208bc25781470cba02ec076806724b1288e13186c51445173e2e78e5694470cd486147a79f0e206418985c98b9a3ef22dcc32d098617222dbc6ad1f9a16ca08fc11f005103de19e80f689f71aac38891890f4e194c32883bb090a47fa009c4c30d5616e42db8faf09f6004c0e98fad026d287608e84d886e347e454e424384860dc250bc5730e2128062b9904893cf36645ca9103147927861c589e08faf279c50083b90fad283e0f283d0940334dc4fac63d1a7d279e5ec863d17b5278637e8e66910310941f08fa0821f043c5df810f196a309a087c10f074e22045ef47cb8f9634d24efce510a8502160958084938f02b47cc49bd937a11fc23e8f06937b3dc42438f089377089c3f9493d83aa419a491d11f1faa089c48ac0ff0fe72594896873085bf0e8c16f44cf8d2e133a3f5c7eb169d1f96113831d0e610a0e141866c8d6f47943f986ad0fc90f2e26186b70b620f2a475c10b219d1f5632187d48b9317242e683ca91b72acc46bc6411a7920ce31c87fb8c8a4b423f5ca0f20ed1f5e623863d18950b7e04d82de88df11bc68787d58c7a34423e9d0f905b91f2e31e8d3c88df190c31f8d3284572f7c1158ab48623026c39883110642159c4b281bd0af248ac2379289004640323d0c6fd073a41fa3c7c4c3259d0e8609783a10d36472a3bcc4c307951d9e2ab8c808ec70e8c16c4731874623aa384c6770ba919d60e481ee87071be439840858706248c042833923f60e2c1b183830d362c6457b46598ae63efa042c3990256021231ccd330c822ab2319cc570c8e2a1a316c4170ac63ae2314c33d027508662df8219061117e623f865888c7118c02045df81f20b622c2d0e305b115e603d9040872b46ec1ca8b7e8aa31bec334454181f20b8229fce9908490d1e7d1810b068d0c362a284a906191476067927081671ab40594507893611fc25c90d3011513667c182568193136406444e98db61a74266c4df09ba00a224ac3e1250d0aae7d9894904b9085610a82ed05550d8e1cf8628843f087c1b1448389560b0223bc0d1252511160398708877f11dc2c289f4872b2e4c2bd8b7486d736c46f243698ade15ac69443658d461d8a177c07505ca) (ReplayFast.packedGroup 6 0x182c57748c18c120184460891f850e190452f48c180c206343048013118221ec48f8e9d021627bc1d38a04923f018466883a718d123065fb910313b50636304860b13cd01860309299031a2a82445c23b1f05135626a8f9280c323040c6860300c2222c486c90d154e18fc558490d8c82191c68848c1831a20ca445c5bb118110ce1228d88836f09140db42538d5e07ac1d783b1214a12dc2599066831b063494c8253141909a6301866a84a717240c6c18d0a4e01820c6c9c7209609144e3904b044e180c03085bb118227d41b689c700262e14365803120de180c03085bb1182222c134904b148a10cc8c3890d16da094c48f80b70cb604340c6866b04fe18c248fc9c700c2180c1348434921b41bc2688557121a434425682ac921b46cc48f44338c0616ec460904b044e09a4219908b121a0ca45574a4597da191c53d491f89a2155c15682af03be247a506c0130c161ad24e3c9c70c1629143208a0d1bed29165228afa96370be412343478da22064189878b0b76177474c83f1044e3f0a030c061253201848258245068d2bf65b88f8517f5295e5e18bf313a613ec5f74347970a01848258347044e004c52b8f8517862eb41d68bfa868f018472e83468fff2abc33d87fe905702cc368881906263ef44158c04955f3f9485a910a868f01845c286cb0062412c113906f07e2004c1a38f85155e164c562c3a7166520ae4158f8509862df2557c3b31f0a44da555c641050d28ee68d8641155127d67c2910a8fa313340c387d0868f27d45dc8287068e27724fac64114ce29344cf8347865a0d1a1b8c10b1c9501865558371002617240308bf514760ecc598406186e2018430189f515fa2b12030c06106e22aac2e48aaf002602cc301831d0da2208458d91470766404c6784b1b87663372557c0130c062ffc18e8aaf1f0d2bf61cf8af4955f20848a390131821270e4e18c1a80c30dc40308aaf0c062bd6352823d070e0d1411181b4955f0dc45578a3b158a27d600989f518360c748818a431f0a089c3988b54955f2aac1b88aaf07660dc418e8aab0b922abc6678b1b19f63f9440c878b200a280c7c282270e62436a557c06100262c5c5fa8c1722063f944ec88190f1618fc83b8be701fe0c4404d82272136220a555c60b1543004c3eb437180261f5c3058371183632645c283a719fd271e3058013138d29161dc8a88941b0ee464a422b86e22b148b280130c1608aa1b8c013141a2e143fd837117b12836009860b170a271c1b8c3b306e1271e53a8641182d270e5da83ad179526c60e690cc93531b2c29b41bfa12a06fa435c5bb07be46aa053d065014e18fc55047bda0d20aa23d0c5610dfa3f12342c5af20f5144626682ac891f1df48f18c7d092202bc04e426b86ea0c643d04247848e08dc014411f866a04ac71540fd8b7a16fc08f401381fa14c4009414d8aaa16242d6401381fa149c009413b8eb604166ba864715f903de69c8641155d004e00980fd0df22e8c00980fd0d9600c409d86f90a221a14301866f04fe09ac2478247029a03dc2ee83f1223a1b2c018810481ef004c1b6868b01ee22ca342c01301fa1b2c018813b091e053428886848eb718fc32080a68d0b1b2c018860305520fc4082911c8a23146c07e448f8c062ea209dc6030d8a41bc2dd82630d0a102409d91aa86cf21ac27241058ffe041488591170986042c4d48641145104ee82586030df219bc16a906f00a216ec21986a106da1d6c93a87bd05b503f609d801306da20440a1813b002603f47e4868b0c061044154836d1022469401291db0a2226c41b3827f091d26c6135848fa4c619aa07ec0130c06461c07e830b863a073412082d9212619aa082c9b110323f9488e40fd820a004c09d8b85091e0db4408830b0c06476c1bd8a450286045428f922d25424afc07e8227030a16dc88e45ff96520eb459f41058bfe04ec009836d1022050c522837b00da2e14247830b0c06147c08289c302dd041692181049387089c07f8831245a17741f889208bff004c09d860306f601b41b688110286490c14e448f8276004c225848e8b6f17fc41885b68bff20c436888171f120a1c1ca871122d6270c6f045b78da22064189878b102e395c1a1867b0bfe121462a85b718a517fe27292790bfd26c618984eb222d2696931866692a71efc06b927c92431b4440c831309d6430487d8286820b0414335486b898a130c5b9867b098a130c1a38a24905720ac272465d8d8a197413386008fff3f9440c87ff222d17fe7f2871110321ffc6bf459399ae282c87a8b488617180c1b6830b10210ed624892c1092e12ac94a430ba38616f434592c706f603dc28f826b0bfe19aa106c09d05aa49f20a6c603230e0db41b78335048a164c18482ff0b7a047c332413b8c06004c09d820d06f60ed40a6830b10d63452185c6091bce12d46bb414d8026083409d8b850d9600c4301837b230e271c134836d029a00a40a18f8316da2c0407e83b50a2a20c40b889210616254a1dac31d039a090416c90e305290c2e1da830b1a1a191c55543b5934a191c506430b9fca20842c088190c9e07ac3f78fe3214a12741da82c909120c2a490c20d0026271c09d8b850d9600c428a8609136224824e3c013148a271a508ca111a32440c5a84a4586da180c19a83e4938f1b2c009820d027600c44e39283148a)) (q (ReplayFast.packedGroup 6 0x407a1d0c4311e510ce672e8a231006460217fc3f907ee31420fbc3871e5207dc011920c84f3091413c838705fe045c408412f825e0e848e5824f111509e634c83370672101413c436b8da2429440c83050c9e44d4170413b8276335a19fc0ff0ecd029e1cd831913c1023e5fa8b1722062762030c41105510066030852b014e180c00c808f067e48ac18e88f10cd645fc0f0433f811e0064053860301360e8c18e875b0cd5023e053808f15820062134d0b906d5023e0538019074601840098603063a0ad413480ad011e1f4c17042b5863a4a64120833e84d3029c00c860300c20c741d18013255e09a419f82270de610a45cf8605173509a6053831d0c0619ac324866f0dca4abc00c809500c245bc1d1836d056a196c05d826904660f940c184cd21a20aba1f2c01307ca0a1c83586a91fca1c4440b85ff1f1215bc9188b3c87cb018428f8013044e02cc21e86d102e2206440b878b07ca1e54316863d193e3bec641443d8026089c059836d212a462c0dc4429802617241f285e110461b4435786ab18290f963ca911f17690d9e2da878e867f47747c082d8812b0e8c04a90988033029c301801906421d0c335833f01260b8426582dc867f006405380610c060c843a1806b067e08f414b433f8c060184053830300320c843a192af0026147c059843d04d10066053860300320c74257866a8033029c030860300320c0e94c9039039909a62c291dc8033029c301806100da20548b786cb1c1e0c74009836d07ca0cfc13486c906060a5c00c87a7044e08fc0f082b70cd22c7c05a86dd0dc6165c21485b70b72164c7c28ac48607180c03080a7002602cc0368815063a49ec32f8303087a4772134c0a7067e0c741b380190f4e464c134443d844e004c1df86b50c86173431e89211a8e042c1434367814e4924030433f87ca029c301806100da205418e80130d96487c36e86e30dce0a5c11983670d920cfc012843c867f0cfc8f14429899a117c15f436787ca0db415a80bb00c201b42148603014e0c7490f86e7052e089c33586490dca004c059881522de1f443688819102e0c4c7c49055091a0fc4238836716951f460538061243e1b9c18e86030cd61d6c04c806d052e08cc11386490dca1b8c36e8013016620541b688a9099a1bc43e8818724ee15a43d183290da21c4440c88170f163f3457e83431ffe2ab214bc585052d1d6e18e82e105ba08cc8c945c98c0a242200cc01904663aca252cb492206335a238c82b15f90f9628f8060876b124496084711f690a766cd9103147d096e8659133229d029e05384a52239029e0308531053a0f941da84a5002617248df806106da204401288a70da2205c05381051f1248c41d983ad04b512961f283b50b920184350840f2076470c34886990d16123e28f848e87cb172425283e48de7004c35a860510ad16e60098c1b0c0a307a2a8ce7113890f961f2860522c90f962dc8df2876b0ed488e83b5053a029c1d980130eb60eb45dc43b5853a17240308013076a1544909860507ca307a2a8c0610b920ed4252c29d002612921dac36d0c062044963840f004a0ed4106c04904190a7603080130b92180c1c5806d06460a7414d8f03060615422e4c0610b92469437947ff9f0a2cfa3f5c6a11d191ef62c480ec8b931724379906f20960fc411382450ffe4472379c5c915ed18b694f8c888b931724030907d00264602252c4a5028d172670780608a7b0c4c7de9116894b0ecc0ce43e5a3fa1914552422b894a14f20cec19d14ea18f453c419d8c82191460b413b877230aa07bc04d0051018607b806106da180c12283090d320f92030caa100c203dc09d80130c0606361a2823d063a3e041c38294827701840c68609027506363f580f706da180c3a991870de60ce41f240f78b920634030860301ee2d443028b4f033a25ec20b88c1039906762e491df01ef172400986cb13ea0634030860301ee06742e48aa081ef1724486822b01ee1aac31640f78b92018407b45c9831a0184365860b0c1217245ca80310c1618245ca8603033a182448f45c98c12182c03086cb0b921ef40188def0c12182c00986cb0062305435786d110321e2c5c886090c16004c60a831d21e21cc2082c9db020a18fc66083a718b517260c687bd148a01842e48603033b06740e6c31d039a25ec120895305c1172615c8609070a182c009897d182a28f45d282530b911ef63f580610c12271c357813b0c5b063430184170c5a03fc3de49c78c12271a3f5c6090c160184577418d831a28343f548c18d962d443028031169d1fae460818d00c2004c3f58d1917aa181468b8ba30df634741d98ca48f4f1e9c16c47eb9182063403080130c062844302831d0fd6073451d4a5f8216391a522c6f90c06437a0c6c8c10c12182c0308603031a0e8c5358a4514be2e52535c3a30c12182c3018d9914bf0c74120873105c202540a94a458d9600c41d186090c1601840098c151bde1abc36888190f1641dc88f863f01fe089c1888d6c8b9317245dd418d918201840098603031a073418e8a3b848243347c0829502da0a5a4e3c01313b5230646091df1182271c506c0130d9627d601887d6939f2f6c3208a6a938f23044e38e9d2292042c51d49c780262f5488189ce9183018446089c713df1b2c01849e79a02190454f49db983a190453b49c78c12) (ReplayFast.packedGroup 6 0x1a64345903b025a123a082c12f0d960414018417784820d7a082c12f020a06dc35780190d9e206430e863f16ae2d640bb83331641041609781b700324234113904b04a61bb42ad86410c7e0d6c082835f8c3e02540a9435b844e187495f85af1fea0ad41af4253825e06dc00c908d044e3e9c4f792bf0b5e3fd412986410c7e0d6c1afcac915750d6e30e83a30569094e2c28252820b1abc00c86cf102e3f3440f850d0c8218fc88b810506b62ae2129c61d257e0aa434b81f5080906de29381b7025e008400c8253051a0d7c2c483a71649162620b906f0d5e1b3c4108581103216243028b8d16fe16d426392cf165118167f1856b074e2c9a2c4c4171c861d9c08c8129116643921d2cfe30c6e40ba1afc3b313910a3630f828c84a706dc010863f074906de29386af004200648468227025e01840db86cf10321e2c7ea80ff1d6a1abc36783a7102e1e4c195863f0c820d7c4f28c3d11b2094c62b41b7825e14ac4f7412f836e04bc010863d0d960e9c31a42319a8a440c50c41b78c7a04bc00c81b716ee2dac261863f224e42b45af41b78c7a1abc01080190d9e208c2f288190f161904118863f12461d6a097c527025e008429581b70c7a190489c883310fe2bb443e8252836f14ac09780210c7a00642c481b70d5e1b3c40b87931032193c195835f0c7a18141d38c888c0b18f415c83b314861fd41294589876634da097c021003204bc16dc63d0c8208c61d38a88825f04bc113908d0c7a06de1d98b9a825f049418881018c7a18fc3ad4021836e0404118812f002b09140c68531203200540108e69084104be1188101025e1abc00c86cf10321e2c2e481b703fb190430240ed8c3e132c16d90b7202612ac076905503fa1624297460594a2268c8028a948b931be45d144d58d4a0e7c1b1823d063a21dc7c6812705c20c8404f42318c7a33740db8ccf00321abc366881906263fc407f84d50462051a26ac1b7025e0064209c6af0d9e20643c5863d1682280c8028cce836f149c080418da47e091434c90248203040435780190d9a207c40b850d1f9a06dc3a1818d0c72190454a841306b60fc483789e688eb045c27583f1087906360db81010496412c0c6441d882e1d9a205c41701fa12bc26a8eea8493102c422824b04922074940841d1e5106de302847500321abc36688171f9a18f40db8b6088eb04040a38395825608c61c38362836f333c3428ffe820306dc0978019072a11d435786cd102e3f3440f850d10320c4c0808b3b16723ef41ad83f120de2d0a080c5c70d5e1b3440b8fcd103e143440c878b1faa447c113803b0c82412c2e49005020233244828cd10b6a08c48ab45c993fa27ec1ad8a0488eb0e5423a863f166e190420b897b14a111d62e380190d5e1b3440f850d10321e2c40b8fd5223e03fc1138eb520963f5401d86410c7e23fc65c8cc113f216d48ab8101046317bc2648e29042208c21cac395202a006435790fd0d9a20643c581471faa205c2b18f890c7a2d8466e8a03195a04042e484748d0b15cc67f45c9863a185c67f912514a911d648586af0d9a20643c5911f1faa00ec40f850d102e33e42e485b522ae0fc42f784c90a9e38a425b8706836f04bc00c84750c3a14ac0db8303a3861a2c34c869120fa103c30e86a106061d4c24741b78d5e1b3440c81b70f161abc195910502ee40144fe4475825e14ac1cad0150c7a45dc667436788123ca21a3c247209504be097813b054f14c44f741778626130c7de8685220104ee31e8e6519fd04be09789ef0fa504be3e980190d5e04bc36688190276333466d84c30c7e32f483e8cf30b6a4b3c618413b8fa60064357812f0d9a20640bb907d0276429c32089e7152e0d9c53e41778fa60064357812f0d9a2064189819308ea441431f86f31972240430e82a7098616141a3811b072a05da1a3c6af06560d1c3f4411b908a092c08d881d0d320cdc202825c8fd33a6c66047d3803204bc87e863d199e337426190ad227511d607f81231d3a2ce47f88b3a825f1e9c09284750fa6105c75a812f044e1ffa23ac0190d5e1b3440c87e1024a1f4c20b8eb5237a04bc3b3822709823e1459e8b3b0ad611d23e9c6cb0c7e1bcc48087728fa313449278f8a8f4f18f435a478f8c7a45f21c1c6db0aaa0e0a096d0a700610476096811d11651dce2b280310c3a01841538411251e093450e45fb9d1649a49154321815a0c842fd82d88eb70ecc6b947438672063412280fd0de7190494245ff8bfe2e4a364c63f18b1063630f818c86b7130c357835a8cd3188c12292c68cb7091480c435b8b6a3a6c2f7835b1f5d17265a08cf90b6a1722326c5b50c9a17b22dec56504ba39dc8ca85bd025a42f231cc641152d181631e8cdc8b9b105c80c45c990321e2c40b8feb22ad16e631f91ce8b6f191c53c40fd97a6390c07e8eb484930e7c48e843d04ba1a6412442798c4609e2188c3a3062116ce37c866c87331acc2d942238d0e088a0f8c0cf03e102161cc8084825f260409740618c3a01822c9c5591151161601288a6899716f431c44af89a62c62238c0531c11073e0e787e8819b0334930445f83921dca0f8c1c903e10a36721828c88172114205443d908a4ae2218cc170c8a29e21d2c3a716410e061d28828836f18fc59b4085870206dc04244298132426219cc339073e185c57a43e58126))) (q (q (ReplayFast.packedGroup 6 0x305c018802b004200543218c17025e16da015c01500423004356801918261b34410802b17f2451c611402b802a0084600802b17b6304c09284b517d6046453c8645051a305a08cc6ad0032259461181e50cb1045e2b98c228057008400a802b0a562fe2015c6ad0042005400c86cd10320c4c3658fbd07e200ac745810394f219141298c168057008400a86ad00321b3440c83131f7a0fc45f58643182e187441282a90b5e040c01582868207008400a8beb0c86305c12585b68057006435686cd0986205c79e8bb8802b00ac28d801482030e1c08140158056040408b8015023103b673480ec8233008408b81190c82046c4cf8a6f149a4024538411b82021724015411980560a9c08041178a4e00aa081c39f047621141258e7b036a049c1b3402b8042006408d802b0202040c32088630319040e084839f0476092c07f8123022e049c21e83f10da6206418984eb17862fcc4e981eb06d6412c8e24101804218f44e1408f83d640bc080819e8057023c08c811b004200ac081864114e5040e58a8bf30d96440c09689d680570464047802b02360084365864114de29348818333133d00ae08182b90232023c08d802100321b4c41088230b021794094813b0056223c44889b903d63f8c09783c7093a2c2c25b82e9127900ae00c8021023604640478103027600ac88183be805704a409d86d31046179441085811032193c15c847b117a22fc4e9812f03d63f8c5ea83c705d207542b4849d096e016c875910d21120b74083802b0fde05c4711835b17e104ee365812c82531b2c5848bc322060ccc4e641038232023c08d802100321b2c3698819102e0c4c094810317e62c545fe90090666275a094c641004204640478a6f149a29c42618fbd0d5a0fc48378a6720b629da081c6d3104617944108581102e3f3440c83130252092409d8891161e2c444dc8ff103d63f8c08183c7093a15d417480d115fe3eba09dc24902762fbc88189d48277092436988210b022064189813b171e3ef209dca5717f504a65848bc3178a440c26190ad1399023e08c811b00420064369881910461e2c2f2863d033a2f2c58b808f17ea42b483b867b01fe26ec1a141198042046c09f8e43082e158c00c8641036e2c545398239027603fc08c8129233a22cc94e41b78032008436988210b02205c7e6881f0a1a20643c5811b027e190420b85150ac606dc5268a7114d22184146906f1fd61ab4181899f14ee1eac4e783311fc616d4326915905d615d427f84b715fd06de00c80210da620842c088190f16193c40b811b1c86105c28a8563047206dc126813b01fe046409482b511662c447b28bd2827704ec73b42b58d5a390c2b180ff023204a427788b317a6089c86089b903d60e9435b8b12849b008458491b51fd641bc5e685b51e7a2e9a0dbc4171d1504fe08d8021003218f4320819d1796304409f851517fd04fe46388c50da620842c086ad036e27647f187ab05d212742ba813e836f026c09283a31dda306c0f28c3a82370064010824d05b606dc36586d30c7e16e440c8be1073e092c18982b505f63e9c34c83212512097408d87be836f1b2c31f85b917c22c3488189d1072a06dc5f143958da6206418988170d5a130c7de83f120de2fa42da8f3d17550b6e01085b90042093416d81cc86b705d440283c085bb1b4c40c864f233a321c0d142db8d96190431f88bb0ee629b2126c0210f1d07de4d9810b15a10426721812b081500860108109074e0ecc64f41779d6a105c11c813b849a1362084c0211a120ee461b41018212022a010c13b004219045474021804204043d380f903ee040409d80190f4e00840bb86cb025a1abc36788190f160efc80283b30b1905de28a83b310e104ee09d8641154904ee010810102ee03e409d81f7908a08ec0938117087a10240fb423b84960bec11d8699238d0ad607f812708e908ee125884505f64ab434c904483fb393477480ff07e2202a0bbc021003205dc28a823b0d5e1b3440c878b03f908ee080823b04931b2c199423b828e05de36581770042040400c86af0666145436788190f1608ec1dc922713960efa11dc4a5141505de11d8019004204040bb84128477145401041778a2a05dc31e8ce9215e333a0bbc0f900fa1abc5ba87b9104e1cc411386cf10321e2c31e911f168101f603e8079126e0b72080c10105b608ea080c177039a04020bbc0210202145409781768203040411dc6f30476073487e411b8246046c018423b804243f436581b7806204be07c812e820b04ac1244021836e008411d80150209093e1c384d50d2a21da010c1050042006412782b506b61abc36788210b0220643278641072a10140f58fe30fea0e9c852849d10ca0ec41d7813e880b19041d38a86872b19041d389a086b721140c642b58c7a0e9c1d98c98849f041421981b7804218f40db423b820a04ac15a835b01fa390c2b184170476093c26c435b8042041415a812b04920b6e320863f23190ad60828021072a0b6a0dbc3b3242504be30e82b4820b0414097835b036e39a42e480ec86bf14c401841b786b604140db812f060626a21adc105025e0d6c88581cda53207321adc105036e04bc35780190d9e206484682270c8218fc8259019039a0fc41ad41cd8c3e07321adc53d1571041609786cb020a0cce01882538d4241f48e1840f0d22) (ReplayFast.packedGroup 6 0x15cc26483bb20920ef428e43899852315c0f585151402314a1b7c36f166d0e1e293836b81fa190c1b58b070c7a440c6a3436f875a2c821b5c63d14350d9e08583490ba63f9a1b1c9f9075a27921afc33900290b2e20f8f7283470b2c0d1435b8a2a2b6219cc1b508562bda180c6270c210b7607e8b0685770fe474942a78646185c77e408f8aae023a0dfd1b7037d0a761c98abe84570bdc115429787164502145c20900bd08c6118829c84a7448c8d6423587fa0fdc68e411985d61cd2082c1050231089603d807f057507fe1ce8e7c836b412c0104061a4d21442010c02103fe01841d181b508224a442de41b5804207fc030861d074609e418e89b1052e089419c8301051501860ff806103fe40a436581b503fe10541f880210032094c7d386990d160a9c35085850ab623d411a42a787c61b4a0ffc9ef004107360628506836b00842b0887b0d9600c416e81ff0df218741d183050cce05942588eb10a2e079441890a52489053e02381b480430a9c030887b00320d7c0a781cd10621b34410858106b60d8c6bd8d6b1aee331c49c893b143e345432080211fc61eac0ea88aa86c718fc69f84b51bd507360a7835f054e018443d827906ae03f400c901910621b3440f850d10321e2c1f881cd1af631845b28d77198e34543ca85b5075217bc3c1854e839b166c270863f0e1d053e0e6887b029d0d7e28a82a686b735646db84b51a510d4e2638f3c854f073407e8019222e442c16d82a70c82444a08ec697023a472a1a2c37507990cfe0b781490a6d0ce6871925b06110cd62cb84b10cd905661bb8158844b089415b86231dce4652192c0fd22150c86030803085bb1a84476869104a50b6e0858957202e1b32153c9a713650a8e7fb900484f321ec00a4191816e06240c8426f8dda0b820dac1b5247a02b415b4253a57e00c2093c6f9024d093637e8126848b29d43238be68487155415f423d8d5a115211ac8b309d1085637283ee83ff187480941b7815646e2095c35321020852076c0ff083a03b207ec33901f90426025928881fb03f489582a681fb03f44a082a681fb07fc153877b01fa0684153810902561dec334861f175214da084c2a7025604243bd81b683ff4a9c15341b781fa068209fc26f06c104ae1c3813f22560e1c09f877b02560e1c09f877b01fa0e24888413b986632240f589ec825f08f46fa412b842603f607e877b025d03f619c813b048a04ac07e8669025e0cd41b78747254e187c5d489a8825704ec32d813b048a04bc1b78bd7025606dc027824c836f06dc13c413b867204ec953812e8277094c2938803025e0e1c1298af7002620c436688171f1204ec720814705b6221417e898904d245aa09dc12b17ae08d47f686e7095e090c2b1898f066a200c7c191fb028607fc09d8e7104424084255816f05120592129caf7025e250412182dd0abe14c41818253064a0a8a181c09d01ae0a8a16ec6cb05ba14da17ecdf705f70eb464a42dd900604bc4a0824315ee004c41885510d9a027440c8313028e453c16d82dd07e23ef45ce42dd876a129c24842db8c7a191415acb03075a2a2a033c5e900cd0abe35686ab1b710a361468282854f0e1c09f42a39ce216ca146d0ff21b90a0e87f8df484a73e6c47c8220849f3854333424d8c3e054a11ecc9705462be211dc63d1bb106d691b82d8827f04fc1b1823d063a0d148718163052506360c681b51b3908e600a8e3e83fb21c491381f9875a0ecc5d6413f900604fc1c49180836f24cc72f41b587ea0fe46b8418d87ee0fe46a4413f900604bc71f413b8506199a097c803002904b60c8915f24ed04a635e8fe8824f1b6c5674125a1ae3752091d1c1057d046e10183d4823336441fa8d64820b0fdc1fc8d4280131b7c36d80091f9e041208bc5f11cb5041624b81f8820717dc3c8410184da46aa076ceb51c86105c2b19281092e012426c8239013a02bc82a8fc0811f13443e883e1055d00ae35586ad19bd00863569182802b0054010810517d6040c08b808f0056040407641058206045c010808f002a308c00c881b1032191c1898a79020a0e7c125838317f207f460541178042040c047802b049e0672081c021002a023c01589dd050e440c17e408f804200540478103119e0632081c08f0206008400a8bcf0056277460981eb00320a1c8818bf90a2a105c2e68c01044e1adc8ce833f1815023e010819d004200546098bcf005627740f58103182e045c5fc847b057207ac46588cd00321b4c40c88211046193c18985810bca167c1e3849d03aa0ba406892970afa1c7c3e08473011e2ee40ba83ad097641342c141179826006428a8c010d5a045c7df4103802a00845f585b700560734081402b8d9600ac1af8119005615841028021002a10c41d1809b0a5e3e6c0dd849524550466015851b002a00845f5802b18460064600852717f2206c40c831323aa14c45ed4103802a00848cc402b80420054365802b02322fac0818bdb00620054010851517f2006460b811b07f2048c611881b10321fe4189864522e229e433b8311044e1752081c015004204645f586cb04a60054010811917d600ac28a8bf900321b2c60b811b0246308c40d88190ff2040c04d8e8b0622220c1f882270e11046e01080150a2a2fe400c8287086241dc85680ff233e19ec8d183108233008400a86cb0c86)) (q (ReplayFast.packedGroup 6 0x14c779806b02f9078604380bd015e1f0425c84870f923d4208bcf55039201c424e8087017a045c12c84610f8214e425c847b08fe078208bc08700a63bcc035850b1235021e21f80af1d4e3aa40438f57088e11047798f5101b6034c06c83df0f923f847a78eff1e8610dc27c850b0a063d542ce81c91e46015411182eb1eb2045c3d14223893a01c405e873508c211ec23f853903c33ee47a9411785ca088c7a64087887e02bc0438e49094a17cc2858505099a24c47918f5501b6034c06c89bd1da201547a78eff1e860a2438f845f05ca07847a64087887e02f405780a91d4e3aa47ac849f09d23d542758f510eea1f2436b85e7022e17dc27c850b1e4601540e980871de608ac7a780d701ba3bfc7a180710b3a13bc78984f3009e48841d0894903260bdc19044ef833619544c5422b80aa3d547ac80bd060a13bc77f80d51e86017c863822a89df3d647aa8055017a01c41154087893e02f406d80d301b23d3c77f8f4305d601c4877808689d713a47aa849f017a110c77980db01a603647a78eff1e86121c144859d180513a624f843f017a3f848f58f511ea6110c03b847d1de605a406d80d302ba3d0c7a78eff1e460a241758055038a43ba26fc15d1e45133e057847b08fe46c47a94087808a0a2423d847f1ea60f84043842109e63c4a144cc8705123d22043c4cf010e176c7a444db8326065c79980f11db5134e5308ef2899f108c929847b1d7e3c4a266cef308861dd47a8429f8c3a00c210cc60f043106f60de829f2161105619686d31cc241cc20a8822895709040da42198d821a7c36d8eaf20fa16ec20d84090d3a13a410c8682882b089c2f289148827104c6818c9b075a37fa08ec0310c3a0472209cdfb0c7a21ec6f84321818e1cfa160c5390b1d073e072853b039d09fe2098a62848f0b1c1e34243a35e00520a5c6bd029504062dd860f0d7a040211bc3130f160d9a0c4c189194e0c8c8158e911a41062669483ad1881061e31292ae825b1b3c40d86ab1a7502de8438f97210e02dc241866a816f0c8c05b812d046e3c9c843807f163602dc096908700fe061c3f687b7210e08dc160810d031108560718ec083130a0413f816e816f421c18482a9036a16fc72982c1223625fc05780b70642085205bc3091ca6421c16080b712fe446c2df82a9025a152411b8f2704863eec0188188848706d405782a9082a493410ac7bf25124442096c12d04860c22096d0870d2e475c10a812c8487090c84384828487421c03f866705821b9425482bf09be091a11bc07f0df219bc33390e90956394c2ee83091cde014411b85550a8e2c8c75842378f7a090c11b84cc830f061c123440d81aa441a134c019000f0ec436282690762185c13184db0c0213ac00391bd09b60ec42e3869309a6133c2068b5c899f185c1d884cf0d26098c2b286a309de1da48ee85c704662bda003c4eb04d213b400344ef8b8e0e8c57b40078b8e1a8c1d8861709b610341ef842317a2113c00344eb84d203f42e384ea89b703f42e384db09d726743af8af689b71a5c2b284fd04ae17042e384db0896108a26dc5c7081b025457b4269876215941348697081a0c5427e91ca881b0ec41348697116e170434882630d460dec7b08e3516a509a630b8269081a101c28a82b284d3185c8de84d1099e3ed46d64125824a09a46df44d5881e00c225dc17d24221232252c5f31c29125624d847d0e010496134812480432cd40104491804206b620b82a88297183c0d6411d882204742ee40c9960200a4064900f0295123e36d855911c9052e19e814a88eb187c8c387530d8d1156362906f0c1a1152129c10b1222094a22ac26310d50eee1dd8d6e887b17340da44338c2616ec26582b28863140490885dc883b290c20e8b9a8813102420d8b00883b042c6cf436f8746149c102809b06de22047cd441395a6042c4da440b87f22d5a202c61724b10ff635885731c9d08d611a91ec8247155c09143ef81764184110412389a2048a1f1c26322850f560ca90d8879b15ec42d43bf88b6088219dc33b20050ef689081068297136c0a543bb816a02dc32f43b585b2438c14943b1863e0052031d07100c50e563be8c7c8727159c04b90468713058c0b48964847b15cc11e411b8632046a1c3c6890cfd0dbe09091ee82370e741c5811a86bf1914541431f950204ea129c1751c7504ee00a813b0c16171c70787d6827703f431e813b04a60c7c1438c23233e327c367908d1032172c28a92cf1b8a2cbc2638dda863f0a1c09d8da305b62922129d167027718f407e835f050e0e1c09d836f1036205c7c488190f161bec18f8389200a0ee46358b2f191a094c64143898df60e6c8818bf9165e0d945dc90b318150e1e4ee83b913e10dbe1b785c7077206721b7c6450c7a2a2a1afc35f06d719247af435f82763ddc2b490d4827703f400c8b070c86041c113863d211a2faa083c1b5020e04ec6b98339036a041c09d8231997e0eb462c413b81fa06d419c810704620d7c31f8cfb257a0eb409d8c89140231d21b1c3ad13d90d7e0da81070c7e08c48708dbb147e40242938d9a846303f428a8107036a08c4870414f829e4a22083c0fd0c8618f46bd838706d6190c1af833906c60dbc009881b10321e2c19888171f121e5c3548389075a42443ca8ff311fa32f408385cb04523cf428a8cb914aa) (ReplayFast.packedGroup 6 0xdb401981c500a6033c7538ea900e603a42ae83510d76023422f8259093e126c7ac8f530f4a0f9c1ac80ab06ba083c014804d02423d24043803e81570f6c1ee872e811b258c389904f06a200cc00083af05e62a4c0c981971dfe0b3c8cd408b8e563bca00fc01f0119021e000847b247a121c77f401f810e14840b18ef3003e3d440458f5112c61c7423380c702fa0732043c08702c63bcc0b08f430a6e007c7a8808b0066031c02e871d08ce141437f8f54811b05847a1401f809e021c7538ea90e4a0f7c210847b011a3ccc00f8091004603cc0778f23015216ec7ec92210d7a14da054c3df126210e421b925f0e763d4c27c80b909323d542ae853b0e82055423482b710e9029607a80f307be3a9c75485d71f5648842848438812303f44a4401f810e013c1ef87250122007c00e836d1cea18347ab4091822a021c027872507be11d4210408d810e013c392807b01e222cc1ef8421011a159c0d5834724810236027872501fa0aaa043c52b010e13cc7a8808b09c214540b18ef30066258c38a83d307fe0f640be8f528117110c0b18ef2810f13cc2428f5080d70bcc3c3406982b63c8a01bc49f093a3d640c08f548003000406f8efe8007014c0e4849d05de1c5c855400180d23d540018f430b3a127404380bd00e2122425c87c30f821f1c844845d00d607c40448001006e00b422f8f491de60a047a78307011901ae0358f1300063d0c04880ab0326065c081406b80d23d540018f430b3a127404380bd006a066c0668f51099e47d40444003800602bc05580ad0fb2037477f8f4f045601ac39180ab015a02bc3ec8eff01b23bcc0168091017a1ebc2fc808b1ea23d4c23d8e6e80d702ac05680af0fb23bfc06c806b1de5024629c809101523ccc0528eff032e06647a18f1301b20374069804d0525034e0018539012202a479980a51dfe066478980f300d23e2c09940a580d2000c34d853901520afc2ac86ed1f163ccc048819301aa3d0c0ca8f1301e602944b4834b066e053a054c0910326000c05587b28123021c0488eff01523d0c06c8ef301a6056c791811702f603ec799411783b21d3a07dc0dd1e9e0364779808704361a02069c06903aa3d52066c48723ea00e2054c0691eaa07242ce80bd03de01a47aa808724d61d92048c0691eaa127404380bd01a6035c06a8ef31e9e3d0c029859d00be0f1417481f10eba033494b8531120d01a604381171e86071c7f08f5100d23bcc4b180330e2a4224048803903d902462828599036e3bfc08b8f4301f63ccc0ca8f13008e000c0798fe11ea201a477989630e2617ac04880a90a7210047a983e71e52028c4b440fb9fc23d440348ef312c61c4c2f58091000602ac07d818b2022088a0dbcfe11ea2045c0348ef312c61c4c2f580911e86000c0558197036e3ccc7a980fb0316036e29c840080d3024408b8f43000602ac0698eff043a036c0488117010e01a414440919fc23d4408b8f43010e0a7406d80d31e9e3bfc243809100be0f142298ca2853b064c7f08f51022e3d0c0e380871de600cc3b881ed83da3bfc06b83c51e9d0a267a78f4300be3a8210ec1970f663cca0dbc19b036d045e08b8f51015202bc0568e1d1e9e02ac3ec8eff01b23bcc10e847b08fe1cb47a9421d810e298438a9089000602b44ca8c870572087208bc0ab015a02bc3ec8eff01b23bcc0548e1d1e9e000c08b822b85720b1410ec2bd1e923d3410e82b0822f121c08b42238a72088a10dc0030d1e1a6c0568ea705720af410d422388023d4a10dc29d1e9904ce0c980fd0265078624d8f52836f136c7894103a56e3cca07bcf33157a3d4a06fc08701a603547798f43215603547a180d71e9e1c6c38686d8819b0f14066805f11f5000e00180af1d4e3aa408180df1dfe034c06b829a81bf000c7f08f510a0a021c05e848701be3d3c06d8ef301ee1c0c7ac81b70efa07363538f52836f3d4424380810006021c05e8ea71d521e8c0db8f53093612e42cd8b68836f15141868f9b036d037e0018fe11ea2121c0408ea91d4e02bc0818505060a07342298ef301be07842d28f9f0e7a127c7a98f590efa15143d141cd93221e442fe866a8207141422881031321000e05780ab015a3d5424e80030b3a3d0c06c87d91de63bfc0e681e1810e02f47068a60839b000c05580ad015e3d542ce8f430fb23bfc23d847f21a23d4a08bc087132903de3e2806b810e0762001cf55093a000c0358f5307ce03dc77f80d301ae3bcc7a782eb022e3d643e284830e2e122c0e640f79eaa127407b872908ce045a07bcf55000601ac7a983e70152078477980db01b23d3c7a182eb05ca3d647a6848308f63ed46438ebf0ab23d2478991cd043603da0f0c49d010e045c3e281d98e2e2982035c49d010e01ac3e2871705d23d3c06b80db09a63bfa0e6c9631ea101ae04380bd097211fc77f80d724ba3d3a001cf55093a01ac77f80d301aa045c7798f43010e02f402987c50f821c5c22f800300b9045e04380bd097d01ae7aa849d010e02f4057807100d63c8c02a81d304b215f43e08473097211ec243847f1ea23d4c7dc85390afe13e43e4406b9eaa127404380bd015e02b4054806b1e8603640ec8ef31e9e00b4939805c80d701c47aa849d010e02b408b84f903c2117c02980011de6036c7a7806b1ea6073415c82c5057a3d243fb8f4c80d7)))) (q (q (q (ReplayFast.packedGroup 6 0x72403b8735007e3bfc0228f510082002c2ce80cf00663d4c25081c9009e3c8c0348f5905d60bc47a78f4d1e02064c770406987be142c8d4404f80063c4c071800b0b3a033c0198f530942072425e87c50f8e417422e8137075e07ca022c041007e3bfc005859d019e00cc7a984a1039201dc0018f1307b211f400f8ef3008a11047ab815d051e3c8c7a7805502323d64252804d81521d242338f9c808b03f401e83f1019e12e43e287c70f6a11741ff81ef0216064c2318b4c8083002c2ce80331ea601047a8801f08a63bca020c43f007e3bfc005859d019e0724000845701161d843e281ef032601343df400b80163d5201fc00300823c4a01cc15505821002005c1e500663d4c03b80031e263f842828f51007a0f64067849b08fa00e421f845308a23bcc7ab801f12c63a0c2cd87130e3a174400585eb08ce3d2401f84771e663d3c16680e50386059c89e8471054a3d3201cc0030a0a3f84256843507d200e4932802c80731414256843507d232440198039009e2d1c2c74039808a1414256843507d2006c00080031fc214dc3b391cb1f62164404f816f03be3bfc3188038809f1b94027404599221414256843500063f8401984af005a14dc35e848d0dca1862019c0031e2601a47a180331dfe01060cd8044806701040348f4301123d542ce849d019e11ec019808d01d500ce02080691e8602247aa859d093a033c23d807f02fa12e422980331de502260348f4300063c4c8f59209087e114c7998ef3168a14e47da408180aa014c791815d1de501060208505008201a47a180031e2601fc7dc817d1cd614e42298f33168a3bca020c0691e86033c0448f511eaa07242ce808103de064c0208ef3088649b2040c0891ea21d843ae8717011a258c779845302f901fe21f817c80d302247a8807f000202040b48ef300a6032c4b18713001601a425383e702fa11447ab815b1e46029405d8e190af207047aa8f331c66127422283b702fe14e482a40a580fe02040b484a702fa11440ad8f2301123d4477989630e2e00de05a8ef30196014c00081d1053600dc1c68e031e9901a60018f1301c601a2040c0891ea20234389896301010236827850501523d52044c0a51dfe023405540638a4e107a022c063007302b406280031e2600d422985050a163d5479180a901c61d048448739007202240888f5108f61384022874a815b018c06280031e2600d4229817d1ea611fc24d80890e3e1ca42f58467097a02b40b48fe11e8616747aa40ad8b36114c0be8f531ea2100429c858f1eaa1674043c1691e85018e0018f13006a3bcc043848900c502ae225817c810f3bcc3b88f51018a3a9c754843f088e021c1ef8fe11eae3d4c3bb8f551c2611fc391872920ba119c25e859b0152028e90885f70be218541ef853709da028c34e40a980063c4c27c850b246a3c8a052c48b21a1023622583e109f2000c789808723d6142c7aa8f2303a6499c3a08fad21121c645308ef3008a05a47a185151d923afa043c43f23d610fc7aa808721a210fc0be84f9094e11ec2458eff018a127404680918a163c8a046c07100063c4c00080e303a6381493382e30e8215e48448ebf1e85021e1f084a71c4e05f2016c02d07be021c022844f084a48448d48613216d021e01683df089605f47a980471de6032c0018f13005e166c7ce87270f89011e23d847f0842012c77f402d9ea2166c01685a51eaa1274023808182d23bca027c6bd0c31011e221896301961daa016cf510b363d0c0168ef3003e3d4c298817c805b114c0be84df1ea23d4c23e849b019e166c0018f13038a1d6477f846303263b74965401f92c641c424a4003805a007c7538ea90006021c0238f51009e13cc1ef80910e4a1994079855f0cae49042dd8fd8808f021c0b18ef30102127424d8f5523d63d4a001c01f000200b491e855f0006148c28784f3225d000e00f8001005a48f42af81631de6000c7a8848d010212747aa853123d5000e0018001005a48f423d804707be112c0488425004603bc0788f231e6602a4052853e8007007c000802d247a157c8cd81631de63a9c75482d505a202343a68f4f1e9a3d542d580d1093a3d0c04080031ea2111c27987331ead02362d085a30e99021e298801e810300b400f859b010e258c8388700805b3aa4753801f005a3bfc0008047010200b477f801f03663a9c7548f8c81033c3c050404d88f6122c0f084b8805b007c2b081930b3602040468f5102c63bcc0168f43009a10fc1ef84f30cca146c32b404d817e298402687191eaa117433a402d82c602347a8804f0326007c0d28f33005a0544791402d81d2072c77980bf00a601c42cd80ab1eae00b482780ad0272126c27c8f53089a05f2016cef3005a02fc38f87131c2602245308f5308f610fc1f0897102f902b60e5904f001609641a883b702f102ae0e5802d017e111c0318a6108f611fc389871d1ea6002c233817b0a7239bc24c84be811b058c0c987711de5018e53080bf0ed90136067802d14c21c5438c908908ba022470980c108f603da019c0cf00c5007e00f843f0a3e05840b181571e863bcc791844b08a23d447ab89630e261c6c2f5870d009a3d5401f8f3300661b647a7404d92c61c74233871908ba033c2ce849d25961c040c98086807f12b42fa81df1ea6036c2c8403392c61c541e98713209e) (ReplayFast.packedGroup 6 0x3c607487e30cc61f3c46e88df11aa13142b591710c5e239c077c14b070903a603980770fba3dfc49f40e381b625d44b0852112aa131c039807701fa150c02387e70bc63fcc02040db81b6038c07e807300ee01c403a80e9008e25e4020897310923fcc3cd879d0a96153482f863d10260e144b78003006f14a4289803681d303a4477863d11ce186c957864110cd03a607780e91332190431f888d091e24ea077c07300e203bc247913121963fcc3ce854d102614b48a740ef830e2bda074c61b255e03a2075c64110a103a630d86f701d219041438ff30f2e45d4290895a81d3186c37b885d1fe61e5c8ba852110e5038e1ce86f70d3e39f206dc6db01b621542ad89930c7a1fac4c140db81b6037e07e88ac81b7036c44480dd8c82264a06dc0db165e252a06dc07300e2204c3a8878101b33fcc47940d78c7a264a06ac7f5107102be057804481a743cc170407d81f203f403e40cd8df61e7a063c285027d02762ef809c818b18f46e040c181fa2de205fc6431a9502f658b810b13b102d66df8c75075a3372057c2a1008102b637a862521bd02ae3ca804081530f548f240a5901a1392051cfe701fe0c4411392228143004c367409f80261b4a048c63d0101023635686cd1042160461d91a7038e194c32891fe811741bc2258036806b41f4219402f805e00d2010d04b00410136721804c8113390c0a2408786f60cea030c22500c1020600f805c807f00fc02e912b00fe02048379019044e02240438ab28113006409688190f161e54625864114fd021e89588d6810344ac018807f10f6243420b8081142a3502040c08113ee0eb44f1408181020eb46269103187d02066599103194901fe30f9187061500fe02e89cf007e014c00a8bdc80bb0174623406b8026206a034c6f50c4a402a02ec7d700ba32b41a2883280bb0eb469b40538df62e8a022c5ff0df601145d1901a80a305d4020404f875a0102023c6250dea437c022caab14b50106316803d008214d46474041807a0104010824100a1010601e907d18ae18fc646403d8c5a00f40258c8f000631140208c8b0c1203f459482db006227aa020c04b007a011c001862d20de00c41f889eb2066011201ec62d0c3600f40208c8a807b011c07e912b16522ecc88f878922562ecc07e8b290096148401e4047808e089c0278051950e1904646404f8c5a012c0a083a3036a3e9c647861b055204240a94047808a012c00189eb0216089c0278c8f008e1bd4301804b000618b415483f11c8e44a490d4047844e27ac0278c8f0c5a21b4025800313d6042c113804f191e18b4310862d23b2012c00180471c8e0dfc90d404f8096000c07e801905b62ca2026c56302ed012e316804b0fb618b494c8632809718b430f85150861012616d8002808f14849088f72808b03f459440418dea41bc22583df0a42052c0808e98807f186c37a90de807b31cc00184c322ae16d4646403986f63b5a01ac035007a3bba01bc5bb0c1e1af4213906f0dea21ac136814a803f187c00f85310a4e00dc2ee80270e9500de29885bb0a361402013ce7f0611007e01f852f0df2007c30d8519223643a425880270cbd007e37c8037053e00c426a929b0a2e007a01bc03920961be402080370b921d4c04e4041807200fc37c852f2096157c24984a90c3e059201cc03f0a5e39a42af86a10df20104370803909263e6c23683e107da12a42ec85db00a205348098165062e2f4411c40398082157c37c82d70071010601f852f0abe1a8437c812708da2e8c01cc2d5007219ba01fc0fd0416081437c85a902d205ac2e481e3070100e62ed860d092e0124181403781ae4a2a019c1751fc607ac3f787dd0ada15c41e383a905921202016c1410955009e2dd87c90bb9007e41283eb1349006e34b85d904ad00362b383a3013606f416f400b804e006c128400398ca000c4bb8ccc80071bec0018acd17464072001c6411b250006000843f00063c4c01f8ef3005e002c7a180331ea601dc228844b1eae3d440658963003e11f41ec8e830e261c742e885eb08ce3d2420084770a723d3c166834d1eaa15c40354001807e3bcc0008f51088600b47aa800d00063c4c01f8ef3005e49fc054402d8a0a00360198f5300023d4401f8ef30886258c00f87130e2a166c2f5803908020da47aa400187be000427c84352352002c7a1815b095a3d5479181d3007e3bcc0658f5900a600cc7a98077001a1c5c938400d807e3bcc0658003001a3c4a000c0031e2600fc779802f019600047f08f550e4202a2000c02d00023a9c75480a2805b00b401b80331f42000c28780370abe166c0198f53000239247ac84a300163d0c7898ea71d52012c3928041032606c40d385a71e66073c7aa404180163d0c754916301f216ac41440378b3600fc77980cb00663d4c01b84ad1eaa0104026802c808300cc7a983df0a4e011a016c527005900de00083df086a1dd428787332096107a000cf57007e3bcc2238189012200fc7798f57088e000c789802f01960174389904f0e2e0db40058f430002499c2ae81d31e663d5425680370af100fe043800b801607242ce80cf007e3bfc0228f510002013c23d87bf032607bc3b0905d00960284020856903ca00cc7a980031e260f7c02384230aca20b40dc81dd1e46262c27c92992421013e040800b0b3a033c0198f530942)) (q (ReplayFast.packedGroup 6 0x1152013c03520de16ec306802708961d2a080c35f18cd03ee15d8a7e811b03c47724037806e0232002c037000903de01b873481eb00dc09e40f3806e05ca078c03706b903be01b835481d700dc2be405b806e016a074c0370efd038e01b846a81bf00dc83340898c3e022206ec3f7081503661b8900481af2b2c88189aa814302846c540d59466440c6c640b78d9e20643c580d5069203b405b40d58d9e20643c5879513d2440c63140b780321b3c40c878b0f2a320c052c63f18a902868818a2e810b19145c0407584820082039c0731bba01dc29a8d2e80e701d4039808515d501ce0398dd50142363c0528141220628d2052c07309563752039c6cb00e6363c050c0770a5634ba03bc0771bba02940508dd4814b01dc6ee839101fa2e24296912b0a4204a46c78c0f1b5e375c1fc832b079502862908daf072203f45c4852d22563fa46c78c0f0d16130c872902507e2089c0524077810a01dc57540858c82376a03bc0fd1712028451a91031b1e021403b40a18d9610fc0188076810b090421e40779baa18f46ed40739bba01cc3218d6280e71384365807701fa01ca03bc3b10026191457586d30136206444187f90f160c4c339867b00ee2e2405185d3211d01de4a083b080eb03f45c440739b1e28d45c4810b20ee3772038c327051501be07f800c80d7079c2bb859e806f00dc31e806b10320352035c0fd0f2e035a01bc06b006e03bc4cc4037806e006403788010f9a1b4a037c03700d60f0c00a8071070a01bc071803700d60f0c00a85bb2096183432e8037003201dc03a90f9016e3d9a037c03700d60f0c00a8071070a1b2c037807300ee01d404285af0ce219dc33c80a110321e2c3cb87e101b21a8494d904b0c1a037c11380270996150c5e8839706860374958889281bb03f444e4085806e01ac1e1801500e20e1403b80750c76192404280d9930e01ac1d688e6810b00dc03583c3048501c601b806b00ee01d4355905f0142261c40c86410c7e007c327888d127625e40a087f510b101ae01b807101b2006403580dd212e231a035c03700e2021418f863d00d6266206ec03700e201ac4c380d990f60212038c08500e220643cb80fd01ba0362071c63f125d03763cb863d01ad036614888a080e31a8440c87e10c9e01cc03b807101ba1bec00f804101fa224c06c839b11ee24b447081ff1e5a432206ec0fd0d42007c40c87971fe6011437d87e10c9e01cc03b8071116224b444e81ff1072067c0f283d110ba190406b40d990ce190447740d7850e3fcc477408581aa021440c40d5806e006436940858f2e03f407a403781fa038c01b80d5010a03f442e4085810a00dc06a80d910f21fd43aa878d01ae03a443090050a5a21ba06ac0d901fa035c06e80eb008a035437a86250c9e14844589175113503ae06b839101b2021407880eb0a5a3fa4195864500061a2c52f915b12dd03c606b912b010a1fd407887510f023fcc45a40f1810a1fd42a687ad0eaa1e340f58247223d03ae89588c281d344ac06b408581ba00dc0758834806f035c29680d901fa00dc06e808500e601dc03880e9113a225441c804501e213140f589de81d303dc06c80d7006e021429080e9021624ac07940e99286000c48280e90fbe1fd207bc03701ba01cc03b884710821f743f385e31fe620f207ac8951fe6234a077c3ad11dd00de01b88f701ae037407780fd10723fcc3cc878d01ea210407b883b223e03ec290884281f7089c3e784c30cfa3ef42d785cb07e2097442540f79fe61e643e780d701ba01cc03a852106fe3f5c4218fbd0ba6213c42540f58a5a035a077c0d70a5a00dc0398071129e03d43ce854d102603ba07ac0371fe603ba078c0fd113103be07e88b081c7035c06e808500e601c441f889511a63fcc3ce854d102614b448240d98a66035a01bc085006e23bc1d68912806f035c04280370dea036407188d3112a0ee41b980ee81c70eb4449863f121e236206cc0d9075a038a06cc63d121500de01b8ff301b2038e31e88e681b3035c01b8ff3010a234c071806f00ee01d400f80410fea1d5c31f854b11b2417c1d98385043222d201bc0e301ae01cc03b807100ea1e6c3ce854b0a9a18f482f838501b203d440980f111ba00dc47340d981ae021406c890b0fea0e0c4b740f581ba021444a80d51142007c02240f181ae02140398071102603c448589450fea14944b740f181ae01cc03a886d044e3f5a071c0dd010a20f41d6883e81b3092c43640d781ba2154042891701ae25d43fa87510f02036447940dd81c623cc04280e3122e03f445680dd111201cc03a8ff301e23f5c3cb80ff044e1ea43f989350c7e264a06ec0dd01c70214071912b01ea234c1dc88b881eb038c89583ad076622d2071d12b01c503be45c83ad1169038e48c88f7074e234206dc55b03763e2c0ed8122810b021429980da81bf403c73c40db810a035e06b801f1305021606d80e301de23cc03b807301b6038c0778967010a252c3ee87e70bc603667f980de810b038c06d80ef12ce01dc0428f7f0a2a2572042c0db01c603bc04288ad0fce178c06c40ef81fa03ba079c8e101e32f047f940ef81de227429689430a4225444b591470f3a3fcc47040ef8a5a14d41c785210dee03a43f385e301de3fcc07840ef81d21f8c33187cf1136225c44c84c70ad645c431780ef1141) (ReplayFast.packedGroup 6 0xee463a40819502041c113831f085604640234073863e304451b8e590005017610383d0808f200c18f8b9b162e0ee459540118102011c03980111d2a2f1a008d12b00e6020402e80150122190404880110142028c0428c7f02820292042c0a30022028402e809f10321e2c05b87950542089c07f8311036a021205bc0a301fa02840488011170205045ad40a38c7a0242050ca8501020eb454c4091810233ac1d68c82810b017400880191ba2206c8489217103203fc1138797001a3572040ca81002101de90b858680570fe401b4011805644ac0398011076601cc88a8011805614b40088035002201dc5e3801113fe03f459e810b005641d42908cd880ef44ac015c011008e33b400880fd167a27fc881803519d6006431f863d197633a430f85150fb612440158227016d011e02380771906190403f8a8480ef011c641863d18fd01760708dd90c8201fc5744047875a01ca008c011008e01dc571864510f63722023c077008e007c572404780ee007c8b94011808e024404080730026004402e8085002202f4039857300a62dea042c0bd0b3631c4008804701220204039801300bb3ddc324903e8023004407e805d01460282008c0bd01220204039804701fa021406a801115ae41240f28ab681ab02f402380910102027c410858110321e5c03980130c8a31fc5178da9065a424490b8c3b032a0b0c1cb4085810a296205ec0fd017a0a1c31e86411702014c52c40bd8a2a0282051c091010201cc3548047002602dc11385cd020d0286048808101aa18f432080a100a6035a050c09101420202048d12b008d02068b48077868a011e43d80470276302403983b918fd011e43d80471ba6011c11d405d95562962023c5330a6a00dc07e852d071e1484023805d16e62d9c045886917022e0c1fc83fd00ed0176045805d010214846d48c0901b228ba040c52d0116362a02ec52d00ba19140c38aca80bb011c0398521071e14d401b83f900ba297c18d832b1761017651283fd10d228c2023c52d0a4203f40238a2d180e000c06c8da680ab187459a907d081e132c10692a904c900e695e86eb1ae5003e07e8b9a800b001401c86e30cd90016007816d0009003e002806d001e001437486a10d4600dc02a8ed71c9217cc2528ecd1262141424681691da604142ce8e8880ab00dc04080050d421a8c90a400f800a00e437486e3026211642f98c9102d216b2002c0050072201a002c00500721b8c098866d0a0a1292002c00f1c36003c002815f1c0d003e01c81310dc619b4002800f0a16114401b8e490886398a007c0390262189c01c86e30cda1294098400580721b8c3368131100e129401c81310c2e201c498800500aa003c0e98e250e7a3b8a02ac0391c2e1cf4763400f8dd200e440381310c2e24c4371866d1c9212343508005069e0f5c01b805508863894710809108fa003c173805d1c21003e24e80df01d603dc00784650c8a15bc6b9400580721b8c33681311c9213e470f8ec51dbe12740e980051d5609ec76640918072032c0688e1680d702f45fa405d84f6386a01cc0390dd20174048806b0cad0246350831d15ed01ae0be8927091900e6313832300d6005400c803881031104766405d86460174035c31d0d3e1a840d0405d802a017434391d080bb09d413982770a3e00dc70d84471dad00fe498843909ba03a201bc03f00ba061c01b405d821e44ac01b403f806e022c4194037826600dc040803f0b8e0ec404f88190c8a11bc31e80fb142608dc2938d1a807f03f40488286806f01ac01b805d06ae03f40518641007e294a051c03f050d0176099827900b901ae01b807f00b900de09983b101fa027c40c881710423e242c087d508f61fec31e89251a6234fc1438037142608dc68d85150312295461d806b093e0bdc0f480f2806f0ec407e828708f6027c40c83130f161fe400c809b006e346c83b80a3215100de69f8925003214540038189006e34e209bc573141e4122051c4e3014503ee02e85270df2004c28d836f03122ad455480fb075a0f3c548413391b601fc3e5412d808a012451b41218b2a203a08ccf85048901c61c58070822f0064898819d21960a8c8a7411593e219044d041098c4e4aba045c5210a6a1bd430d808b049d040e3c5878481d310e44c8843b004a0642062c09f241d02ae05580448183173429b4033813e208c2f288210b0220643f083130f16193c039922f018201145a48b33139222bc0198ee881831e545b1404d809a040c6a9404d818203146dc80e90282289c0268d830212440c37a8412821303146dc8ba301d101360628db901d201342f08823022a06b40848ba2822b03146dc824101d1042630186d50da6104a026c0e9018a36e402680ff054231da074c0e915b5040e31f8dc081d319046e040cf81a212740744035a2a600d48168241199d00d6081800319ae033c2b98cc90ade332c2b4810919aa00d48168ccf036a2cd42ac8928819f042466a803519a2335c0818003120603f418e8b39022a332450b8f872092192432986511032033c0e3878b01d219ac61590270c3e1e541dc8ead08f2333a08ac10901fa2ce418e8cd519ae040c0018fe50e22206441086490f161604335859f185607f431381e505420dec91480ff04fa0cfa084c0ad22a5040e00f830e806b334c8a8863d175d009e2dd80271f92))) (q (q (ReplayFast.packedGroup 6 0x1e2c1ab82b905b2027437680cb04fa000402b8211019e3d7478a8f5b1e6a0fcc1fd82e701ca0232067c63d0255032e1bd8295018f098c25d40bf859e09d414780011e963dcc78c8f3b1ec6015c108822d07e60394176808c817700bc24b831d04dd02ce2b1831509b1016e1d8802f00b6089c03ec31d06f60c0202dc05b0a560b741a083b1013e20643c5863d0f2a266c74b406786320e6c1da405b85ba0ec404f88190ff2004c017805b0622089c74583f1042d016e01782dd0762027c40c80ff0fca3a5a017c02f063e027c40c863d0c8a03f43c5828715160a843ca8a810c8607dc1138ac30a560a9c2b180498a2a12ea020c2ad002100ce3568352805f19148cb863d056900a640b8fcd0731002e28d8041163a0034014804101fa145404f88210b0220643c581e5005e0044005822701562014019400b80820dec0058169063a03e41da402f801a00a402d8049001603e402080fd0a2a004c017810707ca15645d0402f8c52075c0a4837b06ae3ecc37880c704e2147c2c98f2b1e323bd479d840d083e00bc065870480b74a9402040298082021c005800d005208fc18c810701321502014c04106ee01240a48029004a1b0a014c041009200a40fd820904c210bc05d404980fa002e07e85150082027c40c864f001a079400580490ad24b34008806700b6020c2b78045000628dc08581a281071eec5cd4067813e2064189864500ce15bc4db8a6505a62b52033c645013e2064189878b008a000c1b389ac8093079400680410a2a012202dca5d135d01260098e87008a0124862812c80170034083800b0a3e003421b8e731ebe0432027c52b008d003600680418a3e011a006c00d008100260048d468083250410280450082027c40c87970f16080c02d86450c86013c0378cbd075a35aa02dc205001a080c059400d83ca081428a82031282020c04f88230bca206418987970f16004c1ab84f91d0e127405f80671736261467f9077078e03fc06882e903aa03ac02d8473221a160c1e08ee90f2a121411382c71ae6003457d406780ce079404f88210b02004c743849d0ad20d5c402857700223ce42ad87fd12be147c0b58161034e179c01b84a7037e12dc171826701c6000205fc201002607947438569029202fc26b8f390ab605ac15f895f094e15e41338360817f027c40c8313002247a406c4083806a000c0708b9700263a1c04f88230bca0d5c1e382e903aa03b45b8894d019e020c1e08415017d03b61d680e98c7a31aa070d14d172d019e10182050a2a079437680f9035e06a40708645009e019c54a8101075a2b52027caf3009e2a6a033c09f10320c4c009806681c32e5c04f88190626004c05980679d0e15a43fe80110ade3ba48008066816733c40278de4814b1b7408d405181c202940748c971bf2014407940a5814a149c07040a581c203a467e80a5041629046ce80b3014e03b2059c0e101d233f408280b281c306846fc8c9701e603a467e839b01ee03842c780111bc637e46de857306ee3b5407d8d9d0df60d9414140fb81d233f41bb8c97014a37e41298a410406251a070c0f71b7a029464b80e919fa038452080fb165e23ac6ce40fb842603a467e86db01f504161cd81a081ef03dc08280e919fa147c01b8c97014a098408780e1148214546ce84f5031a1ee432f8f5e821f14546fc80111bc6029464b80e919fa36741298a81148104160748cfd029225b207dc559034202061cd808081ef325c6fc80f387723062076c011042614bc2af85690a364a8c2cc83be81d341646fc40e19bf2495c36d855b073a020637d808080a333f41358cfd0dfa0e742b08051070e04bc1ba8695043e3ada06cc51f006d029607e8b988013026c07c80d305c2159c28a839309263a2c00485fb07c245b421680a481ab206440b87e11f123dfc3158a5481930be4030402d948e022c67180fd167603540168071013e20643c580c9020e089c06c40c98192291a06cc795185903260648ce301aa01c404f88190f1603f459d802d087a089c0768348819303f459d802d13fa0324671402d81aa00b40188cdc805b00b407088190f2e1e2c07e8b3b0c8a036454b402d9972338c3218647005a3372070c0d519c6035e04f807081ab035467180d719ba006407e8b3b19ca191440d8a9710321e2c3cb864319720366616806f8f2a0a84113806e81af338c03a8a970c82338206ac9fd01fa2cec671852b0193440c01a40bd8d960472016c02d152d001600280c8816f001409340b3800a0932054c0051cf9029600285ce8147001478740a1800a1c2a048c0051f21021600288a48103001437740738ab20042038c01510f6011a035c235006d011e023801480a300143d0404780be149c18f842b22ca011c035803708560204540855900a20ee40398071008101ce18f8c7480e30dac50b4051863e306c6088bff0ae60e2c028406b8a2a017e401842b1502045a028c323063e306c35488c900e2017c14b81e507de3efc7d480b916de3052023c31f008e0144540806b0f7601cc008856f06d61c42035c51b0102082c540831f00a2200c21580470166021420e806b0da220643c583b9024102162af8011063e14bc2b485990442116c4438e9d17e901462938515063e2a0421580470166067409280111d3a1b4440c88210fc216040428fdb219602a402840859b7e) (ReplayFast.packedGroup 6 0x20643c5837b01fa02ac01ec31d044e0c0201dc3ad005900960008b54802f002c00c851f002a027c410858103ca12140008d73002e359200cc037002a002c04f80010072002400c8227104200846b38b55063a2a043b1914700ae02d200cc09f10320c4c3c5802300020d0c3ca867b09ca0fd462c40158012002c00a802106f6078c05140158012002c01c837b0a6200dc010805d00020e24031801507ea08c46b940159d9e028a005c015150200260048039001603f4000808280170064011800105b60d8c50140098002006401c8021004603f41cd8083103620643c5831300be238c0058025001227b201cc02100fe00046cf924b007200841cd80a71352002c47140398042042401080750002333c000802100ea48646cf40218032008c01e809f10321e2c189803f0042089c023803d013e20643c580230042089c3ca8039007e1b2c83783490216045401885870a3e0e52010c039203200e401081b500761b2c0608039036a00fc1f88ecb0022156404f88190626139426081f50812106c04286291165011e1f88fc2807f00fc8aa8ad4807f00e401f864110f600d41d68c6a807f00e443d8035075a2a0a01ec279007100ee00f8039807200048b28b8715020eb40a3403981fa096a017d0770047008c01780fd0002008c01c842b165a2d02011c07f01fa21ec011403981fa0a1c8c8800100fe003a017c0fd2261009600090510f0a31d2011c2870c82293c52883ad14c900762958070802f30ec6a8400980020d141d68a02800f011c04f88190f2e1e2c07e800100de2e6c1d68b40800b006400090e10072485c3648c948007027c40b8fcd103e143400983571fde17b42f784ff05ea095481882148003190c0038003000200bc00483a30a2a09a400b8005198e32e4660881b102e3e2400e87b1197a15cc3258cc2803b1b6c66180110af6192a00bc0a50199002609d80010c7a000c017800700122cbc07e8c5d002204ec04f88190fc2000c28a8001002e2d945ac83cd137d002608382270026331c6149217166e0e7c08f4007800e00041be40078012001400080030a2a138416e832d002e064c49c8d59000e1ab40628d771ff2205c2d892c500760f2411484c901ce03bc39b8110802f000409d8107045e027a004c0010c7a0eb462e400580260ec2001c3b101fa000c04f8819044e190c31e878b00020a1c3ca8c5c8007001404f88190626005c01b8003002247a401a80010c86352c1d68c5080071b2c0178001020e0e8c05b801d0006005c01b855b0b8e107c009831d06f6008c31e8f730c2e14dc4af84b50b160022011c005003a00d40008017006e01ac1d682fe803b1b2c2e3802f0026005c000841f020e0e8c05b80a9006e0fe404f8819062641341ab831d06f63dcc7b686610a6e3dd40a4800b093e0bac0688f2501ea3d1a00bc07d005d00160178005021200da002c09f10320c4c3c587f90026000407e8339044e005c2ea88090009005e06e879505fd001674291788003016c01b82dd0762027c40c87970f16004c01780170c7a00040378c790a2a1f9463583f91d09000600e863d002e000416e83b1013e20643c5802f0b8e164c4f8885314521e5415080f9044e03fc043842924761714002401d8c7a00042ac86db05ba0ec404f8819005e007428a82370046368a00ec2dd0c7a005c00083b1002600bc63c82db1b0a2cbc01683ad1b89005e31e801705ba0ec404f88190f1600bc0128e9705420072012c0170762027c40c831300b600dc826800105ba1e2c009802f01fe00943ca803c804b03fc0128017005e089c1888a48804b005c1d8809f10320c4c02d8037209a000416e87970f16004c017802501fe18f401e806f14420eb45978a06807b31ac00e876707e23a12012c0170762027c40c82dd0f1600bc74b82a10c7a00763f289f0802f0ec404f88190626016c01b904d0002156436d82dd104216043c5864f005e005c31e802309a2007407f82a1165e30dc1d285270079008e63583ad010200d200ec3b10026027c40c82dd00021d9c1f88e85044e064c02d84f9005e48ec01f4017802e18f464f40178c7a0ec404f88190f160b743ca832d0d5a205c2e583c909920ec404f88190f160b743ca8229045a089c1988357005e265c91d80f11bfa1dbc7c7847880030b741d8809f10321e2c40b8011002e1e5400085cb0065000600b800100460ec4017851505ba027c40c878b0f2a089c01283ad0c7a007467040258a2a18f46e240238762027c40c878b05ba005c15080ff00020c4c02d8037002247a42e380231b0e0dec0a4800b02dd008e1d8809f1032005c008802f0626016c01b91e9075a10ac01a401d86ea019a00bc3b1013e005c28a80110c7a31e40148c9e8003058c00040178762027c40c831300b600dc00891e901d1000604683b100b60004012802f0b8e005c2128e8b067a009400b801d00460dec0a183e30b8a001421c408d8762000400b802300b2016c01b809f103e13dc00980430165000602c805b006e0ec404f881f09ee004c000804387e21122000c3b1013e2064189805b006e00448f482dd0f1600bc0008227008608cc31e8795016631aa000c02f0176026c0c7802f07620d5c009809f10321e2c16e805b006e0dec05f800121c62b9a02bd0e3254900061d8805b06f600bc049809b0132027c40c803705ba)) (q (ReplayFast.packedGroup 6 0x2c1c5cd4033803637cc31e8dfc806300c4007c02b001d00067f48000801f003c35a4031801e07f2017c6bf000100b60078cf28053003c0164027801e00d2012c00f19e1008e0078b408043003c5e4401f8722000200ec6f50001006e094800080331484000401786561ae401585b10ef10056895800080271ac4359804c802314d4000400f80d20002006c0010252093a005c52d000100263128000800f02b400040058116000600e800b000e0004002800100fe010a000c00b00fe013c1a0833300020154025800d00e6002432080330036012401c8103105e003c023904b1d4641ba007c5e7002245ac2b4893100810036006804b0666013c00f8053006600bc1298038801b014c00d40018012190400780010282009c01483ad0035000600f800f01fa0034000803f0076008a000c001003200841d680348003130c0008025002a004c1d68016804b042c7f890cf0626009401e87f109f5003e40180090c8200dc00d800f0066003470780310092433a000c00109ce3914057404f81fa0032008c4d70021003600486410c7a003403f804e80a7190400440518a66007c005403780a6002e0058008803b002403f800b8c7a013a004c01d001600241d680368003000451c404f80020142025c00122890126000827e808f0004209404380020a3201fc00118f500f60008c38807300044da40378002341a019c00115a500be0008af080530004551402780022c12012c0011941008e0008dc6804300046d2401d8002327200dc001151900660008c6c802f00045044015800227ca009c0011495003e0008ade801b0004531400b80023802004c0010012327470083b9068a3082004c00110f60682003c089000b000488840038c0e00da000c009000e0004083801d0a56158c28a80c70012001c00081070a2a000c00e837b0a56158c14c86170975000e00480070002041c00e837b00ca058c0ae80031dd6003c05940038012007402c852b01ae207c27b8013008600da000c0090006013c0018001013e20643c580168007089c0008009001a004c001800b002a439400d84f100ee001200ac009082200342ec8227013e20643c5801506860ca430f801306f63b644c680272421005600180048017000c006809f10321e2c11380ff0692001600083248007022400440018002001c0838241044e03f40024001803200242938007003a14ac28a8015048208cc1bd823f044e027c40c878b006e0ae407e80010156008c2578021160205c43db83e3000627043ca89ec8007000415780fd013e20643c580ab10461794327802500161e541a18c75192619e433d832f0005002e0058001000e03f444f8b4117162cac1e387ef01860ba41d584b301bd009600580fd00020d248178b408047002400e809f10321e2c3278007001603f400080ff16da0d242c98b4113822cac41b80108043005411f8233001200647c1801d095e044c37840198012149c00e837b002a0904113809f10321e2c003800b01fa000403d8079109a228c1a480b1158d005600485630a56145425d800924760072007c25f0aa5001e007802f0c82008400c801500e2027c40c87970f16002c07e80010046001c5a0806f1539001e011802100020eb457d801500160084003801880470084004800115120e8c948801901360e8c0048515002a01c40118419080e2c040148025063a163c39880d30db6036c0c280a0805f0084000800b05fa33ea014c0090a2a00a4004801500e200bc13180250032008c20c809f102e159401c803d0d32170c019920301920042019c5af00420054038809f102e03f4000898917363de401982f9002100f6004801500e213e400c8023080e00f201cc009002a01c401784f90032008c2038039007b185c1594039805e008400080090032008c20c801500e2027c4748c99192a3de417c801101aa012a017c4f9002a484401140298042002c00080b4804b0064004801500e2008c2038f94804700248de80190aca125c00c80090aca0c5400a869b0d1a01c404b8f8304be430a010c2490033008400c85850012134436d80150aca03f40118515063a025405191bd0e8a023c03081830b2e02e415b8763044e0012011caf7004300640048e410179006600a86cb0062004400480150016000428a8b55003218fc17d8cfa803301c404f80010052354200ac52b0011002e540801500220034005809f10321e2c43d8017054e0dd419186fb001e00244ac8515066a048c41687b71ebe39c41dd8360802f03f40008227170e1e548984015801a0dd40058015213e0c8c1de84050012158c2958048802b005c005800110f600544d74017801e003404f88190fc2002c0048001002a21ec5448aed20ae0d6a00ac87b001a0dd41918539001e00240008515024a163c7b782c91e15003e29380088017002c006c01d0011002e1cd831906ea002c11382d9076a438c0ac400b814e01fc04f88190f16002428a80fd000202ac005879516ee04dc007400b80fe002428a800118ea04dc64c4009804201fc01c802100460004004800b013e20643c58797005e03fc00a809b12ca01bc006837918e9005601c800b013e2064189878b06f600840118019002a139433d803d0685005601280210016005400c8039005e03fc00b837b00da05bc000803f026a138c28f8013090a08f46a8403f813e) (q (ReplayFast.packedGroup 3 0x40148007000600b401280170041000e0078002800f03f402280230ae600ac727400181fa00bc0008b06800700240184001805e003402880010c8a0ecc0038a7280030044013802f0056003400480190016006c018804d00060b2c0178011004e00ac0068019001200c431e864500021a2400e8add180202441958a5f145100c600e885e805f009c00d800d0032004c0088051001600bc5ff8c110ae600c4727402f87660032013c00b001a07e4013400d806a0044019800d006e000c00e8009000200bc0058d87180a00ac19586451db22b84201809114be28aa01bc0191b7d00360088009003a13e4006403581fa) (ReplayFast.packedGroup 0 0x1f002a0014013801b001a0064009801100a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31266 : (runProg 6 (evenMask 217) (s31266,get4 s31266 0) p31266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h31 h40 h46 h54 h64 h76 h84 h93 h99 h104 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s31266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3805,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z795 76),Z4984,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1735,(R Z5477 u117 117),Z1735,Z1735⟩,⟨Z2661,(R (R Z5871 u117 117) u127 127),Z2661,Z2661⟩⟩,⟨⟨Z247,Z4232,Z247,Z247⟩,⟨(R u84 Z1008 84),(R Z5224 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1931,(R Z5561 u93 93),Z1931,Z1931⟩,⟨(R u121 Z2950 121),Z6296,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z446,Z4428,Z446,Z446⟩,⟨(R u71 Z1171 71),(R Z5308 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2214 u35 35) u44 44),(R Z5643 u117 117),(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨Z3318,Z6965,Z3318,Z3318⟩⟩,⟨⟨Z626,(R Z4680 u117 117),Z626,Z626⟩,⟨(R u84 Z1431 84),Z5391,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2425,Z5754,Z2425,Z2425⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R Z5017 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1760,(R Z5504 u117 117),Z1760,Z1760⟩,⟨(R u84 Z2707 84),Z6006,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z296,Z4291,Z296,Z296⟩,⟨Z1025,(R Z5243 u117 117),Z1025,Z1025⟩,⟨(R u7 Z1992 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6400,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4491,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u120 Z1224 120),(R Z5329 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5674,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3373,(R Z7192 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4923 u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),(R Z5413 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 Z2481 108),(R Z5782 u127 127),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4083,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z903 84),Z5045,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u40 Z1830 40),(R Z5523 u93 93),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6096,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4340,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1082,Z5263,Z1082,Z1082⟩,⟨Z2083,Z5603,Z2083,Z2083⟩,⟨(R u121 Z3048 121),Z6492,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z520 76),Z4556,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1288,Z5346,Z1288,Z1288⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5707 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3424,(R Z7401 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z705,Z4946,Z705,Z705⟩,⟨(R u31 Z1579 31),Z5432,(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R u121 Z2547 121),(R Z5807 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4195,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z948 84),(R Z5204 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1885,(R (R Z5541 u93 93) u127 127),Z1885,Z1885⟩,⟨(R u120 Z2909 120),(R Z6196 u28 28),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z387,(R Z4391 u93 93),Z387,Z387⟩,⟨(R Z1128 u118 118),(R Z5284 u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2136,(R Z5621 u117 117),Z2136,Z2136⟩,⟨(R u126 Z3199 126),Z6628,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4623,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R Z1388 u95 95),(R Z5369 u117 117),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u126 Z2390 126),Z5730,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,(R Z7649 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z749 71),(R Z4966 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z5454,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,(R Z5839 u117 117),Z2610,Z2610⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3825,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z801 76),Z4989,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1744,Z5482,Z1744,Z1744⟩,⟨Z2674,Z5964,Z2674,Z2674⟩⟩,⟨⟨Z269,Z4247,Z269,Z269⟩,⟨(R u84 Z1012 84),(R Z5229 u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u54 (R u40 Z1940 40) 54),(R Z5566 u93 93),(R u54 (R u40 Z1940 40) 54),(R u54 (R u40 Z1940 40) 54)⟩,⟨(R u121 Z2954 121),(R Z6310 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z458,Z4445,Z458,Z458⟩,⟨(R Z1203 u20 20),Z5314,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u99 Z2223 99) 108),(R (R Z5649 u117 117) u127 127),(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨Z3323,(R Z6995 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z646 u93 93),(R Z4692 u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u84 Z1435 84),(R Z5396 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2431,Z5761,Z2431,Z2431⟩,Z3563⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3875,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z873,(R Z5025 u117 117),Z873,Z873⟩,⟨(R u99 Z1794 99),(R Z5510 u93 93),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u84 Z2712 84),Z6024,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4299 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1044,Z5248,Z1044,Z1044⟩,⟨(R u71 Z2018 71),Z5590,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),(R Z6412 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4520,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1235,(R Z5333 u93 93),Z1235,Z1235⟩,⟨(R u108 Z2282 108),(R Z5679 u127 127),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3380,(R Z7254 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z681,Z4928,Z681,Z681⟩,⟨(R u31 Z1555 31),(R Z5419 u93 93),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R u108 Z2493 108),Z5790,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4095,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,(R (R Z5053 u117 117) u127 127),Z907,Z907⟩,⟨(R (R Z1842 u35 35) u44 44),(R Z5527 u93 93),(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨Z2825,Z6120,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),Z4348,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u54 Z1092 54),Z5268,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u57 Z2097 57),Z5608,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3069 u127 127),Z6512,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4576 u117 117),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5351 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2339,Z5715,Z2339,Z2339⟩,⟨Z3430,(R Z7491 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z714 7),(R Z4951 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1649,Z5436,Z1649,Z1649⟩,⟨(R u54 Z2561 54),Z5817,(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3696⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4200 u93 93),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z969 u67 67),Z5209,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1895,(R Z5546 u93 93),Z1895,Z1895⟩,⟨(R u120 (R Z2926 u118 118) 120),Z6228,(R u120 (R Z2926 u118 118) 120),(R u120 (R Z2926 u118 118) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4400 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5290,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5626,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6672,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4644,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R Z1392 u95 95),Z5375,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2401,Z5736,Z2401,Z2401⟩,⟨Z3491,Z7685,Z3491,Z3491⟩⟩,⟨⟨Z773,(R Z4971 u93 93),Z773,Z773⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5459,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2614,(R Z5848 u117 117),Z2614,Z2614⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z4997,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1752,Z5488,Z1752,Z1752⟩,⟨Z2695,Z5978,Z2695,Z2695⟩⟩,⟨⟨Z288,Z4255,Z288,Z288⟩,⟨(R u84 Z1016 84),Z5235,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5571 u93 93) u127 127),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2958 121),Z6344,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4453 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u120 Z1212 120),Z5318,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 Z2270 108),(R Z5659 u117 117),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3341,(R Z7072 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z651 u93 93),(R Z4707 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5401,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2449,Z5768,Z2449,Z2449⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),Z5031,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 Z1805 99),(R Z5514 u93 93),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u54 Z2726 54),Z6044,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4311 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1072 u117 117),(R Z5254 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2023 71),(R Z5594 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),Z6444,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z486,Z4535,Z486,Z486⟩,⟨(R u57 Z1245 57),(R Z5338 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5689 u117 117),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3386,(R Z7310 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z693,Z4932,Z693,Z693⟩,⟨(R u31 Z1559 31),(R Z5423 u93 93),(R u31 Z1559 31),(R u31 Z1559 31)⟩,⟨(R u57 Z2509 57),Z5796,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4107 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z915,Z5195,Z915,Z915⟩,⟨(R u108 (R u99 Z1852 99) 108),(R Z5532 u93 93),(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,⟨Z2842,Z6160,Z2842,Z2842⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4367 u127 127),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1108,(R Z5273 u117 117),Z1108,Z1108⟩,⟨(R u121 Z2115 121),Z5612,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6548 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z573 76),Z4591,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1338,Z5358,Z1338,Z1338⟩,⟨Z2346,Z5719,Z2346,Z2346⟩,⟨Z3451,(R Z7589 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4955,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1656 u95 95),Z5441,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2576,(R Z5824 u117 117),Z2576,Z2576⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4216,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1000 84),Z5213,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1902,(R Z5551 u93 93),Z1902,Z1902⟩,⟨(R u57 Z2939 57),Z6244,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4408 u93 93) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),Z5296,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2173 108),Z5632,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u31 Z3231 31),(R Z6769 u28 28),(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨Z599,Z4655,Z599,Z599⟩,⟨(R u76 Z1423 76),(R Z5381 u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2405,Z5741,Z2405,Z2405⟩,⟨Z3501,(R Z7742 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z782,(R (R Z4975 u93 93) u117 117),Z782,Z782⟩,⟨Z1712,Z5465,Z1712,Z1712⟩,⟨(R u99 Z2642 99),Z5855,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z5006,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,Z5497,Z1756,Z1756⟩,⟨(R u84 Z2701 84),Z5988,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z292,Z4275,Z292,Z292⟩,⟨(R u84 Z1020 84),Z5239,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1977,(R (R Z5576 u93 93) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z6360,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4467 u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1219 84),(R Z5323 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2274 108),Z5667,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3355,(R Z7135 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z657,(R (R Z4719 u117 117) u127 127),Z657,Z657⟩,⟨(R u126 Z1539 126),Z5406,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2453 u127 127),Z5774,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4059,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z897,Z5040,Z897,Z897⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5519 u93 93),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2738,Z6060,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z332 71),Z4319,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,Z5259,Z1076,Z1076⟩,⟨(R u40 Z2052 40),Z5599,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u57 Z3033 57),Z6464,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4549 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1271 121),Z5342,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,(R Z5698 u117 117),Z2295,Z2295⟩,⟨Z3413,(R Z7359 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z701,Z4937,Z701,Z701⟩,⟨(R u31 Z1566 31),(R (R Z5427 u93 93) u117 117),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R u57 Z2522 57),Z5802,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3658⟩⟩,⟨⟨⟨Z141,(R Z4119 u127 127),Z141,Z141⟩,⟨(R Z941 u20 20),Z5200,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z1864 108),(R Z5536 u93 93),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2850 u56 56),Z6180,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4379 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1124 u118 118),Z5279,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2123 121),Z5617,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3119,(R Z6564 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z577 76),Z4603,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u31 Z1353 31),Z5364,(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u126 Z2382 126),(R Z5724 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3456,(R Z7596 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z736 71),Z4960,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),Z5448,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,(R Z5833 u117 117),Z2596,Z2596⟩,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4227,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1004 84),(R Z5218 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1923 u117 117),(R (R Z5555 u93 93) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2946 57),Z6272,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4420 u93 93) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),Z5301,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,Z5638,Z2189,Z2189⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6891 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z620,(R Z4671 u127 127),Z620,Z620⟩,⟨Z1427,Z5385,Z1427,Z1427⟩,⟨Z2412,(R Z5748 u117 117),Z2412,Z2412⟩,⟨Z3521,(R Z7758 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z788,Z4980,Z788,Z788⟩,⟨Z1726,(R Z5469 u117 117),Z1726,Z1726⟩,⟨(R u99 Z2649 99),(R Z5862 u127 127),(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z796 76),Z4985,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1740,Z5479,Z1740,Z1740⟩,⟨Z2666,Z5956,Z2666,Z2666⟩⟩,⟨⟨Z259,Z4235,Z259,Z259⟩,⟨(R u84 Z1009 84),(R Z5225 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u54 Z1934 54),(R (R Z5562 u93 93) u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2951 121),Z6300,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z447,Z4429,Z447,Z447⟩,⟨(R u71 Z1174 71),(R (R Z5309 u117 117) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u99 Z2217 99) 108),Z5645,(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨Z3319,(R Z6972 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z629,Z4687,Z629,Z629⟩,⟨(R u76 Z1432 76),Z5392,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2427,Z5756,Z2427,Z2427⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R Z5020 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,(R (R Z5505 u117 117) u127 127),Z1761,Z1761⟩,⟨(R u84 Z2708 84),Z6008,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z297,Z4292,Z297,Z297⟩,⟨Z1032,Z5245,Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z5587,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6404,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4495,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5330 u93 93),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u108 Z2279 108),Z5675,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3375,(R Z7217 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4924,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),(R (R Z5414 u117 117) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 Z2486 108),(R (R Z5785 u117 117) u127 127),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4087,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z904 84),(R Z5046 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u40 Z1831 40),(R Z5524 u93 93),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6100,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4343,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u54 Z1083 54),(R Z5264 u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u57 Z2086 57),(R Z5604 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3058 121),(R Z6496 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4559,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5347,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5710,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3425,(R Z7413 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),Z4947,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R u121 Z2548 121),(R Z5810 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4196,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z952 84),Z5206,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1888,(R Z5543 u93 93),Z1888,Z1888⟩,⟨(R u120 Z2911 120),Z6202,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4392 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1129,Z5285,Z1129,Z1129⟩,⟨Z2145,Z5623,Z2145,Z2145⟩,⟨(R u126 Z3200 126),Z6662,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4624,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R Z1389 u95 95),Z5371,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u126 Z2391 126),(R Z5731 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,(R Z7650 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z754 u95 95),(R Z4967 u93 93),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u65 Z1694 65),Z5455,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2611 u118 118),Z5841,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z803 76),(R Z4990 u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1746,(R Z5484 u117 117),Z1746,Z1746⟩,⟨Z2680,Z5968,Z2680,Z2680⟩⟩,⟨⟨Z270,Z4248,Z270,Z270⟩,⟨(R u84 Z1013 84),(R (R Z5231 u93 93) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1957,(R Z5567 u93 93),Z1957,Z1957⟩,⟨(R u121 Z2955 121),(R Z6312 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z459,Z4447,Z459,Z459⟩,⟨(R (R Z1205 u20 20) u56 56),Z5315,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 (R u99 Z2224 99) 108),(R Z5652 u127 127),(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨Z3325,(R Z6998 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z647,(R Z4695 u117 117),Z647,Z647⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5397,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2438,Z5762,Z2438,Z2438⟩,Z3564⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z882,(R Z5028 u127 127),Z882,Z882⟩,⟨(R u99 Z1797 99),(R Z5511 u93 93),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u54 Z2722 54),Z6028,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4300 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1046,Z5251,Z1046,Z1046⟩,⟨(R u71 Z2019 71),Z5591,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z6418,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z482 76),Z4524,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1239 57),(R Z5334 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5680,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3382,(R Z7255 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z683,Z4929,Z683,Z683⟩,⟨(R u31 Z1556 31),(R Z5420 u93 93),(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨(R u108 Z2499 108),(R Z5792 u117 117),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4099,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,(R Z5056 u127 127),Z908,Z908⟩,⟨(R u108 (R u99 Z1846 99) 108),(R (R Z5528 u93 93) u117 117),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2836,Z6124,Z2836,Z2836⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4353 u117 117),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u54 Z1095 54),Z5269,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u57 Z2099 57),Z5609,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3071,Z6524,Z3071,Z3071⟩⟩,⟨⟨Z535,Z4583,Z535,Z535⟩,⟨Z1322,Z5355,Z1322,Z1322⟩,⟨Z2342,(R Z5716 u127 127),Z2342,Z2342⟩,⟨Z3441,(R Z7529 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),(R Z4952 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1653 u95 95),Z5437,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R u54 Z2567 54),(R Z5819 u117 117),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3707⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4208,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z997 84),Z5210,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1897,(R (R Z5547 u93 93) u117 117),Z1897,Z1897⟩,⟨(R u120 (R (R Z2927 u104 104) u118 118) 120),Z6232,(R u120 (R (R Z2927 u104 104) u118 118) 120),(R u120 (R (R Z2927 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4403 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1139 7),(R Z5291 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5628 u117 117),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z6704,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4647 u127 127),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R Z1393 u95 95),Z5376,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2402,(R Z5737 u127 127),Z2402,Z2402⟩,⟨Z3495,Z7686,Z3495,Z3495⟩⟩,⟨⟨Z774,(R Z4972 u93 93),Z774,Z774⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5460 u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2620,(R (R Z5849 u117 117) u127 127),Z2620,Z2620⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3840,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z4998 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,(R Z5490 u117 117),Z1753,Z1753⟩,⟨(R u84 Z2696 84),Z5980,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z289,(R Z4259 u93 93),Z289,Z289⟩,⟨(R u84 Z1017 84),Z5236,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5572 u93 93),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2959 121),Z6348,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4455 u117 117),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u84 Z1213 84),Z5319,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2271 108),Z5661,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3351,(R Z7097 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z652,(R Z4715 u117 117),Z652,Z652⟩,⟨(R u31 Z1458 31),(R Z5402 u127 127),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R Z2450 u127 127),(R Z5770 u117 117),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),(R Z5032 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 Z1808 99),(R Z5515 u93 93),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u54 Z2729 54),Z6048,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4313 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5256,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u40 Z2035 40),Z5596,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u57 Z3030 57),Z6448,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z491,(R Z4540 u117 117),Z491,Z491⟩,⟨(R u57 Z1248 57),(R (R Z5339 u93 93) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5694 u117 117),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3388,(R Z7322 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z695,(R Z4933 u117 117),Z695,Z695⟩,⟨(R u31 Z1560 31),(R Z5424 u93 93),(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨(R u57 Z2512 57),(R Z5798 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4108 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z5196,Z917,Z917⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z5533 u93 93),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨Z2843,Z6168,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z361 71),(R Z4371 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1110,Z5275,Z1110,Z1110⟩,⟨(R u121 Z2117 121),(R Z5613 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6558 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),Z4592,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1339,(R Z5359 u117 117),Z1339,Z1339⟩,⟨Z2347,Z5720,Z2347,Z2347⟩,⟨Z3452,(R Z7591 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z723 7),Z4956,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1657 u95 95),(R Z5442 u127 127),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R u54 Z2579 54),Z5826,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4219,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),Z5215,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1919,(R Z5552 u93 93),Z1919,Z1919⟩,⟨(R u57 Z2940 57),Z6248,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4415 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5297 u127 127),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u108 Z2177 108),Z5633,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6808 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z606,(R Z4659 u117 117),Z606,Z606⟩,⟨Z1424,Z5382,Z1424,Z1424⟩,⟨Z2407,(R Z5742 u127 127),Z2407,Z2407⟩,⟨Z3503,(R Z7746 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z783 u12 12),(R Z4977 u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1715,Z5466,Z1715,Z1715⟩,⟨(R u99 Z2645 99),(R Z5856 u127 127),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z5008 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,(R Z5498 u127 127),Z1757,Z1757⟩,⟨(R u120 Z2703 120),(R Z5990 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z293,Z4279,Z293,Z293⟩,⟨(R u84 Z1021 84),Z5240,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5579 u93 93),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z2963 121),(R Z6364 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z472,Z4477,Z472,Z472⟩,⟨(R u84 Z1220 84),(R Z5326 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5668 u117 117),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3357,Z7160,Z3357,Z3357⟩⟩,⟨⟨Z663,(R (R Z4720 u117 117) u127 127),Z663,Z663⟩,⟨(R u126 Z1541 126),(R Z5407 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2454,(R Z5775 u117 117),Z2454,Z2454⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4063,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z899,(R Z5041 u127 127),Z899,Z899⟩,⟨(R u99 (R Z1816 u67 67) 99),(R (R Z5520 u93 93) u127 127),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R Z2745 u61 61),(R Z6064 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4328,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1077,Z5260,Z1077,Z1077⟩,⟨(R (R u40 Z2053 40) u56 56),Z5600,(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,⟨(R u57 Z3034 57),Z6472,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4551 u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1276 121),Z5343,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,(R Z5701 u127 127),Z2310,Z2310⟩,⟨Z3415,(R Z7360 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z702,(R Z4938 u93 93),Z702,Z702⟩,⟨(R u31 Z1569 31),(R Z5429 u93 93),(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨(R u121 Z2535 121),(R Z5803 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4120 u127 127),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z942 u20 20),Z5201,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1871,(R Z5537 u93 93),Z1871,Z1871⟩,⟨(R u120 Z2857 120),Z6184,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4380 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1125 u118 118),Z5280,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2125 121),Z5618,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6568 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4607 u117 117),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1355,Z5365,Z1355,Z1355⟩,⟨(R u126 Z2384 126),Z5725,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3458,(R Z7633 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z740 71),Z4961,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1668 1),(R Z5450 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2602,(R (R Z5834 u117 117) u127 127),Z2602,Z2602⟩,Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4228,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1005 84),(R Z5221 u127 127),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1924,(R Z5557 u93 93),Z1924,Z1924⟩,⟨(R u57 Z2947 57),Z6284,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4423,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1161 71),(R Z5302 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z5639 u117 117),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6922 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z621,(R Z4672 u127 127),Z621,Z621⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5386 u117 117),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2413,(R (R Z5749 u117 117) u127 127),Z2413,Z2413⟩,⟨Z3522,(R Z7767 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z790 76),Z4981,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1728,(R Z5472 u127 127),Z1728,Z1728⟩,⟨(R u99 Z2651 99),(R Z5864 u117 117),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z797 76),Z4986,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1741,(R Z5480 u127 127),Z1741,Z1741⟩,⟨Z2668,Z5960,Z2668,Z2668⟩⟩,⟨⟨Z267,Z4236,Z267,Z267⟩,⟨(R u84 Z1010 84),(R Z5227 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u54 (R u40 Z1936 40) 54),(R Z5564 u93 93),(R u54 (R u40 Z1936 40) 54),(R u54 (R u40 Z1936 40) 54)⟩,⟨(R u121 Z2952 121),Z6304,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z450,Z4431,Z450,Z450⟩,⟨Z1182,(R Z5312 u127 127),Z1182,Z1182⟩,⟨(R u108 (R u99 Z2220 99) 108),(R Z5646 u127 127),(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨Z3321,Z6979,Z3321,Z3321⟩⟩,⟨⟨Z632,(R Z4689 u127 127),Z632,Z632⟩,⟨Z1433,(R Z5393 u117 117),Z1433,Z1433⟩,⟨Z2428,(R Z5757 u117 117),Z2428,Z2428⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),Z5021,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1762,(R Z5508 u127 127),Z1762,Z1762⟩,⟨(R u120 (R u84 Z2710 84) 120),Z6018,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨Z298,Z4295,Z298,Z298⟩,⟨Z1034,(R Z5246 u127 127),Z1034,Z1034⟩,⟨(R u7 Z1997 7),Z5588,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6408,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4497 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5331 u93 93),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u108 Z2280 108),(R Z5676 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3376,(R Z7249 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z679,Z4925,Z679,Z679⟩,⟨(R Z1547 u93 93),(R Z5417 u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u108 Z2487 108),(R Z5788 u127 127),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4088,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z905 84),(R Z5050 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1834,(R Z5525 u93 93),Z1834,Z1834⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6104,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4345,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1088,Z5266,Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z5606,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),Z6502,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4567,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5348 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2332,Z5711,Z2332,Z2332⟩,⟨Z3427,(R Z7424 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),(R Z4948 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u31 Z1614 31),Z5434,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R Z2556 u117 117),(R (R Z5813 u117 117) u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4197 u93 93),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z958,(R Z5207 u127 127),Z958,Z958⟩,⟨Z1893,(R Z5544 u93 93),Z1893,Z1893⟩,⟨(R u120 Z2913 120),Z6212,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4396 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),Z5286,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5624 u127 127),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3202 126),Z6664,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4631,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R Z1390 u95 95),(R Z5372 u127 127),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u126 Z2393 126),Z5732,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3475,(R Z7651 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z758,(R Z4968 u93 93),Z758,Z758⟩,⟨(R u65 Z1695 65),Z5456,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2612 u118 118),(R Z5842 u127 127),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z808,Z4991,Z808,Z808⟩,⟨Z1749,Z5486,Z1749,Z1749⟩,⟨(R u120 Z2693 120),Z5972,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z271,(R Z4251 u127 127),Z271,Z271⟩,⟨(R u84 Z1014 84),(R Z5233 u93 93),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5568 u93 93) u117 117),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2956 121),Z6328,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z460,Z4448,Z460,Z460⟩,⟨(R (R Z1207 u20 20) u56 56),Z5316,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u99 Z2233 99),Z5656,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3326,Z7024,Z3326,Z3326⟩⟩,⟨⟨(R Z649 u93 93),(R Z4696 u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u84 Z1438 84),Z5398,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2440,(R Z5764 u117 117),Z2440,Z2440⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z884,Z5029,Z884,Z884⟩,⟨(R u99 Z1799 99),(R Z5512 u93 93),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u54 Z2723 54),Z6036,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u71 Z321 71),Z4307,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1047,Z5252,Z1047,Z1047⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5592,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3021 57),Z6428,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z484,Z4528,Z484,Z484⟩,⟨(R u57 Z1242 57),(R Z5335 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5683 u117 117),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3384,(R Z7256 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z689,Z4930,Z689,Z689⟩,⟨(R u31 Z1557 31),(R Z5421 u93 93),(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨(R Z2504 u104 104),Z5794,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4100,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,Z5193,Z909,Z909⟩,⟨(R u99 Z1847 99),(R Z5530 u93 93),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2837,Z6128,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z342 7),(R Z4355 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1103,Z5270,Z1103,Z1103⟩,⟨(R u57 Z2100 57),Z5610,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6538 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z538,(R Z4585 u127 127),Z538,Z538⟩,⟨Z1336,Z5356,Z1336,Z1336⟩,⟨Z2344,Z5717,Z2344,Z2344⟩,⟨Z3443,(R Z7568 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4953,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R Z1654 u95 95),Z5438,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u54 Z2572 54),Z5821,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3708⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z4212,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z998 84),Z5211,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1898,(R Z5549 u93 93),Z1898,Z1898⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6236,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4405 u93 93) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1141 7),Z5292,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2164 108),Z5630,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3209 126),Z6708,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4648 u127 127),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1421,(R Z5378 u117 117),Z1421,Z1421⟩,⟨Z2403,Z5738,Z2403,Z2403⟩,⟨Z3498,(R Z7689 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z779 u12 12),(R Z4973 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5463 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u35 35),(R Z5852 u127 127),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z5001 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,Z5494,Z1754,Z1754⟩,⟨(R u120 Z2697 120),Z5984,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z290,Z4263,Z290,Z290⟩,⟨(R u84 Z1018 84),Z5237,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1975 u118 118),(R (R Z5573 u93 93) u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2960 121),Z6352,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4461,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5320,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5662 u127 127),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3352,(R Z7108 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z653,(R Z4716 u117 117),Z653,Z653⟩,⟨(R u31 Z1461 31),Z5403,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R Z2451 u127 127),Z5772,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4055,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),(R Z5035 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5516 u93 93),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2731,Z6052,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z330 71),(R Z4315 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5257 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u40 Z2041 40),(R Z5597 u127 127),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u57 Z3031 57),Z6452,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z493,Z4547,Z493,Z493⟩,⟨(R u121 Z1265 121),Z5340,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5696,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3390,(R Z7333 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z699,Z4935,Z699,Z699⟩,⟨(R u31 Z1562 31),(R Z5425 u93 93),(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨(R u57 Z2518 57),Z5800,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4115,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u20 20),Z5197,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 Z1858 108),(R Z5534 u93 93),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2848 u56 56),Z6172,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4375 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1114,(R Z5276 u127 127),Z1114,Z1114⟩,⟨(R u121 Z2119 121),Z5615,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u108 Z3114 108),(R Z6560 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u76 Z575 76),Z4595,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1340,(R Z5362 u127 127),Z1340,Z1340⟩,⟨(R u126 Z2377 126),(R Z5721 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3454,(R Z7594 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4957,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1658,Z5444,Z1658,Z1658⟩,⟨(R Z2584 u58 58),(R Z5827 u127 127),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4220,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),Z5216,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1920 u117 117),(R Z5553 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2941 57),Z6252,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4416 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),Z5298,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2180,(R Z5634 u117 117),Z2180,Z2180⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6846 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z609,Z4667,Z609,Z609⟩,⟨(R u84 Z1425 84),Z5383,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2408,(R Z5743 u117 117),Z2408,Z2408⟩,⟨Z3505,(R Z7747 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z4978 u93 93) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1723,Z5467,Z1723,Z1723⟩,⟨Z2646,(R Z5858 u117 117),Z2646,Z2646⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),Z5010,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,(R Z5499 u117 117),Z1758,Z1758⟩,⟨(R u120 Z2704 120),(R Z5992 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z294,Z4283,Z294,Z294⟩,⟨(R u84 Z1022 84),Z5241,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5582 u93 93) u117 117),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z2964 121),Z6380,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z473,Z4480,Z473,Z473⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5327 u93 93),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u108 Z2276 108),(R Z5671 u127 127),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3359,(R Z7178 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4732 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1542 126),(R Z5408 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u40 Z2463 40),Z5777,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4067 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z901 84),Z5042,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5521 u93 93),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6080,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z334,Z4329,Z334,Z334⟩,⟨Z1079,Z5261,Z1079,Z1079⟩,⟨(R (R u40 Z2054 40) u56 56),Z5601,(R (R u40 Z2054 40) u56 56),(R (R u40 Z2054 40) u56 56)⟩,⟨(R u121 Z3046 121),Z6484,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4552 u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1277 121),Z5344,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5703 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3417,(R Z7361 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z703,Z4939,Z703,Z703⟩,⟨(R u31 Z1574 31),(R (R Z5430 u93 93) u127 127),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u121 Z2541 121),Z5805,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4191,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z943,Z5202,Z943,Z943⟩,⟨Z1876,(R (R Z5538 u93 93) u117 117),Z1876,Z1876⟩,⟨(R u120 Z2858 120),Z6188,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4383 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1126 u118 118),(R Z5281 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2126 121),Z5619,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3195 126),Z6608,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4615,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u31 Z1358 31),Z5366,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u126 Z2386 126),Z5726,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,(R Z7644 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z742 71),(R Z4962 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1669 1),Z5452,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2607 u118 118),(R Z5837 u127 127),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4229,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1006 84),(R Z5222 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u40 Z1925 40),(R Z5559 u93 93),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6288,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z436,Z4425,Z436,Z436⟩,⟨(R u71 Z1165 71),(R Z5303 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2212 u44 44),Z5641,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3306 126),(R Z6936 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z623,Z4673,Z623,Z623⟩,⟨(R u84 Z1429 84),(R Z5389 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2418,(R Z5752 u127 127),Z2418,Z2418⟩,⟨Z3545,Z7840,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z791 76),Z4982,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1729,Z5474,Z1729,Z1729⟩,⟨(R u99 Z2656 99),(R (R Z5865 u117 117) u127 127),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z800,(R Z4987 u117 117),Z800,Z800⟩,⟨Z1743,Z5481,Z1743,Z1743⟩,⟨Z2669,Z5962,Z2669,Z2669⟩⟩,⟨⟨Z268,(R Z4240 u117 117),Z268,Z268⟩,⟨(R u84 Z1011 84),(R Z5228 u93 93),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u40 Z1937 40),(R (R Z5565 u93 93) u127 127),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2953 121),Z6308,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z457,Z4443,Z457,Z457⟩,⟨Z1184,(R Z5313 u93 93),Z1184,Z1184⟩,⟨(R u108 Z2222 108),(R Z5648 u117 117),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3322,(R Z6993 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z638,(R Z4691 u127 127),Z638,Z638⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5395,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2429,(R Z5760 u127 127),Z2429,Z2429⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,Z5024,Z864,Z864⟩,⟨Z1764,(R Z5509 u93 93),Z1764,Z1764⟩,⟨(R u120 (R u84 Z2711 84) 120),Z6020,(R u120 (R u84 Z2711 84) 120),(R u120 (R u84 Z2711 84) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4297 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1041,Z5247,Z1041,Z1041⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5589,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z3018,(R Z6410 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z480 76),(R Z4500 u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u120 Z1228 120),(R Z5332 u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5678,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3378,(R Z7251 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z680,Z4926,Z680,Z680⟩,⟨(R u31 Z1554 31),(R Z5418 u93 93),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2490,Z5789,Z2490,Z2490⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4091,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z906 84),(R Z5052 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u40 Z1837 40),(R Z5526 u93 93),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6112,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4347,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u54 Z1089 54),(R Z5267 u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u57 Z2095 57),(R Z5607 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3060 121),Z6510,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4571,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5350,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2336,(R Z5713 u117 117),Z2336,Z2336⟩,⟨Z3428,(R Z7445 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4950,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5435,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z5816 u127 127),Z2560,Z2560⟩,Z3692⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4199 u93 93),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z961,(R Z5208 u93 93),Z961,Z961⟩,⟨Z1894,(R Z5545 u93 93),Z1894,Z1894⟩,⟨(R u120 (R (R Z2925 u104 104) u118 118) 120),Z6224,(R u120 (R (R Z2925 u104 104) u118 118) 120),(R u120 (R (R Z2925 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4399 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1135 7),(R Z5288 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5625,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3203 126),Z6668,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z589 76),Z4643,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1391,Z5374,Z1391,Z1391⟩,⟨(R u126 Z2394 126),(R Z5734 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3488,Z7676,Z3488,Z3488⟩⟩,⟨⟨Z762,(R Z4969 u93 93),Z762,Z762⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5458,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2613,(R Z5846 u127 127),Z2613,Z2613⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z4996,Z811,Z811⟩,⟨Z1750,(R Z5487 u127 127),Z1750,Z1750⟩,⟨Z2694,Z5976,Z2694,Z2694⟩⟩,⟨⟨Z287,Z4253,Z287,Z287⟩,⟨(R u84 Z1015 84),(R (R Z5234 u93 93) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1972 u104 104),(R Z5570 u93 93),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2957 121),Z6340,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4451,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1209 84),Z5317,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2269 108),Z5657,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3337,(R Z7058 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z650 u93 93),Z4703,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u76 Z1439 76),(R Z5399 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2448 u127 127),(R Z5767 u127 127),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z885 u20 20),Z5030,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 Z1802 99),(R Z5513 u93 93),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u54 Z2725 54),Z6040,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4309 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1049,Z5253,Z1049,Z1049⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5593,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3022 57),Z6440,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z485,Z4531,Z485,Z485⟩,⟨(R u57 Z1244 57),(R (R Z5336 u93 93) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2285 108),(R Z5686 u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3385,(R Z7297 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z692,Z4931,Z692,Z692⟩,⟨(R u31 Z1558 31),(R Z5422 u93 93),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2507,(R Z5795 u127 127),Z2507,Z2507⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4103,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z910,(R Z5194 u93 93),Z910,Z910⟩,⟨(R u99 Z1848 99),(R (R Z5531 u93 93) u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2839,(R Z6132 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4356 u117 117),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1105,Z5271,Z1105,Z1105⟩,⟨(R u121 Z2112 121),Z5611,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6540 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z545 u67 67),(R Z4587 u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1337,Z5357,Z1337,Z1337⟩,⟨Z2345,Z5718,Z2345,Z2345⟩,⟨Z3445,(R Z7578 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),Z4954,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1655 u95 95),(R Z5439 u117 117),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u54 Z2573 54),(R Z5822 u127 127),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3710⟩⟩,⟨⟨⟨Z194,Z4215,Z194,Z194⟩,⟨(R u84 Z999 84),Z5212,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1899,(R (R Z5550 u93 93) u127 127),Z1899,Z1899⟩,⟨(R u120 (R (R Z2930 u104 104) u118 118) 120),Z6240,(R u120 (R (R Z2930 u104 104) u118 118) 120),(R u120 (R (R Z2930 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4407 u93 93) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5293,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u108 Z2166 108),(R Z5631 u127 127),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6723,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u76 Z593 76),Z4651,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u84 Z1422 84),Z5380,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2404,(R Z5739 u117 117),Z2404,Z2404⟩,⟨Z3500,(R Z7694 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z780 u12 12),(R Z4974 u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1704 65),Z5464,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2637 u35 35),(R Z5853 u117 117),(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z825 1),Z5004,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1755,(R Z5495 u117 117),Z1755,Z1755⟩,⟨(R u120 (R u84 Z2699 84) 120),Z5986,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨Z291,Z4267,Z291,Z291⟩,⟨(R u84 Z1019 84),Z5238,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5575 u93 93),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2961 121),Z6356,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z469 76),Z4463,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u120 Z1217 120),Z5321,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 Z2273 108),Z5666,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3353,Z7115,Z3353,Z3353⟩⟩,⟨⟨Z654,(R (R Z4717 u117 117) u127 127),Z654,Z654⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5404 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2452 u127 127),(R Z5773 u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4056,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z894 84),Z5036,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5517 u93 93) u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2735,Z6056,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),(R Z4316 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5258,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u40 Z2048 40),Z5598,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u57 Z3032 57),(R Z6456 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4548,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1270 121),Z5341,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2289 108),(R Z5697 u127 127),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3412,Z7340,Z3412,Z3412⟩⟩,⟨⟨Z700,(R Z4936 u127 127),Z700,Z700⟩,⟨(R u31 Z1564 31),(R Z5426 u93 93),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u57 Z2521 57),(R Z5801 u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4116,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),Z5198,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z1859 108),(R Z5535 u93 93),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2849 u56 56),Z6176,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4377 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1119,Z5277,Z1119,Z1119⟩,⟨(R u121 Z2121 121),(R Z5616 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u108 Z3117 108),(R Z6562 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4596,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1341,Z5363,Z1341,Z1341⟩,⟨(R u126 Z2380 126),Z5723,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3455,(R Z7595 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z733 71),Z4959,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,Z5447,Z1659,Z1659⟩,⟨Z2589,(R Z5831 u127 127),Z2589,Z2589⟩,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4224,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1003 84),Z5217,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1921 u117 117),(R Z5554 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2945 57),(R Z6256 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4419 u93 93) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5299 u117 117),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2187,Z5636,Z2187,Z2187⟩,⟨(R u126 Z3303 126),Z6882,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z615,Z4668,Z615,Z615⟩,⟨(R u76 Z1426 76),Z5384,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2411,(R Z5746 u127 127),Z2411,Z2411⟩,⟨Z3519,(R Z7756 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z787,Z4979,Z787,Z787⟩,⟨Z1724,Z5468,Z1724,Z1724⟩,⟨(R u99 Z2647 99),(R (R Z5859 u117 117) u127 127),(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R Z5011 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1759,(R Z5502 u127 127),Z1759,Z1759⟩,⟨(R u120 (R u84 Z2705 84) 120),Z5998,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨Z295,Z4289,Z295,Z295⟩,⟨Z1023,Z5242,Z1023,Z1023⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6392,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z476,Z4489,Z476,Z476⟩,⟨(R u120 Z1223 120),(R Z5328 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5672,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3372,Z7185,Z3372,Z3372⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4922,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),(R Z5411 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5778 u127 127),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4071,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z902 84),(R Z5043 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1818,(R Z5522 u93 93),Z1818,Z1818⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6092,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4331,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u54 Z1080 54),Z5262,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R (R u40 Z2055 40) u56 56),Z5602,(R (R u40 Z2055 40) u56 56),(R (R u40 Z2055 40) u56 56)⟩,⟨(R u121 Z3047 121),Z6488,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z519,Z4555,Z519,Z519⟩,⟨(R Z1282 u93 93),Z5345,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5704 u117 117) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3422,Z7385,Z3422,Z3422⟩⟩,⟨⟨Z704,Z4941,Z704,Z704⟩,⟨(R u31 Z1578 31),Z5431,(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨(R u121 Z2542 121),(R Z5806 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3670⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4192,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z945 84),Z5203,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1879,(R Z5540 u93 93),Z1879,Z1879⟩,⟨(R (R Z2877 u117 117) u127 127),Z6192,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4387 u93 93),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1127 u118 118),Z5283,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2128 121),Z5620,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3198 126),Z6618,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4620 u127 127),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1365 u28 28),Z5367,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2388 126),(R Z5728 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,(R Z7646 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z746 71),(R Z4965 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5453 u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2608 u118 118),Z5838,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4231,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5223 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u40 Z1928 40),(R Z5560 u93 93),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2949 121),Z6292,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z440,Z4427,Z440,Z440⟩,⟨(R u71 Z1167 71),Z5305,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2213 u35 35) u44 44),(R Z5642 u127 127),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3317,(R Z6961 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z625,Z4675,Z625,Z625⟩,⟨(R u76 Z1430 76),Z5390,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2423,Z5753,Z2423,Z2423⟩,Z3546⟩,⟨⟨Z794,Z4983,Z794,Z794⟩,⟨Z1734,Z5475,Z1734,Z1734⟩,⟨(R u99 Z2658 99),(R Z5868 u127 127),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31266 ok31266)
