import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s31705 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 1008905284121002028) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 7674512142180183867400) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465768) (lf 8191264180520473935898) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1155085) (lf 16644472967) (lf 1155085) (lf 1155085)) (node (lf 8633913991695816810634) (lf 136353670398036) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8781650092566125297862) (lf 7305766411889671651336) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192074449) (lf 7674728333653995716650) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1812111379) (lf 123154362826848) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 116561118265428) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976631495) (lf 7453205258689818394636) (lf 122609976631495) (lf 122609976631495)) (lf 3244303)) (node (node (lf 1286173) (lf 8634085118581622439964) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 1035951066443415642) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738332016672) (lf 7305631311597431685142) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3490133))) (node (node (node (lf 1597579) (lf 136349911932956) (lf 1597579) (lf 1597579)) (node (lf 810742502202319010) (lf 1117004869317263404) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 44535388921925) (lf 8191029983444245594120) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458690250) (lf 7453250307880231714852) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7527046280383705464964) (lf 123158187999239) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 1053965470187470944) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898670284) (lf 8781541966586139164680) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1007699) (lf 7674728336952530599984) (lf 1007699) (lf 1007699))) (node (node (lf 117110136283283) (lf 1080992562758418538) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824083) (lf 136354475802720) (lf 12550824083) (lf 12550824083)) (node (lf 729173) (lf 7674755338759085572108) (lf 729173) (lf 729173)) (lf 3162407)) (node (node (lf 990879889489084564) (lf 102266662355002) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 6778626117) (lf 136354877718628) (lf 6778626117) (lf 6778626117)) (node (lf 6913040483) (lf 6494019608349008805910) (lf 6913040483) (lf 6913040483)) (lf 3375457))) (node (node (node (lf 13221568645) (lf 131952670539783) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 1008908583192756282) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724033677) (lf 7969714090555602108424) (lf 114912724033677) (lf 114912724033677)) (node (lf 110620845065368920025317422) (lf 7231889380094826070054) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433739) (lf 1035940073810214988) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 1008911882130292794) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 6051198665889813790732) (lf 1744981) (lf 1744981)) (node (lf 2007221) (lf 8560199081786545356862) (lf 2007221) (lf 2007221))) (node (node (lf 2214780949) (lf 1116987276057215004) (lf 2214780949) (lf 2214780949)) (node (lf 94905178124558541550665754) (lf 136353132789836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696389844703002650) (lf 7305631310497920057364) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3309873)) (node (node (lf 12819112095) (lf 112163072311372) (lf 12819112095) (lf 12819112095)) (node (lf 118211393151171) (lf 765696606900404250) (lf 118211393151171) (lf 118211393151171)) (node (lf 61029942616103) (lf 7453367393773962166294) (lf 61029942616103) (lf 61029942616103)) (lf 3359083))) (node (node (node (lf 139273) (lf 1080958477897957420) (lf 139273) (lf 139273)) (node (lf 32438613270563) (lf 954875283268862028) (lf 32438613270563) (lf 32438613270563)) (node (lf 5302214727) (lf 8191102041038283653128) (lf 5302214727) (lf 5302214727)) (node (lf 16040943791) (lf 7674737338654227218470) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957257) (lf 1008923973335646294) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 1008908577824047162) (lf 16040583343) (lf 16040583343)) (node (lf 9003002017000365523092) (lf 6272568601973985820684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1949918) (lf 7969930297422576746566) (lf 1949918) (lf 1949918))) (node (node (lf 729097) (lf 1116994972638724124) (lf 729097) (lf 729097)) (node (lf 1432179320012783646) (lf 1117015867118059604) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 12913148743045081579550) (lf 7969885233938512265236) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3408201)) (node (node (lf 123708011454621) (lf 136353133428812) (lf 123708011454621) (lf 123708011454621)) (node (lf 7047159879) (lf 6272523563778688778248) (lf 7047159879) (lf 7047159879)) (node (lf 1071984270166999206) (lf 6125039693076896153626) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3482023)))) (node (node (node (node (lf 548899) (lf 98966516588572) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 136351522848812) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385855918090) (lf 8781316786604770230280) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355992209000575549514) (lf 7453250305681208459296) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 42333143932933) (lf 954865384912748602) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055131685) (lf 1035945574119817302) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223437) (lf 7305793433487435923464) (lf 6510223437) (lf 6510223437)) (node (lf 132507057856689) (lf 7453376411968333201450) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013707411) (lf 136354475335776) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607913) (lf 136353670496340) (lf 132504104607913) (lf 132504104607913)) (node (lf 972895731106496662) (lf 8560027917512914272268) (lf 972895731106496662) (lf 972895731106496662)) (lf 3227925)) (node (node (lf 18143888187405) (lf 8855491083462813499420) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 136354877718618) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 8191075027137100775446) (lf 123710025179297) (lf 123710025179297)) (lf 3473751))) (node (node (node (lf 7158066364012550996100) (lf 102265856811066) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 810742502202318980) (lf 1008900880974168108) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1495239061920104516) (lf 6125012661583527231496) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1071985919098699946) (lf 7453277329477995986980) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385035) (lf 131954281152519) (lf 385035) (lf 385035)) (node (lf 130304007577765) (lf 128654940913764) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898670224) (lf 8560199052099731406856) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007267) (lf 7674737344151785357360) (lf 2007267) (lf 2007267))) (node (node (lf 810733704834072708) (lf 136355549110384) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134152566751380) (lf 16644571236) (lf 134152566751380) (lf 134152566751380)) (node (lf 136904298930391) (lf 7305586274501646270484) (lf 136904298930391) (lf 136904298930391)) (lf 3309863)) (node (node (lf 1302559) (lf 117659825143894) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 1117024664419172454) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 7674611229068567592982) (lf 15504007363) (lf 15504007363)) (lf 3490145))) (node (node (node (lf 11074183301) (lf 16644374667) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402121) (lf 1080966177230815290) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886822541) (lf 6493992579054663139336) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192090855) (lf 7674638259462424887334) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695879) (lf 116557561413716) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 136352328269882) (lf 4228243495) (lf 4228243495)) (node (lf 12544308436063486509076) (lf 7010429357724455305228) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 136905574121688) (lf 7969885260326791331908) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 270359) (lf 98966516219932) (lf 270359) (lf 270359)) (node (lf 105015911276715) (lf 1053954470105088076) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305037) (lf 8560027921910960783380) (lf 15101305037) (lf 15101305037)) (lf 3473723)) (node (node (lf 14966579355) (lf 123158188589152) (lf 14966579355) (lf 14966579355)) (node (lf 963883583311200390) (lf 1044923082332766240) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108203214782563847118798886) (lf 8560172038198548529174) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506539))) (node (node (node (lf 92368171745412) (lf 116560313245780) (lf 92368171745412) (lf 92368171745412)) (node (lf 90067113590792198824411146) (lf 112162266447948) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 7231889363602151653384) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 8560199068592405823526) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 1035945571099918422) (lf 9731940489) (lf 9731940489)) (node (lf 1369155862660497452) (lf 1117019163908161594) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 52232641470535) (lf 7453160222693544607756) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 8191291228506517274698) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 105563585986588) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575599) (lf 1117019165652992084) (lf 12953575599) (lf 12953575599)) (node (lf 15101321423) (lf 8191264177221939052564) (lf 15101321423) (lf 15101321423)) (lf 3293515)) (node (node (lf 1008911880453079196) (lf 136353804517462) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7047094341) (lf 7453115184498247565320) (lf 7047094341) (lf 7047094341)) (node (lf 1908841) (lf 7453205266386399789082) (lf 1908841) (lf 1908841)) (lf 3473779)))) (node (node (node (node (lf 1204357) (lf 918820095219302428) (lf 1204357) (lf 1204357)) (node (lf 1315106069256880132) (lf 8633913990591875072044) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129206375243971) (lf 6272568599774962565128) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407546245323) (lf 7453367399271520305184) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 81000834017446539126980612) (lf 1035930175722176523) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 123157382692954) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298487312) (lf 8191237149027105013768) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1085498367919587504) (lf 7969903260431649685546) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161207443) (lf 131950455947364) (lf 14161207443) (lf 14161207443)) (node (lf 8855234388183685070992) (lf 136353804714070) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332287348821) (lf 7453250294686092181516) (lf 53332287348821) (lf 53332287348821)) (lf 3277083)) (node (node (lf 88521223397517) (lf 837764099965665324) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161600707) (lf 1035951066443448416) (lf 14161600707) (lf 14161600707)) (node (lf 123709890896033) (lf 7453223278585886048278) (lf 123709890896033) (lf 123709890896033)) (lf 3440987))) (node (node (node (lf 1409392645) (lf 112161461461068) (lf 1409392645) (lf 1409392645)) (node (lf 127004935774371) (lf 1117015864433705004) (lf 127004935774371) (lf 127004935774371)) (node (lf 114912724082885) (lf 7674539163777948139528) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177933) (lf 7453340379872779288612) (lf 16175177933) (lf 16175177933))) (node (node (lf 647215) (lf 954875280248963148) (lf 647215) (lf 647215)) (node (lf 1062946280693907620) (lf 1080990366486626406) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107603027) (lf 8560226073697495678984) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 8560199074089963962416) (lf 1859763) (lf 1859763))) (node (node (lf 954862087519248516) (lf 105564391833628) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 516135) (lf 8265096220299510841420) (lf 516135) (lf 516135)) (node (lf 1117015867454570708) (lf 6125012668180596998164) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3244331)) (node (node (lf 6375612447) (lf 126455918166118) (lf 6375612447) (lf 6375612447)) (node (lf 112163408068740) (lf 891787500862357512) (lf 112163408068740) (lf 112163408068740)) (node (lf 1053968771877191842) (lf 7453277321781414592534) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3424613))) (node (node (node (lf 188423) (lf 105564660097068) (lf 188423) (lf 188423)) (node (lf 128104984289417) (lf 117660630548566) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707854109071898132620) (lf 7674584199774221926408) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194343) (lf 7969849215037097885734) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842271574581133446) (lf 116557561495636) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 8265096210403906191418) (lf 11879702695) (lf 11879702695)) (node (lf 121510330785941) (lf 7674512144379207122956) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007723) (lf 7969930296323065118788) (lf 1007723) (lf 1007723))) (node (node (lf 2214764553) (lf 1053941279321047068) (lf 2214764553) (lf 2214764553)) (node (lf 104466155454618) (lf 1117019165116121164) (lf 104466155454618) (lf 104466155454618)) (node (lf 14832738461) (lf 7453277320681902964756) (lf 14832738461) (lf 14832738461)) (lf 3277119)) (node (node (lf 1318945) (lf 16644571304) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 1103492970789290026) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 8560181045397803286550) (lf 131407277777095) (lf 131407277777095)) (lf 3260783))) (node (node (node (lf 106507) (lf 12080701530) (lf 106507) (lf 106507)) (node (lf 129204361732267) (lf 136353133527116) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966989007) (lf 8560054936911655288840) (lf 14966989007) (lf 14966989007)) (node (lf 62129454063665) (lf 8560262118987189125158) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715081) (lf 136353804247126) (lf 10805715081) (lf 10805715081)) (node (lf 106114751783085) (lf 954875284074168396) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511405016791359471638) (lf 6272586616372495335436) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3482023)) (node (node (lf 87421711769747) (lf 1080969474155085852) (lf 87421711769747) (lf 87421711769747)) (node (lf 864796144299262110) (lf 1080981565830021206) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1008928926440472734) (lf 5903651740395191353366) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3457357)) (node (node (lf 1335331) (lf 136354475606112) (lf 1335331) (lf 1335331)) (node (lf 7046995977) (lf 5682263782215928414216) (lf 7046995977) (lf 7046995977)) (node (lf 7584161893) (lf 8191102050933888303130) (lf 7584161893) (lf 7584161893)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 1008892087766876188) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 105564659810348) (lf 99517413531813) (lf 99517413531813)) (node (lf 1053955576194228362) (lf 7305586267904576503816) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 131407411962059) (lf 8560226086891635212320) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112711552835717) (lf 136351925231674) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538124849165) (lf 131953475846234) (lf 33538124849165) (lf 33538124849165)) (node (lf 132506252353741) (lf 7674737322161552801800) (lf 132506252353741) (lf 132506252353741)) (node (lf 958563) (lf 8560226092389193351210) (lf 958563) (lf 958563))) (node (node (lf 1220629) (lf 1080990363466727526) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 16644571226) (lf 12550840499) (lf 12550840499)) (node (lf 6510288983) (lf 7969786150348663422988) (lf 6510288983) (lf 6510288983)) (lf 3522845)) (node (node (lf 121506840682645) (lf 94569275015212) (lf 121506840682645) (lf 121506840682645)) (node (lf 8338874188302428700867) (lf 8634112177562782056544) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714698912) (lf 7453232285785140805654) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211615))) (node (node (node (lf 4630683653) (lf 123156577706080) (lf 4630683653) (lf 4630683653)) (node (lf 1035920284480454790) (lf 1117021361991925804) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793849485) (lf 7231844327605877866504) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 8560172045895129923620) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 1008918476045942860) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 136355549446256) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 8781695088973470040072) (lf 14295916691) (lf 14295916691)) (node (lf 958565) (lf 7453376422963449479230) (lf 958565) (lf 958565))) (node (node (lf 86871553228934) (lf 7822194192156302082076) (lf 86871553228934) (lf 86871553228934)) (node (lf 1531963) (lf 1117009269511323724) (lf 1531963) (lf 1531963)) (node (lf 52232909905995) (lf 7453178241490100633620) (lf 52232909905995) (lf 52232909905995)) (lf 3522861)) (node (node (lf 6375596055) (lf 105565599891514) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 1103492969312894996) (lf 1630279) (lf 1630279)) (node (lf 13134604253569890156580) (lf 7674701301061115166742) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3408231))) (node (node (node (lf 1237127) (lf 94567328858156) (lf 1237127) (lf 1237127)) (node (lf 1044931881915957384) (lf 126456723570790) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436465227) (lf 7305658325498614562824) (lf 5436465227) (lf 5436465227)) (node (lf 16040943847) (lf 7674728331454972461094) (lf 16040943847) (lf 16040943847))) (node (node (lf 3288473613) (lf 1080980467862077524) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 102261293006906) (lf 12819226795) (lf 12819226795)) (node (lf 121510330671253) (lf 8781316788803793485836) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007277) (lf 8781695121958818873412) (lf 2007277) (lf 2007277))) (node (node (lf 729109) (lf 7822257242551085383708) (lf 729109) (lf 729109)) (node (lf 4094124077) (lf 1117010369559838804) (lf 4094124077) (lf 4094124077)) (node (lf 53332690001999) (lf 7453367392674450538516) (lf 53332690001999) (lf 53332690001999)) (lf 3211591)) (node (node (lf 123705863954589) (lf 1008918477992099916) (lf 123705863954589) (lf 123705863954589)) (node (lf 4765294601) (lf 5682227753418909384712) (lf 4765294601) (lf 4765294601)) (node (lf 131407143526567) (lf 7969930271034297679894) (lf 131407143526567) (lf 131407143526567)) (lf 3375473))) (node (node (node (lf 1155211) (lf 126455917625355) (lf 1155211) (lf 1155211)) (node (lf 129205167055019) (lf 116560312959060) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714443) (lf 7453277314084833198088) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792259289136) (lf 7453340383171314171946) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14027071633) (lf 128652189450330) (lf 14027071633) (lf 14027071633)) (node (lf 132504104607919) (lf 136353133625420) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311441748119) (lf 7674539165976971395084) (lf 119311441748119) (lf 119311441748119)) (lf 3244301)) (node (node (lf 711654513434574986) (lf 1117009266290098204) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953567392) (lf 136353803960406) (lf 12953567392) (lf 12953567392)) (node (lf 1585320401457315920) (lf 7674539171474529533974) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375445)) (node (node (lf 11208532131) (lf 136355549347952) (lf 11208532131) (lf 11208532131)) (node (lf 7047159817) (lf 6493920521460625080328) (lf 7047159817) (lf 7047159817)) (node (lf 136905372803241) (lf 7453367395972985421850) (lf 136905372803241) (lf 136905372803241)) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 1035926881885274156) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 7969660047360073564168) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355549880488) (lf 8560199061995336056858) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 24740957921293) (lf 16644472971) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633913990596238000266) (lf 117659824504918) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1712209) (lf 7453340364479616499720) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 7969876238833885413418) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1812127763) (lf 1035951068658057312) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607917) (lf 1035944475413495892) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976533143) (lf 7453223273088327909388) (lf 122609976533143) (lf 122609976533143)) (lf 3260687)) (node (node (lf 18143888236565) (lf 1053928081826021404) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 136354475016282) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401054597152) (lf 7453205264187376533526) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3359063))) (node (node (node (lf 1335443) (lf 136349911965724) (lf 1335443) (lf 1335443)) (node (lf 774711505958748292) (lf 8265096202707324796972) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535388921869) (lf 8559964864919107715080) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986469458690218) (lf 7674611236765148987428) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7527046286980976582794) (lf 12886007908) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304007577771) (lf 1080987067951743072) (lf 130304007577771) (lf 130304007577771)) (node (lf 1008921229322190992) (lf 7674755336560062316552) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 811091) (lf 7969876242132420296752) (lf 811091) (lf 811091))) (node (node (lf 99516339626117) (lf 136355146424426) (lf 99516339626117) (lf 99516339626117)) (node (lf 837768498751226002) (lf 126456722931812) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 794713) (lf 5682272796012252938260) (lf 794713) (lf 794713)) (lf 3211559)) (node (node (lf 990879889489084556) (lf 12886376616) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6778691653) (lf 136355146186852) (lf 6778691653) (lf 6778691653)) (node (lf 7181475939) (lf 7231889371298733047830) (lf 7181475939) (lf 7181475939)) (lf 3408225))) (node (node (node (lf 10000375941) (lf 131952670728304) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402149) (lf 102266661797946) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510062301325) (lf 8191075019440519381000) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503521126143666798638) (lf 7453250308979743342630) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1695883) (lf 1053954472319729740) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 105565599334458) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623812) (lf 6124985642184786214924) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986798679) (lf 8560262132181328658494) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675913) (lf 837768497206870044) (lf 1543675913) (lf 1543675913)) (node (lf 94905178124558541550600218) (lf 1008918473428697164) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696389844702937114) (lf 7453205263087864905748) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3326257)) (node (node (lf 14966595743) (lf 116561118822484) (lf 14966595743) (lf 14966595743)) (node (lf 127007486173379) (lf 1103492969715548186) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273252903) (lf 7674728322658879438870) (lf 57731273252903) (lf 57731273252903)) (lf 3391851))) (node (node (node (lf 756683911430455428) (lf 136350985674796) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 58827831877675) (lf 963882482523619404) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 8560036922513145774088) (lf 6375989323) (lf 6375989323)) (node (lf 16040911055) (lf 7674755353052736733222) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 1008923973604081750) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 8634085135074296856634) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834291348) (lf 6493929530858903093260) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1949886) (lf 8560226107782356140102) (lf 1949886) (lf 1949886))) (node (node (lf 1269787) (lf 918839887569453084) (lf 1269787) (lf 1269787)) (node (lf 106115691405487) (lf 1053958868151599188) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025162959) (lf 8560181044298291658772) (lf 123710025162959) (lf 123710025162959)) (lf 3424585)) (node (node (lf 123708011454609) (lf 1008922876038611028) (lf 123708011454609) (lf 123708011454609)) (node (lf 5973270537) (lf 6493884492663606050824) (lf 5973270537) (lf 5973270537)) (node (lf 1044962122311188646) (lf 6272613645666841002010) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3506545)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98966516621340) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 864793394579718188) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385788735498) (lf 5682272789415183171592) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355992209000575549482) (lf 7453277327278972731424) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 42334217805837) (lf 963872584167505978) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538393350187) (lf 1053959972629332054) (lf 33538393350187) (lf 33538393350187)) (node (lf 7583965261) (lf 7453367386077380771848) (lf 7583965261) (lf 7583965261)) (node (lf 132507057660081) (lf 7674737340853250474026) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161191059) (lf 136354475368544) (lf 14161191059) (lf 14161191059)) (node (lf 132503030800529) (lf 117660629811286) (lf 132503030800529) (lf 132503030800529)) (node (lf 999917878962077846) (lf 7231871351402665394188) (lf 999917878962077846) (lf 999917878962077846)) (lf 3162395)) (node (node (lf 10478020867438799962132) (lf 1117021360918183964) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14161584323) (lf 1080992560946430042) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 8560009908611962896406) (lf 123710025113761) (lf 123710025113761)) (lf 3490135))) (node (node (node (lf 872488965) (lf 12886278279) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 94564711612460) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104460) (lf 7231817306008113594376) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175177963) (lf 7674638258362913259556) (lf 16175177963) (lf 16175177963))) (node (node (lf 385031) (lf 131954281341040) (lf 385031) (lf 385031)) (node (lf 130304007577741) (lf 131953475846244) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898653840) (lf 8781559980984648679432) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2007251) (lf 7674755358550294872112) (lf 2007251) (lf 2007251))) (node (node (lf 954848892909928580) (lf 774711505353801756) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1098977826827436180) (lf 136354878455910) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136904298930389) (lf 7453160227091591118868) (lf 136904298930389) (lf 136904298930389)) (lf 3326247)) (node (node (lf 2214846491) (lf 12080971866) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289221) (lf 1117024664687607914) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 7969759134248457289750) (lf 15504007331) (lf 15504007331)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 98967590330412) (lf 13221666949) (lf 13221666949)) (node (lf 97318121808009) (lf 136351925567546) (lf 97318121808009) (lf 97318121808009)) (node (lf 8707854109071898132676) (lf 7231862342004387381256) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194347) (lf 7305766428382346068006) (lf 16175194347) (lf 16175194347))) (node (node (lf 1433759) (lf 1008922873824018516) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 918836584605384762) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237843) (lf 7231790286609372577804) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712106216) (lf 8560181070686570725444) (lf 16712106216) (lf 16712106216))) (node (node (lf 188425) (lf 1008905283047260188) (lf 188425) (lf 188425)) (node (lf 105015911276699) (lf 1080976068271964236) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101304989) (lf 7453232284685629177876) (lf 15101304989) (lf 15101304989)) (lf 3506491)) (node (node (lf 12819095703) (lf 12886278244) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 1103492970520854566) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777123) (lf 7674737329858134196246) (lf 131407277777123) (lf 131407277777123)) (lf 3539307))) (node (node (node (lf 92368641532038) (lf 116560313278548) (lf 92368641532038) (lf 92368641532038)) (node (lf 90068884478223274941366282) (lf 1035940076561678412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 7453250292487068925960) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913489) (lf 7969930279830390702118) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805715085) (lf 1035945568885194763) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 8855491099955487916090) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641372183) (lf 7674521151578461880332) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 8560262142076933308496) (lf 3227907) (lf 3227907))) (node (node (lf 85231410240267290920763402) (lf 1008911880117026844) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575583) (lf 8855491114249139077204) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 8191291198819703324692) (lf 15101321375) (lf 15101321375)) (lf 3342667)) (node (node (lf 8265006124671624773776) (lf 11275108442) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5436383241) (lf 7674476113383164837896) (lf 5436383241) (lf 5436383241)) (node (lf 62129454243941) (lf 7453223280784909303834) (lf 62129454243941) (lf 62129454243941)) (lf 3506547)))) (node (node (node (node (lf 1335429) (lf 954848892238331932) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 1116994973712465964) (lf 95119098552483) (lf 95119098552483)) (node (lf 129206509461699) (lf 6493929528659879837704) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407546245291) (lf 7674728328156437577760) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 112710479126669) (lf 1053944576446644282) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538124898317) (lf 12080414810) (lf 33538124898317) (lf 33538124898317)) (node (lf 123709085573325) (lf 8560172030501967134728) (lf 123709085573325) (lf 123709085573325)) (node (lf 1085498367919390896) (lf 8191264189316566958122) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013756563) (lf 16644104292) (lf 12013756563) (lf 12013756563)) (node (lf 8855301943827497320592) (lf 123158187999322) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5973401685) (lf 7969759128750899150860) (lf 5973401685) (lf 5973401685)) (lf 3293467)) (node (node (lf 86322065875085) (lf 918828893258481708) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 1053965465221365856) (lf 15235342531) (lf 15235342531)) (node (lf 123709622460577) (lf 8560027923010472411158) (lf 123709622460577) (lf 123709622460577)) (lf 3473755))) (node (node (node (lf 2483134469) (lf 116559507939412) (lf 2483134469) (lf 2483134469)) (node (lf 127005338443943) (lf 136350985388076) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510062301387) (lf 6125039683181291503624) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177901) (lf 7305793448880598712356) (lf 16175177901) (lf 16175177901))) (node (node (lf 81605370723245044590002182) (lf 954875280517398604) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 136354878357606) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107619411) (lf 8781587002582412951560) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 8560226095687728234544) (lf 1728691) (lf 1728691))) (node (node (lf 188435) (lf 918826693429919772) (lf 188435) (lf 188435)) (node (lf 516119) (lf 8486457149184428113996) (lf 516119) (lf 516119)) (node (lf 136354006221012) (lf 6272586620770541846548) (lf 136354006221012) (lf 136354006221012)) (lf 3260715)) (node (node (lf 2080595991) (lf 128654941421674) (lf 2080595991) (lf 2080595991)) (node (lf 116561454579844) (lf 1103492968507588616) (lf 116561454579844) (lf 116561454579844)) (node (lf 57731139018789) (lf 8560081966206000955414) (lf 57731139018789) (lf 57731139018789)) (lf 3457381))) (node (node (node (lf 319495) (lf 918828891312324652) (lf 319495) (lf 319495)) (node (lf 792726454291169416) (lf 12886376538) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707854107422429315212) (lf 6272640657369000624136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058031) (lf 8560145025396877279270) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187857) (lf 1035944471588290644) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 954865382295502906) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237829) (lf 7969660049559096819724) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007707) (lf 8560226106682844512324) (lf 1007707) (lf 1007707))) (node (node (lf 270357) (lf 1080962877085319196) (lf 270357) (lf 270357)) (node (lf 104466155389082) (lf 1117021364139409484) (lf 104466155389082) (lf 104466155389082)) (node (lf 1008927826794610844) (lf 8560081965106489327636) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3350935)) (node (node (lf 2214830097) (lf 954875282463555660) (lf 2214830097) (lf 2214830097)) (node (lf 5436399685) (lf 1044953869060997208) (lf 5436399685) (lf 5436399685)) (node (lf 131407277777063) (lf 7674755344256643710998) (lf 131407277777063) (lf 131407277777063)) (lf 3285391))) (node (node (node (lf 221195) (lf 123157383045216) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 963886880570130516) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040730831) (lf 8781415865796572561416) (lf 16040730831) (lf 16040730831)) (node (lf 1657386792662138960) (lf 7453277332776530870314) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 11879456905) (lf 123154631229530) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849709) (lf 1008918479602712652) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215052822) (lf 7231817308207136849932) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3383707)) (node (node (lf 102815008792731) (lf 136352328024092) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691323553) (lf 136353803878486) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 6272586621870053474326) (lf 1843297) (lf 1843297)) (lf 3490125)) (node (node (lf 2617548835) (lf 16644374628) (lf 2617548835) (lf 2617548835)) (node (lf 7047159889) (lf 5903624711100845686792) (lf 7047159889) (lf 7047159889)) (node (lf 136905372803303) (lf 7453250302382673575962) (lf 136905372803303) (lf 136905372803303)) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 85771235917852) (lf 1597575) (lf 1597575)) (node (lf 95119098552453) (lf 1035933478955040812) (lf 95119098552453) (lf 95119098552453)) (node (lf 1053954476615417994) (lf 7453160220494521352200) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407411962027) (lf 8560262115688654241824) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112711552966797) (lf 112163072041036) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068316686594672508940) (lf 16644472922) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 123709085556881) (lf 7969885227341442498568) (lf 123709085556881) (lf 123709085556881)) (node (lf 958547) (lf 7453340386469849055280) (lf 958547) (lf 958547))) (node (node (lf 5704491029) (lf 1080990361923141643) (lf 5704491029) (lf 5704491029)) (node (lf 12148170915) (lf 123158188032096) (lf 12148170915) (lf 12148170915)) (node (lf 729175) (lf 8560081960708442816524) (lf 729175) (lf 729175)) (lf 3195173)) (node (node (lf 121506840682637) (lf 1008900885806055468) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 1117019166458298464) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 7674593214670058078230) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3277151))) (node (node (node (lf 9463472261) (lf 11275395172) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583082487942) (lf 1117024660526858284) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130305886871693) (lf 7305631303900850290696) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856929895) (lf 7674737337554715590692) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433745) (lf 112159246549068) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 954868686601748538) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 5534689831825006821388) (lf 14430134467) (lf 14430134467)) (node (lf 958549) (lf 7674755366246876266558) (lf 958549) (lf 958549))) (node (node (lf 963857191810515078) (lf 8264916049926136627228) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638576050203) (lf 963882476483821644) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 7674539170375017906196) (lf 52232909840411) (lf 52232909840411)) (lf 3178801)) (node (node (lf 6375858207) (lf 918836589839876154) (lf 6375858207) (lf 6375858207)) (node (lf 6912794691) (lf 891795197443751958) (lf 6912794691) (lf 6912794691)) (node (lf 13134604255219358924836) (lf 7969849206241004863510) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3424615))) (node (node (node (lf 1368199) (lf 1008900883859898412) (lf 1368199) (lf 1368199)) (node (lf 1044931881915941000) (lf 128655746826346) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5436465223) (lf 7453232278088559411208) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994831) (lf 7969876236634862157862) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5435957261) (lf 136353670029396) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 1053944574500356154) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834406084) (lf 5682272791614206427148) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1941725) (lf 7674755370644922777670) (lf 1941725) (lf 1941725))) (node (node (lf 270345) (lf 8264979100320919928860) (lf 270345) (lf 270345)) (node (lf 4094124061) (lf 136353669660756) (lf 4094124061) (lf 4094124061)) (node (lf 105784551419033653416149022) (lf 7674728321559367811092) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227975)) (node (node (lf 123708011454623) (lf 112161461141580) (lf 123708011454623) (lf 123708011454623)) (node (lf 5973352519) (lf 5903588682303826657288) (lf 5973352519) (lf 5973352519)) (node (lf 127008828350631) (lf 8560226081394077073430) (lf 127008828350631) (lf 127008828350631)) (lf 3408241))) (node (node (node (lf 1269899) (lf 126455917928550) (lf 1269899) (lf 1269899)) (node (lf 129205167022243) (lf 1035944474608189524) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972615) (lf 7674638242969750470664) (lf 14966972615) (lf 14966972615)) (node (lf 132507192107241) (lf 8560145027595900534826) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14027202705) (lf 131950724382810) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766697) (lf 963886881375436884) (lf 106114751766697) (lf 106114751766697)) (node (lf 122610110881991) (lf 6272613637970259607564) (lf 122610110881991) (lf 122610110881991)) (lf 3293453)) (node (node (lf 837756402579759242) (lf 1035913683048022044) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106115624206496) (lf 1117019165787209814) (lf 106115624206496) (lf 106115624206496)) (node (lf 12986944728738332016672) (lf 8191048005539336503318) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3391829)) (node (node (lf 11476967587) (lf 954862088592457772) (lf 11476967587) (lf 11476967587)) (node (lf 12101532535098593296452) (lf 7231790284410349322248) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 136355549880550) (lf 7453376403172240179226) (lf 136355549880550) (lf 136355549880550)) (lf 3441021))))) (node (node (node (node (node (lf 286731) (lf 9328869383) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 1053941280394788908) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 8191020976244990836744) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925227) (lf 7453223284083444187168) (lf 1925227) (lf 1925227))) (node (node (lf 42333143965709) (lf 105565599621178) (lf 42333143965709) (lf 42333143965709)) (node (lf 8633913991695749628042) (lf 1008923976355545174) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465229) (lf 7674701293364533772296) (lf 5436465229) (lf 5436465229)) (node (lf 132507191877809) (lf 8560172049193664806954) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10134659219) (lf 1035951066443415563) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 1053958873923010644) (lf 132503030833297) (lf 132503030833297)) (node (lf 999917878962176198) (lf 7674584201973245181964) (lf 999917878962176198) (lf 999917878962176198)) (lf 3293455)) (node (node (lf 18143888236557) (lf 136349911646236) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 131948912345178) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212121) (lf 7674566193072293806102) (lf 123710025212121) (lf 123710025212121)) (lf 3408215))) (node (node (node (lf 1597587) (lf 94569275416620) (lf 1597587) (lf 1597587)) (node (lf 810740302977712260) (lf 954857685714108460) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 42336231399437) (lf 8781325793804024987656) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986469458493610) (lf 7969759141945038684196) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7527046286980775231620) (lf 126456722931723) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 136354475704416) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080978823360118928) (lf 7969903241739952013320) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 679987) (lf 8560172052492199690288) (lf 679987) (lf 679987))) (node (node (lf 117110136348821) (lf 136355146457194) (lf 117110136348821) (lf 117110136348821)) (node (lf 99517816152213) (lf 128655746220132) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509781) (lf 5903633724897170210836) (lf 123709622509781) (lf 123709622509781)) (lf 3227943)) (node (node (lf 990878240020267148) (lf 112162267005004) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 136355548889188) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 7305676347593705472022) (lf 7181492323) (lf 7181492323)) (lf 3440993))) (node (node (node (lf 11074117765) (lf 131952670539787) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824393) (lf 1035930180957028410) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306155323533) (lf 8560009900915381501960) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503521126143398363182) (lf 7674611237864660615206) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302663) (lf 136353133158476) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 1035933479894564922) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623764) (lf 6272559594774731063308) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974951) (lf 8781695118660283990078) (lf 974951) (lf 974951))) (node (node (lf 188437) (lf 954862087518715932) (lf 188437) (lf 188437)) (node (lf 94905178115550791936065562) (lf 1117015866581188684) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696388194831515674) (lf 7674566191972782178324) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3359035)) (node (node (lf 10671579287) (lf 117660630450262) (lf 10671579287) (lf 10671579287)) (node (lf 127008023044291) (lf 936836691275677728) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808136231) (lf 7969876227838769135638) (lf 61029808136231) (lf 61029808136231)) (lf 3441003))) (node (node (node (lf 79174032212100) (lf 136350985707564) (lf 79174032212100) (lf 79174032212100)) (node (lf 58827831894059) (lf 112162266366028) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 8781397851398063046664) (lf 7449731147) (lf 7449731147)) (node (lf 16040911023) (lf 7969903258232626429990) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436088337) (lf 117656804687958) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672337) (lf 1053944574500438074) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761367) (lf 7231799293808627335180) (lf 1761367) (lf 1761367)) (node (lf 1818814) (lf 8560262136579375169606) (lf 1818814) (lf 1818814))) (node (node (lf 32437673631771) (lf 954868684588482588) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691405471) (lf 1080980466318475348) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321431) (lf 7674755343157132083220) (lf 15101321431) (lf 15101321431)) (lf 3490121)) (node (node (lf 864779649745649808) (lf 116559507652692) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7047012361) (lf 7231754255613330292744) (lf 7047012361) (lf 7047012361)) (node (lf 1071984270166769830) (lf 7231844337501482516506) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3359091)))) (node (node (node (node (lf 1106053) (lf 837755301926486044) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 7822257251347178405932) (lf 1351717) (lf 1351717)) (node (lf 113813212455107) (lf 5903633718300100444168) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355992207350703931434) (lf 7453340377673756033056) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 80999653353768227677749252) (lf 102263910252602) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 1080981570393604182) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 7674728314962298044424) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 8781541985277836836906) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403111059) (lf 126450683117579) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607889) (lf 117660629893206) (lf 132504104607889) (lf 132504104607889)) (node (lf 999917328870719638) (lf 7453232280287582666764) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195163)) (node (node (lf 10478020867438799962124) (lf 1117024659453116444) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 15235326147) (lf 136355146186842) (lf 15235326147) (lf 15235326147)) (node (lf 123709890961617) (lf 6272631657866327261206) (lf 123709890961617) (lf 123709890961617)) (lf 3359067))) (node (node (node (lf 1409359877) (lf 12886278283) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 1080958476085837868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495237412451287052) (lf 7305604282303086018568) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726093) (lf 7969786163542802956324) (lf 15906726093) (lf 15906726093))) (node (node (lf 385055) (lf 16644571271) (lf 385055) (lf 385055)) (node (lf 130303739076749) (lf 16644472932) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 7969930263337716285448) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 7969903263730184568880) (lf 2007219) (lf 2007219))) (node (node (lf 954862087519248530) (lf 98967322066972) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 134152566636692) (lf 136355146891370) (lf 134152566636692) (lf 134152566636692)) (node (lf 1117015867454570708) (lf 7674521155976508391444) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3162411)) (node (node (lf 2214846487) (lf 123157383282784) (lf 2214846487) (lf 2214846487)) (node (lf 116561924366530) (lf 675614718748180488) (lf 116561924366530) (lf 116561924366530)) (node (lf 15772442819) (lf 8560054944608236683286) (lf 15772442819) (lf 15772442819)) (lf 3375461))) (node (node (node (lf 13221798021) (lf 837764098019508268) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289445) (lf 112163072409676) (lf 128104984289445) (lf 128104984289445)) (node (lf 8117504253868195217548) (lf 7305649318299359805448) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090831) (lf 7453340380972290916390) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695903) (lf 1008922874092453972) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 1117004870256787514) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530389) (lf 7305577262904345001996) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712106200) (lf 7674755369545411149892) (lf 16712106200) (lf 16712106200))) (node (node (lf 5972877321) (lf 98966516301852) (lf 5972877321) (lf 5972877321)) (node (lf 105015911211163) (lf 136353132871756) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804045) (lf 7453250299084138692628) (lf 14832804045) (lf 14832804045)) (lf 3522875)) (node (node (lf 14966579351) (lf 128655746728042) (lf 14966579351) (lf 14966579351)) (node (lf 1035945575395639430) (lf 936839989810561062) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608643271) (lf 7969885235038023893014) (lf 128108608643271) (lf 128108608643271)) (lf 3162479))) (node (node (node (lf 92368641532036) (lf 117659824873558) (lf 92368641532036) (lf 92368641532036)) (node (lf 90068884532267570048622602) (lf 1053954475071193164) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448523) (lf 7674611221371986198536) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913457) (lf 8191291208715307974694) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879456909) (lf 1035945571368353878) (lf 11879456909) (lf 11879456909)) (node (lf 1369155862660497424) (lf 1117021362931449914) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 103367511432038939215151174) (lf 7969669056758351577100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 8781623070961850581072) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 105563586068508) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325103) (lf 1117021364676280404) (lf 12819325103) (lf 12819325103)) (node (lf 14967038159) (lf 8560226080294565445652) (lf 14967038159) (lf 14967038159)) (lf 3391821)) (node (node (lf 1008911880453079184) (lf 16644374618) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7047159877) (lf 7969624018563054534664) (lf 7047159877) (lf 7047159877)) (node (lf 7047274597) (lf 7453232287984164061210) (lf 7047274597) (lf 7047274597)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 963856091493089308) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 954868685662224428) (lf 99517145063587) (lf 99517145063587)) (node (lf 927853687049044106) (lf 7010438362724686807048) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 130307900334283) (lf 8560172043696106668064) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 112711552868493) (lf 1080966174479351866) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538393350181) (lf 126455917625434) (lf 33538393350181) (lf 33538393350181)) (node (lf 132505178595533) (lf 8781532959386884407304) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085498367650955440) (lf 8560199070791429079082) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161240211) (lf 16644137060) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 12885721178) (lf 1466419) (lf 1466419)) (node (lf 5973401685) (lf 8560054939110678544396) (lf 5973401685) (lf 5973401685)) (lf 3326235)) (node (node (lf 121506572230805) (lf 954857690277511212) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161633475) (lf 1080987063388242016) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714764496) (lf 7231871356900223533078) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490139))) (node (node (node (lf 4630618117) (lf 117659019567190) (lf 4630618117) (lf 4630618117)) (node (lf 783718705347707014) (lf 1117019162968637484) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130306155323595) (lf 6272613635771236352008) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906480301) (lf 7674728330355460833316) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187979) (lf 963882479772155980) (lf 1187979) (lf 1187979)) (node (lf 1062944631225090188) (lf 1080992565509881962) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430150867) (lf 8560262102494514708488) (lf 14430150867) (lf 14430150867)) (node (lf 134155586912434) (lf 7453367415764194721854) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 253975) (lf 136350717411356) (lf 253975) (lf 253975)) (node (lf 319511) (lf 8634031101774372962380) (lf 319511) (lf 319511)) (node (lf 136354476007638) (lf 7231817312605183361044) (lf 136354476007638) (lf 136354476007638)) (lf 3309867)) (node (node (lf 4228112411) (lf 131953476305008) (lf 4228112411) (lf 4228112411)) (node (lf 954875284410613892) (lf 1103463281961631756) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13134604255219359170628) (lf 7305766419586253045782) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3506533))) (node (node (node (lf 581639) (lf 954857688331354156) (lf 581639) (lf 581639)) (node (lf 1044931881915957412) (lf 123158188687456) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707854109071898083468) (lf 7010510420318724866056) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194319) (lf 7305793449980110340134) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140957193) (lf 1035944469373550603) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 8634031091878768312378) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237781) (lf 8191020978444014092300) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007675) (lf 8560262135479863541828) (lf 1007675) (lf 1007675))) (node (node (lf 172041) (lf 136351522717724) (lf 172041) (lf 172041)) (node (lf 102816283967642) (lf 1117024662674341964) (lf 102816283967642) (lf 102816283967642)) (node (lf 1826911) (lf 7453340371076686266388) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 6509830173) (lf 963882481718313036) (lf 6509830173) (lf 6509830173)) (node (lf 5973270597) (lf 5460866824533992112136) (lf 5973270597) (lf 5973270597)) (node (lf 128108608413863) (lf 7969903249436533407766) (lf 128108608413863) (lf 128108608413863)) (lf 3309935))) (node (node (node (lf 352267) (lf 12080734308) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 116560312877140) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 7231916385199915925512) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792662138928) (lf 7969786166841337839658) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14026940553) (lf 9328951386) (lf 14026940553) (lf 14026940553)) (node (lf 106114751783081) (lf 112163071754316) (lf 106114751783081) (lf 106114751783081)) (node (lf 122610110882003) (lf 7305604284502109274124) (lf 122610110882003) (lf 122610110882003)) (lf 3178765)) (node (node (lf 102814874558611) (lf 1117004868243521564) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115624206496) (lf 8634085150467459645526) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332689952801) (lf 7231817313704694988822) (lf 53332689952801) (lf 53332689952801)) (lf 3539277)) (node (node (lf 2885984291) (lf 136354878259302) (lf 2885984291) (lf 2885984291)) (node (lf 5973352457) (lf 6124985639985762959368) (lf 5973352457) (lf 5973352457)) (node (lf 132506789404841) (lf 7453277323980437848090) (lf 132506789404841) (lf 132506789404841)) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 1035913683047514123) (lf 1204363) (lf 1204363)) (node (lf 99517145063557) (lf 1080969475228827692) (lf 99517145063557) (lf 99517145063557)) (node (lf 1053955576127045770) (lf 7674521149379438624776) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407411765419) (lf 7453232293481722200100) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 6346382602072256233604) (lf 116561118552148) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068316684945203691532) (lf 123157382725728) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 132505178579089) (lf 8191246156226359771144) (lf 132505178579089) (lf 132505178579089)) (node (lf 958515) (lf 7305793455477668479024) (lf 958515) (lf 958515))) (node (node (lf 10182981046450943836164) (lf 136354877988966) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12148170899) (lf 1053965470992777312) (lf 12148170899) (lf 12148170899)) (node (lf 6510288981) (lf 7453340366678639755276) (lf 6510288981) (lf 6510288981)) (lf 3227941)) (node (node (lf 121506572181645) (lf 1035922483570327596) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042021443) (lf 1117021365481586784) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013430876934635680) (lf 7969741119849947774998) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 11275427940) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 954865387664212026) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301381) (lf 7453205256490795139080) (lf 121510062301381) (lf 121510062301381)) (node (lf 61030076833871) (lf 7674755351953225105444) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695889) (lf 112159514984524) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 963875885856505914) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 5682263784414951669772) (lf 14430134419) (lf 14430134419)) (node (lf 2040053) (lf 7969903271426765963326) (lf 2040053) (lf 2040053))) (node (node (lf 117657878806662) (lf 774704904525938716) (lf 117657878806662) (lf 117657878806662)) (node (lf 32439015923739) (lf 8634040108973627719756) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 6272613642368306118676) (lf 50033349713947) (lf 50033349713947)) (lf 3211569)) (node (node (lf 10805829787) (lf 1008908582387449914) (lf 10805829787) (lf 10805829787)) (node (lf 6912925767) (lf 1103492969447112726) (lf 6912925767) (lf 6912925767)) (node (lf 1892455) (lf 8560145016600784257046) (lf 1892455) (lf 1892455)) (lf 3457383))) (node (node (node (lf 1630343) (lf 1035922479140667403) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 131954281709680) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 7674593206973476683784) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994799) (lf 8191237165519779430438) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214731785) (lf 136353670062164) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 1080966172667232314) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406036) (lf 5903633720499123699724) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16376496348) (lf 8191264204709729747014) (lf 16376496348) (lf 16376496348))) (node (node (lf 5972959241) (lf 837755299309240348) (lf 5972959241) (lf 5972959241)) (node (lf 4094009373) (lf 8486511196778003169364) (lf 4094009373) (lf 4094009373)) (node (lf 12913153249393756454942) (lf 7969876226739257507860) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293511)) (node (node (lf 106113677893777) (lf 1053954474265886796) (lf 106113677893777) (lf 106113677893777)) (node (lf 7047094343) (lf 6051162634893771505672) (lf 7047094343) (lf 7047094343)) (node (lf 131407143297191) (lf 8781587010278994346006) (lf 131407143297191) (lf 131407143297191)) (lf 3441009))) (node (node (node (lf 1400971) (lf 128654941151338) (lf 1400971) (lf 1400971)) (node (lf 6862972516324592599178) (lf 1053958873117704276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714439) (lf 8781442887394336833544) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107217) (lf 7305793452179133595690) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7674638256168252833928) (lf 16644104282) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390276241) (lf 116561118183508) (lf 97318390276241) (lf 97318390276241)) (node (lf 122610110881943) (lf 7231844329804901122060) (lf 122610110881943) (lf 122610110881943)) (lf 3162383)) (node (node (lf 837755303000948874) (lf 136349911564316) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12953452704) (lf 1117021364810498134) (lf 12953452704) (lf 12953452704)) (node (lf 1585320401457315872) (lf 6272613643467817746454) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424597)) (node (node (lf 12013838499) (lf 963869287847215148) (lf 12013838499) (lf 12013838499)) (node (lf 12101532535097922191368) (lf 7305577260705321746440) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 131957033582760) (lf 7674755346455666966554) (lf 131957033582760) (lf 131957033582760)) (lf 3473789))))) (node (node (node (node (node (lf 286739) (lf 774704907143184412) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 1080962878159061036) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 8559955857719852957704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 7453232291282698944544) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 24740957888517) (lf 918836587893719098) (lf 24740957888517) (lf 24740957888517)) (node (lf 1417261) (lf 117659824586838) (lf 1417261) (lf 1417261)) (node (lf 7583965263) (lf 8560145008904202862600) (lf 7583965263) (lf 7583965263)) (node (lf 132507057856721) (lf 8781532978078582079530) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403094675) (lf 1053965467436007520) (lf 10403094675) (lf 10403094675)) (node (lf 106114751733905) (lf 1080980471687282772) (lf 106114751733905) (lf 106114751733905)) (node (lf 999917878962176150) (lf 7969732107153134878732) (lf 999917878962176150) (lf 999917878962176150)) (lf 3326223)) (node (node (lf 15944730714125) (lf 1117019161894895644) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 16643817562) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179345) (lf 7969714098252183502870) (lf 123710025179345) (lf 123710025179345)) (lf 3424599))) (node (node (node (lf 1597603) (lf 12080971911) (lf 1597603) (lf 1597603)) (node (lf 810742502000967812) (lf 1117009267363840044) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388872717) (lf 5903651732698609958920) (lf 44535388872717) (lf 44535388872717)) (node (lf 1062978719843958954) (lf 8560054952304818077732) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 253969) (lf 128655746457706) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 126455917625444) (lf 97318390243469) (lf 97318390243469)) (node (lf 8855446076609906966672) (lf 8191264170624869285896) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 111830139851395718072385586) (lf 7453376415266868084784) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117110136283269) (lf 136355549077616) (lf 117110136283269) (lf 117110136283269)) (node (lf 134152566751396) (lf 131954281152612) (lf 134152566751396) (lf 134152566751396)) (node (lf 136903762043093) (lf 7231799298206673846292) (lf 136903762043093) (lf 136903762043093)) (lf 3260711)) (node (node (lf 990879889489035404) (lf 116560313516116) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 97926681115943859833552900) (lf 1117021365884239974) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15772475619) (lf 7453250300183650320406) (lf 15772475619) (lf 15772475619)) (lf 3473761))) (node (node (node (lf 13221601413) (lf 16644374663) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289447) (lf 1053944579466543162) (lf 128104984289447) (lf 128104984289447)) (node (lf 121509793800333) (lf 6272631650169745866760) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503516619794991923246) (lf 7453277330577507614758) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433735) (lf 136353133191244) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 1080969476168351802) (lf 7449468971) (lf 7449468971)) (node (lf 12544308434414017740820) (lf 6493920523659648335884) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974935) (lf 7674737355146901635140) (lf 974935) (lf 974935))) (node (node (lf 2214780937) (lf 963869286773473308) (lf 2214780937) (lf 2214780937)) (node (lf 94905178124557991190806554) (lf 1035940071327170636) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101305045) (lf 7453223277486374420500) (lf 15101305045) (lf 15101305045)) (lf 3440955)) (node (node (lf 12819095707) (lf 12886278234) (lf 12819095707) (lf 12819095707)) (node (lf 127008023109831) (lf 972865488294707232) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798918) (lf 8191237156723686408214) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457387))) (node (node (node (lf 756683911430455428) (lf 12886376583) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 58827831861283) (lf 1008918478797406284) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 6494019600652427411464) (lf 6375989319) (lf 6375989319)) (node (lf 8855513644349823500462) (lf 8191264187117543702566) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5436219409) (lf 117657073123414) (lf 5436219409) (lf 5436219409)) (node (lf 1369121227842879504) (lf 136351924912186) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 48934106488855) (lf 7305586270103599759372) (lf 48934106488855) (lf 48934106488855)) (node (lf 15973728446) (lf 7969930299621600002122) (lf 15973728446) (lf 15973728446))) (node (node (lf 32437539397651) (lf 963875883843239964) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953575611) (lf 136353669742676) (lf 12953575611) (lf 12953575611)) (node (lf 123710025162911) (lf 7969903248337021779988) (lf 123710025162911) (lf 123710025162911)) (lf 3195211)) (node (node (lf 1008894837821505680) (lf 1053958872312397908) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5973352517) (lf 7305541231908302716936) (lf 5973352517) (lf 5973352517)) (node (lf 1071983720075411622) (lf 7305631313796454940698) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424627)))) (node (node (node (node (lf 1138821) (lf 105563586355228) (lf 1138821) (lf 1138821)) (node (lf 1315075282931302404) (lf 837764095402262572) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 129206509478091) (lf 6124994647185017716744) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407546245347) (lf 7305793446681575456800) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 81000833945388945089052676) (lf 1008908580441292858) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538124898341) (lf 136353804615766) (lf 33538124898341) (lf 33538124898341)) (node (lf 7584096337) (lf 7969876220142187741192) (lf 7584096337) (lf 7584096337)) (node (lf 1085498367919587536) (lf 7674755355251759988778) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013723795) (lf 126453166162020) (lf 12013723795) (lf 12013723795)) (node (lf 7084346957107568115856) (lf 1053959973434638422) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1777753) (lf 7674593209172499939340) (lf 1777753) (lf 1777753)) (lf 3244315)) (node (node (lf 88521223397525) (lf 98967590600748) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 136355548889178) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961569) (lf 6493992586751244533782) (lf 123709890961569) (lf 123709890961569)) (lf 3391835))) (node (node (node (lf 2483101701) (lf 112161461428300) (lf 2483101701) (lf 2483101701)) (node (lf 96218610196643) (lf 1008900881242652716) (lf 96218610196643) (lf 96218610196643)) (node (lf 1495239061920055308) (lf 7453178234893030866952) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906726061) (lf 8560081973902582349860) (lf 15906726061) (lf 15906726061))) (node (node (lf 647199) (lf 16644571275) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 1053968768722354278) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 8191291192222633558024) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 8191264192615101841456) (lf 1859795) (lf 1859795))) (node (node (lf 954862087049461892) (lf 837761900137103388) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 417831) (lf 136355549544560) (lf 417831) (lf 417831)) (node (lf 123159866687700) (lf 7969669061156398088212) (lf 123159866687700) (lf 123159866687700)) (lf 3195179)) (node (node (lf 4228128799) (lf 12080971876) (lf 4228128799) (lf 4228128799)) (node (lf 954875284410613892) (lf 675614719150833672) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15772442787) (lf 7231916392896497319958) (lf 15772442787) (lf 15772442787)) (lf 3391845))) (node (node (node (lf 73735) (lf 105564659351559) (lf 73735) (lf 73735)) (node (lf 128104447385737) (lf 116561118920788) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707800064226900869260) (lf 7453223270889304653832) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192090799) (lf 7674701309857208188966) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695919) (lf 116557293060180) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 954865381624414266) (lf 11879702699) (lf 11879702699)) (node (lf 121510330785989) (lf 7453151215494289850380) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905574121688) (lf 8560199085085080240196) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 729111) (lf 1035926880811532316) (lf 729111) (lf 729111)) (node (lf 104466155454634) (lf 8855473095452583051340) (lf 104466155454634) (lf 104466155454634)) (node (lf 14832803997) (lf 8560054943508725055508) (lf 14832803997) (lf 14832803997)) (lf 3211583)) (node (node (lf 14966841503) (lf 131954281611376) (lf 14966841503) (lf 14966841503)) (node (lf 1035945575865442438) (lf 909820591069544490) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 128108608643239) (lf 8191246163922941165590) (lf 128108608643239) (lf 128108608643239)) (lf 3244399))) (node (node (node (lf 1138699) (lf 117659824906326) (lf 1138699) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 1080976072835465292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 7969759126551875895304) (lf 14027448519) (lf 14027448519)) (node (lf 62129856716849) (lf 8560226090190170095654) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940557) (lf 1080981567373705302) (lf 14026940557) (lf 14026940557)) (node (lf 97318524526761) (lf 1117024661466382394) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511432038939215151126) (lf 6125012663782550487052) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3416479)) (node (node (lf 85232590957989897410068490) (lf 1035933477881298972) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325087) (lf 1117024663211212884) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 8560262109091584475156) (lf 14967038111) (lf 14967038111)) (lf 3440973)) (node (node (lf 1008911880453062800) (lf 1080987067146436704) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5973254153) (lf 5534689829625983565832) (lf 5973254153) (lf 5973254153)) (node (lf 7584161895) (lf 7674593216869081333786) (lf 7584161895) (lf 7584161895)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 85771235835932) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 1008911881190768684) (lf 99517413499043) (lf 99517413499043)) (node (lf 8634004080183119200394) (lf 7231799291609604079624) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307900334251) (lf 7674737335355692335136) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 112710479093893) (lf 136351925198906) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 128654940913754) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353743) (lf 7453376393276635529224) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085497268139327664) (lf 7969930282029413957674) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7748434236364146507923) (lf 1053968763756265483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 483379) (lf 131954281152602) (lf 483379) (lf 483379)) (node (lf 6510288983) (lf 7453277316283856453644) (lf 6510288983) (lf 6510288983)) (lf 3440925)) (node (node (lf 88521223348365) (lf 963864889532268588) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 136354475049056) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976714764448) (lf 7305658333195195957270) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3539291))) (node (node (node (lf 2483200005) (lf 11275427930) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 8855491092258906521644) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082829) (lf 6493974564656153624584) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994218401956012) (lf 7969876235535350530084) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1187975) (lf 112159514902604) (lf 1187975) (lf 1187975)) (node (lf 1062946280693858444) (lf 136355146793066) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916739) (lf 8781623031379431981064) (lf 14295916739) (lf 14295916739)) (node (lf 2007157) (lf 7674728344649111994430) (lf 2007157) (lf 2007157))) (node (node (lf 712727) (lf 864785696924467228) (lf 712727) (lf 712727)) (node (lf 4228177943) (lf 8855392030659290234956) (lf 4228177943) (lf 4228177943)) (node (lf 136354476007636) (lf 7305604288900155785236) (lf 136354476007636) (lf 136354476007636)) (lf 3457325)) (node (node (lf 6375596059) (lf 16644473000) (lf 6375596059) (lf 6375596059)) (node (lf 116561924366468) (lf 1103489670777962516) (lf 116561924366468) (lf 116561924366468)) (node (lf 13134604255219359170596) (lf 7453340372176197894166) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3359079))) (node (node (node (lf 1122439) (lf 963864887586111532) (lf 1122439) (lf 1122439)) (node (lf 1044928033423917192) (lf 12886376548) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1695823) (lf 7231871349203642138632) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 7453367402570055188518) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731789) (lf 1035944471856726100) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 1117009268303364154) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 8559955859918876213260) (lf 119311307415701) (lf 119311307415701)) (node (lf 208915397509180) (lf 8781623064364780814404) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 5972860937) (lf 864793393505976348) (lf 5972860937) (lf 5972860937)) (node (lf 855786745484361882) (lf 8634040113371674230868) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690034775) (lf 7305793440084505690132) (lf 53332690034775) (lf 53332690034775)) (lf 3342661)) (node (node (lf 106113677910173) (lf 112161461059660) (lf 106113677910173) (lf 106113677910173)) (node (lf 7047012421) (lf 5534653800828964536328) (lf 7047012421) (lf 7047012421)) (node (lf 131407143526599) (lf 8191264178321450680342) (lf 131407143526599) (lf 131407143526599)) (lf 3342703))) (node (node (node (lf 614411) (lf 126455917895782) (lf 614411) (lf 614411)) (node (lf 102816082649251) (lf 1008922876843917396) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972619) (lf 7305703361494888349704) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792661942320) (lf 8560081977201117233194) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 11879587985) (lf 126450683035659) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849705) (lf 1080976073640771660) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441748167) (lf 7453178237092054122508) (lf 119311441748167) (lf 119311441748167)) (lf 3195149)) (node (node (lf 6862900449933387776138) (lf 8634031075386093895708) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953567408) (lf 1117015867252277334) (lf 12953567408) (lf 12953567408)) (node (lf 53332287299617) (lf 7305604289999667413014) (lf 53332287299617) (lf 53332287299617)) (lf 3342673)) (node (node (lf 2886000675) (lf 136355146694762) (lf 2886000675) (lf 2886000675)) (node (lf 7047094281) (lf 6272559592575707807752) (lf 7047094281) (lf 7047094281)) (node (lf 136904835915945) (lf 7453340374375221149722) (lf 136904835915945) (lf 136904835915945)) (lf 3391869)))) (node (node (node (node (lf 1335435) (lf 1080949681804935196) (lf 1335435) (lf 1335435)) (node (lf 99517413499013) (lf 136352328155180) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 7969669054559328321544) (lf 1679437) (lf 1679437)) (node (lf 129207851638955) (lf 7674593222366639472676) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7526974222789667537028) (lf 12886007898) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 1035951071677956192) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353681) (lf 8560181037701221892104) (lf 132506252353681) (lf 132506252353681)) (node (lf 1007715) (lf 7453367408067613327408) (lf 1007715) (lf 1007715))) (node (node (lf 99516339626131) (lf 136354878021734) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824099) (lf 1080987068757049440) (lf 12550824099) (lf 12550824099)) (node (lf 6510288981) (lf 7674728317161321299980) (lf 6510288981) (lf 6510288981)) (lf 3326245)) (node (node (lf 720662262378037388) (lf 136350985945132) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5704884293) (lf 1117024664016519264) (lf 5704884293) (lf 5704884293)) (node (lf 1859683) (lf 8560036930209727168534) (lf 1859683) (lf 1859683)) (lf 3342687))) (node (node (node (lf 11074084997) (lf 126455112589414) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824421) (lf 963872586918969402) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323589) (lf 7674566185375712411656) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503521126143666995246) (lf 8560226089090658467876) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1302667) (lf 1035940071326973963) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 105565599252538) (lf 4228259887) (lf 4228259887)) (node (lf 963886882651390098) (lf 5903624713299868942348) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2007253) (lf 8191264200311683235902) (lf 2007253) (lf 2007253))) (node (node (lf 117658348609670) (lf 8633850931400998748188) (lf 117658348609670) (lf 117658348609670)) (node (lf 94905178124558541550665770) (lf 1053954470105006156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696389844703002698) (lf 7231844334202947633172) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3244337)) (node (node (lf 10805829783) (lf 136351925469242) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 936831193717538838) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616135) (lf 7305793441184017317910) (lf 61029942616135) (lf 61029942616135)) (lf 3506535))) (node (node (node (lf 1122313) (lf 1035922481624170540) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 16644571316) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449747535) (lf 7969741112153366380552) (lf 7449747535) (lf 7449747535)) (node (lf 16040943823) (lf 7453376409769309945894) (lf 16040943823) (lf 16040943823))) (node (node (lf 3288473609) (lf 117657073041494) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 136351924830266) (lf 16040452263) (lf 16040452263)) (node (lf 9002984002601856041108) (lf 6051207673089068548108) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16040845503) (lf 8781560015069509140550) (lf 16040845503) (lf 16040845503))) (node (node (lf 729121) (lf 8633913981795782049820) (lf 729121) (lf 729121)) (node (lf 1564735) (lf 8634085149367948017748) (lf 1564735) (lf 1564735)) (node (lf 12913153249393488019486) (lf 7674737328758622568468) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3342663)) (node (node (lf 123705863938193) (lf 1080976072030158924) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436399625) (lf 6124949611188743929864) (lf 5436399625) (lf 5436399625)) (node (lf 1071984270166999238) (lf 8560262110191096102934) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3457393))) (node (node (node (lf 1663115) (lf 128654941184106) (lf 1663115) (lf 1663115)) (node (lf 8633859947400709554314) (lf 1080980470881976404) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845519) (lf 7231979435594699227144) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107185) (lf 7453367404769078444074) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1204243) (lf 16644137050) (lf 1204243) (lf 1204243)) (node (lf 132503030833321) (lf 1008922877649223764) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441649815) (lf 7305631306099873546252) (lf 119311441649815) (lf 119311441649815)) (lf 3211535)) (node (node (lf 837756402512576650) (lf 1008892085149630492) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1597507) (lf 123152013983834) (lf 1597507) (lf 1597507)) (node (lf 1585320401457250336) (lf 7231844335302459260950) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3473749)) (node (node (lf 15235063971) (lf 98967589961772) (lf 15235063971) (lf 15235063971)) (node (lf 12101532535098593280008) (lf 7453151213295266594824) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 136355080093864) (lf 7969903251635556663322) (lf 136355080093864) (lf 136355080093864)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p31705 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d4398872f0fda1fcc37587250dfe002c7e280b3077616f422b83cb1bf540de075807906761bec0c0809f013a079c31a85490dba1b043548627148d121e000902b18b637b40df8059027204146a580ff00220cec0da80df009e2f2c0758075057e40d40c0816b0e1a1fcc37f873d01660bb40ab84570cd2121c73290271cc540d60758079013e027478081e680030004819c3311c8d40c602c81bf027100068158331000140be31a82b0a05b09ac39787f30e7a1cca39ac735030a060c66747359a02061c6a14733857e1cb607182e68e271cb413546fb80ea06d419d873302d5000615f8e431bda01d40da833b1e9e381c07180651a1a0a340c2826d0e6a1e7437d871300013eee7dd872e9e9f01640df813900223d3a7f6cfed04d93d3e02c8f4ea0571dac72683351b6d40a601f8f2e80030234000816a9fa701d403c826f04da07d41438fd31c39409e2c984a8a04b070c2c481e687a301741e8473384de1c463998710a047052c6db476b86620ccc6cc470b8ea61daa37ac6f50fe21c2a810c02500220eca78fc03f1e3d407e12280f700b601aa80ec1bf01a1406e0fc82229fbb3f741374f0780fa3c1a80cc0411e25405e01d8f3ca02b00fc78947038e0602ca809c18102d5404607d846f01a1403e07d900d88e2034259dc4eb16753f267e4809080cf0944033500b80763cba036c04104a201b2804c5890a11401e07d9002a00b1d643b3c7f30ecd400e03e82cf01a1106603f8418a0030c14068441d80fe10727ffc05b05a203427fec41d00360342383c70701651bf637e80b29f573eac11647218e420bb23a8c7d30ea13fee34683109f67002c0598fb30dd13fe63ce87349fef01640e684fd02751d7e3a9875e9f933f240594ff581720c3a134c33b04d13fce25985570a811f7e02d87de9fe301d413447338fa61cca7f7c26b1fdb02347f5c7350f3a1bea7f4c07901da0a9c7e94fe783a20de27abc2d104691f7e16887de8f1f1fe43c747058e0a02ca3bdc7f90ef51cb63968f5705cd3f963a2837c9f4b00ec0748f2c8e8b03ac7d246f38de61d127f1c03f00d13f8623980d09fbf00f40344fc781d23f1a7eec0b31f661cba7b0c03f1ec13f6e3f687249fb303e42c981ec85d71cbc7dd82ea8def1fcc37b4fd79f4e0baa785c6a70dae3c2c3f24faf8d4e3ebc3d64fd59e8616da3fdc7fb0dad3f4e022809c80cb016401d80648e4701d402981f71f8a09ac3918fd18fe61cba7e7c1e106f93f360298fc49f970e847a24fc98dfa1fc437a406581d201927e3c07900760272380c70101651d6e3f6875a9f8b07dc1164fc3807601640324fad80ae3eb27e0c38509d60efa7dfc03d1e5d3c7601f8f1c9f7b023417386f71f771fcc39e474180fe11b406846ed8dda1d027d2c079032e3e927dcc7d30e21018e02b80629f6f1fcc3864fb581d60df27d9c7f30dfd05ee03d817a9f63041409c4faf90061f92114c07d04513eb601d80649e7f01fc79f47298dda1ca23e1c7f90f853eae39480b30dda1c12114c2d9050108861108013045105fe03d810d02fd3ea61738fa781661cec3f886fc9f4b010c04e4fa380b60b743efc1f9046901a602b80688de31bc43ef4fa180f605fa7cfc47b0b293e7632886e28d9b1afc29386cc9f37080c10286b49f331afc36e4f9783aa15f20c5c16903151bce37987f58fea1b5a7cac7f70af113b636183bd09d93e4e2be87f78f461bbe37787f70dad1b2635e86c89f2307f40144f8f8d7a12d4293812509b93e362bc877b0ff21e8a3f3c7e70d4d3e2e24e86928e2f1c5c3bec7ef0ef93e2635e85f30d953e1e3ca87ab0e953e163bc878d90061e32364c5f30d913e0e0b4893c9f0307842ce4f7f8ef21e0e40187829efb0d441a9831f04fd3dee18682f901a13de633d86dc9eef008c01285b09eeb154404981df03453dce10482db04fd3dc63638519026e13ba7b7c6a91e193db616c827c89570b5c13f44a1894202f42554f6b8d76144c25784c29ed3004401283ae9ecf0d441aa807d03f60b6413f4f6586ce0d427b1c5030a02045a7b0c057049e01a27afc54903d2079c0e083769e370e3c78d4f5d80fe11d41c7841c864f1b041934f5b9eb632b41ee8c9a9eb73d4c65883e119313d6617587218e423d5e3f8873a9eab02f406681e69ea70fcc1ed8c9e9ea314247994f4f81e201927a6c3cb1e97173435a4f4986320c9a7a3c0c3019200a27a2c6b90b763d0e36b87b10fde1fea0fec1fd03fe1ad27a0c05d08ea0f2279fc47708393cf602b80f900c93cee07881bf03c93ce623f80d09e6f042c25f4f358a921142799c1c30ae13cc607881bf03cd3cbe0788f2d80ae0192795c105025507be2a4845483d307bc05c81e89e5318d436e46cf8d7a1b3a793c6bd0d993c962c58f2388e212a2790c6cd0c053c7e02b80f30496019a78ec057049e019a78dc07f08ea105278cc5910db93c4603f83891e213c5e237805d070e0f2a78ac05708de0f2a789c05701ea0192788c43108da1052787c46f07913c362a886dc9e17200c3fa4f098c263c1e16d82809e0b080413e47af8ff21eba781c6ab1e0318d477fc5490db93bf636984030a89045608a81789df71abc2f185df05be08d277cc35d14393bde25b84b900513bd610082d704793bce3698557096614fa778c51709123bba5a2c48b091e2d12777c3bd07f5) (ReplayFast.packedGroup 6 0x3eaa7f5cfeb1f4a30f27f5c001038203ac7f680e720162ecc651802d17fe3c3c6278045206a066c7f586dca0230dc47f7c2e10dc13fb600081c10122402c5d9802d17fe3c3c62780451fda0a1c0a28c1b03823fba7f9c1b7194d3fbe7b681389fdb07dc03a87129fd70ab47e9c44501413f260698f2c9f8b072c2204fc385c211f40684fc183823ef60f68fb18a9606927d5c07504da1c4c1468d029ee71d14143871285d70aec175826a9edb008c0878329044d1ff63c586a68123024470387fd02b6316a7a9c38707651ff60488e0701c63e94686818500070a3415d80750ffa000c3894f49806607d4046c08d1fd609aa242c28703023f1a136c07505123db2048c0011e9202420b2c03f00c502466868f731c3a02446a590291ea502466868fbf18b63dcc70e8049038200ac02780d9051a0aec03a82e70ffa1cf439d81810dee3f44048826d02c2052c0b28e651b321bf40828f2b027612142928e631f1f03e40f34f7381b20a3403a8f6d83ea1c4a0f5c54903d53d7e1c6838b0d693d6e02282ad089202827abc2ad0db93d4e0aa8c5a9e9b06dc37e4f499f4a316c00081c1179605540168d4a9e830dc41708f258aca1b82787c2bb051200dc398c1f504d6083c38e87309e13061c4004f0581f2128a77cc03f1e5900b6021802c900705546aa480182021bea3ffc15b1c0d1c4e15d87128ffb01c47de47f980e23f223f9c0531f551fc602e8f4c8fdf00f479646fb858a1bea134c07504d11fb615f82ec8fcf118c7e047e18bd23d6a3ebc5511ebd019e02e80668fab0174808472385861c8a3e9c3f51ea51836368860c8c171b4430546098da218222a1c6d30a8514fe369853e8b731ae42dc416b80e605aa048c071012109ae03a826a82db01cc0b6416f80e605ba046c0710119101e03b8406877f01541df422d80a608b2202c0770809102603b8408811f01c404744c98d761322263c6bb098d131635d84c484df01d4137440b80ee102a19fc6d5067d151636985448a831b4c2a043478daa0d1a1a2c6d506890d0e36a834286831b541a044c38d76130a136c07504d91f3677c89708b771ae42dd45b58d7216d22dbc6b90b6d1eee3f787e68f631fbc3dd47878fde1e1a3b1c7ef0ec51eae3f787b08edb1fe43b6400b8fda002a38ec7ed0e391c263f687088dfb1fc437e47558fe21f323a6c7550e991ce63aa87388e331d5438c47a98f561ea23cac7ab0f291e2e3d5878a8f031eac3c047738f561dca3b2c7ab0ec91f1e3f087c68f7b1f843de47718fc21dc23d9c7e10f651bae40186ea8f83200c3e047b790061eda3a9c7530fad1e7e3a9879e8eef1d4c3bb47578ea61d5a3cec79d0fa91e6e3e9879a8e371fcc38d46d790021b5a3f5c7ff0dad1fa63fe86d68d4f1fac35347e58fd21a9a375c7e50d4d002e375800a9deb0b64325836705093afe074803b00c53ae602d8f569d371b4c7f94e938a9e3e3a73cc07d1ee512ae03e84aa9ccf01f47b64e0180ba3c3a6fdc0f91e49105603f8414814b01e405240a180f20282195c6c1065508d602d8234882f01fc20b441b80fe106a11ec05b047908e602d8238846f016c11b423b80b608ea142c07d050909f603e827c84ff01f413f428180fa0a0239bc07d1e090a0e03e828289bb1afc26e46ff80fa3c221e5c05d079504e602c8138827f016409f406b80ae01aa04fc079013d027603c809c814701e4051413d80b204f209dc0590275138e35f84e289bf1afc26f44db8d7e136a270c6bf09c10ca63608328865b1b0419646cb8d7a1b2a08ac07b022905e603d817882ef01ec0bb417d80f605f21e6c05d07990f3e02e83ce879301741e446e98d823d221ddc38f1e81055e07a8f1c81670104797406580b63bd2016c1972069001e1708fe0800340ac0008e4d1d3637dc73c82bd00e607dc0038e0d01c600b43a78d1c805b001c706806502b6320a003ce7903ee37dc0398e9b057a1cbc6aa80071a3a03641468031030e3fba003c72f1aaa37dc0038c831d3606fc73c8059027e00b40db8ebf09fa055c75e402d805a037c08081f700e60af402981571d7a13fc27e8eb901663afa003c0eb1f8500068158001000e40cc15f83bb0dd237b467b8df31bd201c414681f720591ba61988073057e390c62d8e071a1a0cec06f818500560a347f643bb8e6e31ac39781551a9902ce23380b31f561bfc3f986e90776002a39bc2bf00ea1cdc6f68c2f19ee07dc06f874f851a1c4a39bc72f057e06d419d833100ea34346a5828d0202061c136871102d51cbe0df844180b23ec2003d033000240ac0038df318d61104392c15b1c111c362d68028890f18b436e44419c8606fc02c8139020a3534008813f01d6014c0da8073057e11040ab8e908883037c03c84ff09fa3a2474984671f520a1c05083df07b23a3c2208e7e82bb1f8439b4007800240ac243800702ba30bc0ad8de882bb0afc03a81f7067609bc39787f30e9e06d41b0400780ea0afc02c8c5b1bda381c06f81b5067605446a58105027204f405c81cd1cce05743f9870d0e5e09bc7e980072025057602786ff0166119c72f84ff02ba3992243c0012056121c0fb81bf00ea0afc02c8139027e008c008802501fe043c0828357206e2f0c6178d3901be00b46fd872504d60ca41438289044e37aa6fdc1bb1c02140c27e8dfb07c637fa392c1f700a6)) (q (ReplayFast.packedGroup 6 0x9bc31f8c4f038207b42c9814b0e5e1daa627c0010ffe0354401863f04de313c0df83312045313e07b81ed0b260cc40b08ebc8ed705846ea463f86e61daa137c0010ffe035440180f7189e0b4c1b981c103da052c39781c102c237542c4863f1bae06dc1374c838cfe1b82627c331189d1dae3b58c4f82961cbc6db4bcb8a9a3e62401c0f710060dcc0e081e503da152c0d28bcb05a601e482a84570ad2313c0db81551ad1313e169826e9797052c0aa8d2a90070cc4401463f9ba611746eb40d58ffe18fc06a8c3d0e6a200640090609767153c36e480182923f1460d4735987a054c5ff40d5800203cc3ff87ef01aa37a40a98d3881ab3c7c07982c31f5a1cd438980d51a8e054c7024713999e054c680463f8ffe0b0c00080f70c7e1c4c7df8bb3179620040f281ed0302065c5f48f1901aa1a2c62782a920c22ee61698312900307040df8c83066e306a389c0f703ee1c4c6178bff177206044008373038207b42c9815919492ee607b8e9f20c11c4e78f80f71b321c4c1b981c103da16447d681a48e27405c690463f800203dc3ff82c303ee014c3898fbf185e2ecc6518bb9179607940c0819703322fa406a8c4f20c20b4c36e82a9061e0c4c12686690cfe32a4655845f04de18fc7f94bcb86e61dac6414713800203dc3ff81f700a602445e58c2f17fe2ee40a281591836329402c8dfd030220041b987131f7937f65dc80f7204a07946538373036e11747038c828b67112c2d98e029797000478f87ff01ee36645e58d2106e63f025e5cbcb00011bee0008ebf04a200ec78f80f70ffe0b0c0fb8d5502021bec7188ec1006e417c05080b308963ad42d9c62d0b662aa26cccf1f01ee2f2c74f8d21858634725e5c0f71f592ee60d481c10386320c70e8ca6812303dc1618ca31bfa359478f8e3d006e1cc46d882871a4202cc7e3803b0122066c0508ebb08960b4c1b9863106251ffe5dc8c5b17961ffa6a5c39307221ad25e5c00101ee2ee462d8bcb02aa352c0b0814b1cca366408281bf027613fc72f83df07b20f947318e571cd2164c34681e709420664726c43f0db9387622e8e069773000407987ef1771381e03a82c506763f726f6c0f30fdd34362a4844a9773352c5dc81531c0d2ee60008f1f1c3a352c6f681f501e612146868f091c9a0dcc0e08bb89aab0cc46aa506788de0f2a7e4c03d1f913f4e1558fd2a0cb34046d88e04a0c7350c06b8cce9a3b0cc46aa8d1d1b6238c2400cc8310022ffa81fd03f1f8d41861988c82a0bf0a1c19887311c61417632a86e0a0b711f41e550598fde353282bc4d90db9415602c81cb01a1414e2b286e4a0a3073409c504f8c5a189a823c65f0dc118fe16186df1956170431f90471f991c4e1b982d3058601e4068845704de06dc653871308f632ac64b85c50e463f34143872b06261d4c3348640a09b18ac825c64b0c493fe60e083712062043c1aa426f858607dc03a80530e0a3fe4137504985aa1a0c188501d80b2407281fc2fb1d7d403e34586dc9e9f0aa436e4eb18b1607b2757c0cf09451dae397876a9d5b073c1b84ea78a9a1b7274fc373038207921b2c36501a139ce16981cf201d391e0e787129c5304ac0988109064d382e2d386269beb03cc7964db1806240fa6a8c64d01a1345e01d837305a603cc01b8731050e3f1c0508313033618c436e448581e63eb2048c1f5058a040401b86fb090a1cc2000c001012237d468b8c7902b6052c0aa8e0b1b621cbc6a84d179c8e345c0698e7305863e9474f4d179c8e39cc0fb807305863e9468b8f4f1c1606ac0a9815f029206146a88ead1b6203540828ff7039638a409d8eaf1ec213fc7588ea70b86119c3f94f4f9c8e0b0c7a78f2ea08f1d4c3955045820a04ea821c6f10fc9001e0e58059000d41062de83ca9d5704ec01283c89d3f345c06d8eab20323a7c01a8f2d007e38a481fc2910e613d3e01e803f1aa238a40c380d4812300040488f4f18d6056c0a581551c12369c3978d4ca07b3d7c1d94f4f9e9e38240a981491a9a3f146d35037839604e27a7d0371e9e369a81dd031207300447965037828a3fae7df8d4c9e931bcc19f4f39870e0f22787c2bd0b8219b4320471385c23ce21cec39d04210246048807503ee3c3c000871319ee3d247f5815b1f4a30ba7a4cbc3038203ac0168d3902aa3eb4617471380021c4c7a4814902a633a47e28cce9e931c4c0008fa502b63d2281ac47b07913d260a4815318363f145ff40d585223d22046c02b01aa0232819c427011d02466f680911c8540b628183c8a05711bc25150138d0e1b72805c387075d3fb601383b09fd71c4c6f44fb183fa088a7b9c6bd0db93d6615e85c10cda3d641164d03823e085401447138002340c389871084df09bc3a7c33906e11c4e3898d0301223dcc0fb874f02961cbc6744fab89ae0eca7b9c09103ee340c3a787131ee51d3e06f82bb00ea1d3a7b9c155199d2ee60f68fb103c91c4e68180010e261c460aa8d4302963f146c1416b82d61c4413747139a06037c04881f700ea00047b9815501be09b46a381c11772011481a819b01d6037c0fb80750e261b741438f5b0142356422283eb1ac9340e04881f700ea3fac6818d011e1f0a3406c87129a073eac06980d917d23be46818f0f1f7e333a7d5c1f700ea3eac7f68be89f5703c477c8faa9fdb0a343894fab83ee) (ReplayFast.packedGroup 6 0xbb2690c10d0275347627d8d1788f60f3a482c475120934061a68e6699ef0aac655c0ed0141320e1be8e730b3931ae1998d9c987b16842db4c2f895e144426247ad8f6e1eb25e8c5470db9246e2a384da8263041c0bb412d826200440964917820e05e2486c62b0db924161c783ca876f1eac3e243ad875a00541db48f78fd21bc433c48d581de028245fc7810fd5229618c835490bb1dec3d785b50d46130a40ec31906551ffe18c83288f2f0c243484775896a137a3a7c7e90f8e18323a6c4b509b91c6636086dc8daf1df43a346b783c20de21a3c7a30af10d0e3be84c4853b0c241be429b8e321b5a0c6c7c10fe9057647b818d0eea05741a387930f8e24345e88c2f122d05760c683470f261f1c0ae87fe831b0d1c3c98771053a241403b80710a92151c45f88d50e9e10b20aec3470da61e540c6815d0c5e21720c6c6dd0d6e1faa0aec3470f2e1d3438c879302ba0a74482807300e201d414d82e3114a0d0c1ba81d103c2063440e48eb85e64002448c6570caa03440ef849f0b3121e632b80d083bf077c0ec80d08f97049419547398c5a3e62352c2e10ccd0d1e47b829d120a0d1c03980770e26150c2a288d50aaa12b425988eb0a4a14142ca8f1709b50d1e03980770a8e0d1a215c30306f90d1e47b871311a90a76039807700ea0a743e587c90e9a1e5447b85430a8a155435286e506be0d1c39c429d853a1ffa1a1c07300ea0d7c1a1836711210a76215829d0eeb1b74360887888572294215889106ce1b9437185550c96246c635881d187a23dc03980770da6150c3c987950ee21fac3ba86bb117e153446a4c6b80e601dc2a7855111aa23dc45f87130eea313e3b88792987b0d7442e887904ea1a7618c834e88570a74039807700e21a741ac835b10ba20742a7855111aa23dc45f87130f261dc43ba842b1236120c325873186061a4a34ec6d500e601dc03a873106860d141af869d0dca1fd42aa878d0a8623da398c07300ee1d2c3a687950dae1a6c2a288f6853b01dc038829d12361cc4318862b0c661f243e088bf121a245c3b9842d0d721b441d288d50fea21741ac835d1122229440e887906320d9c09286e3069e0cac16d880183f609fa14ec801053a1dd445f862d0fff245c5e8890c8eeb01dc03887fe853b0a74486473991220d9c452429d8eea1ce43b9807100ea1ae45e889170c5e217461787eb053a1b5410688910dd221e2617c62f10ba0d6444888a510f20c641b386e30c260d3a5e8c07700ea1c92400c66900ee01c43e487c70ee6200431a862d10ba245c48686d10d721fa41ac8891114a21e418c83670dca1b8c1a782db08fe199a5e1c12506592ef617d8376900322fc3ffc48d08551f9617181d106f51d3e1d2890c8e6b11c424f80d08e6301dc03a862b121a245c392c5a30c191c7609284dc8e2712c42a2471180ee119437e470d80f203ac06847098f7a1f920f7c419083a0e240f746fb838603e480646f98b4e18822d9c54b034d121601d809e873b0b5434284730ccd0c3e0869030844318d4229419b849a3fea08ec30f06261a0c12b40d782260c640bb406d81e601b2048c22104460c6c1944061866a374a01bc28903ea0baa000c00100c2390c01b8c6b01221c92053c311019e1292048c03718d605840a581551d22369c6a681bf020a04ec27f8e8901ee2f441ef83e507b23a3c74a8e7f0d1a164c25081e70aa23932046c04b1f5500de07980371c12054c82c4037811a3a3c01b80db090a3442046cfbf01e635340ac81451d22369c2c98485037e3cc403581ed04a20c2436581a50942153429b40379e3e38840f980531be63a3c7f58f1f1c4201cc0808037016639fc2428d11030e109c04786f90e121c74005839d023901860468061012202343ff8001014e035c4008c3c82d71e6c2af40d79f920232053c2c30e6a3c7c0698f2d0076418c38980d720c90246048808d01a61ffc000871106e607040f680a71f7e164c652814f0e5e306a053c08d01a600043ff80910e2207041b981e5032e3efc5f480db1945024604680d30ffe0b0c0008091185e34e478f8deb006e02cc3988db11bf20a1c67b8fc703363afc01d832d04a23cf42d980a08123023406987ff0002024437d870d02d6029a37dc593014e0dcc0e081ec814f0b0c8308f1f1e7a00ec68e409180020244053816b86e60b4c7fc40a780021ffc16190611e3e347400087ff20c23c7c04880a70302066c19686fa814f40fc79d4091811a024407281491ba5024604680d30122029c3f78c3c814f024404680a701a61ffc16181f700021c441698373038207940c0819702d62f0a048c0911b0605146a14091811a029c06987ff058607dc000809101b6313c1698373177a07043a74bbd983634ac5de8ce91e3e345c6c8474f83ca06040b5c1030e9e05aa627cc4f066236da627c1451aa92f0e6e980db19d11c467df90608e1b1c346b381451ba91c360ac814f1a550356272855e811b023406a87110ffe0354046815b066238322d7c5af0e191c460ad87109007200c22e84671db5200e774845b1db91dae012810902160f44137c5d70d69023606a87ff000209bc0aa8d39178603dc16181f70ed60cc46fb82d3038207940f68181032e066467b8161011a1b746ff82870b12320c189476b86e60cc46fb463f89661ff4278426f800203dc06a87ff1006))) (q (q (ReplayFast.packedGroup 6 0x18403780831e2e059c36683b51029059e03086d5018602fc05a8167100e20641ac8f270d96079c287855909521a341be455990261aec7ca807f00f20084007848f0912207c40886310766113a0b3c06f01063c5c06180bf016a007400781e70256129c0b488f302ce23247d581d5023623ec254848f1a890ed606180bf00f6237c2b88df08647339419a8d0a80c301bc78b80bf016a008400e800f00c20c8c1da88f3102e237c36688c903ce04ac1d988f503aa046c1d18d3e876b020c03f807b00fa000436580bf016a0074007853b076a079c09584a710160cb41be824d0121129e03d807919de34c419a90051a450ed605f80b5001e01ec36688e3102a079c79681d51ae20cd46f04323817e02d403e807b0c0a059c19186cd10ae238c40a81e704c605a40ea8de28647020c05f80b5003a003c03d8323100e05a40f3812b1e5a35c419a8d3086470c5c1318555017e02d400e800f03ce04ac67d88130d761b941af8eba82cf02fc05a801d001e216446f86cd03ce04ac699406181063c5c06180b500fa059c2a88323076a129c2ac806110b223cc47d88b704c612346d483351c89018606180b5094e01fc3dd885b10c2214c246840300c2398a3ddc31700fe01f413187bb1b4e0cd472147bb84c60d6429d86f28ab3030c05a84a700fe01f403d890711f2000449088c30a7612346bc83351bdd0ed619181670aa2153c3658f270aaa3c5c0618021001e007c2fc85f304460f2c370868306fa0664297832d0a1a12b443f8021001e0ed441b87bb11ae234435c85588f7701fc03e86bb0ab2217c4608e7f121d156618b86d50d8a16943dd87c5106220947ee883c8647059c36d806f01063c5c03f807d00f61814312862700021b2c2e585550186239c3578f270bae14320b3c06f1e4e143c36585e90aaa020c35e83170daa3c5c06180b500f20084007807b0346069436e8119064620142ac862d0dca1b841af83730c7219640b388e71e5a0f2c2fe850d04a612b410688ed10b2232447a88b706b20e947a248ed8a7623b43a387dd06820d64430885319bb122c33948ed8f561df426288d7187a2342473c3170daa215c46f88ed11ce0d6429c86c50b421ae478548058cf61b822acc6bd0dba030c05a807f00f23c9c31b84a920ee135c22643238d7a1b74041807f00fa01ec00086050dc21b2c793867b02ce41dc31b426180f201ec12f88b70a76302c6bc83eb1ae9097e12f8ceb0842339212fc423084a370a037c06f09ca030c05f86cb1e4e15c4370816709ca14ba0b3c6bd00fe01e400e801f00f6153c0d286dd20fe133426b81250cf6113419186b50c1e18da043c55120ed020e83d86ca80df139406180bf0ae23c5c05a8021001e01ec1e48f2d03ce420409b8d7100de20642ab881680df06dc03f807900de01f40b4816710b22014479855903aa35f466e8d831b02097c1308083010e0e147d94d719ae2056c6055081826e36240ad8c209be305a46bdcd7b066a37c283fc0c3016a41f634084a8a0f7030400f82350bee08f283cc48d1f2941de06180b500fe01e4010800f076611342298687095141d61d9844ca0e70c441be50718a5e3c9a837c14b191941b62958f26a0d714a47935069896a1594283502380fe01e4010800f0c5a408a7d5c62b1f5541961d285b499df336c19a8ceea0c70c5c1ac9000a0c317d411e505f86663aea353c6a720b31e0426150558aa21142825c63906be1b8a81fc6b1064d408e1d98452a02f01e403e83031f8d3fee03c807b1ff540362a385250e9940160c48d70a003098c3794d3d8b4616da699c81711f2098c67dc07d1a6633ec0c281871a7933ee699807900fa33140c18cfa9ff7152c0f081a29ff3100c29f4ff38a3e12c42624ff19a4632ec0c28d249fd712bc28a84c49eff1b1c09b8515023613bc7bf84c49cff0e9413184031cfd3f762d18263080618327e4c5cb0d6934c603c807b1bc234c40c48cee99f31fa43788672978324a448580c3016a01e403d88c7094e33e2379c6d500fa01ec1a28bc10de53f1e31982b29f83098c1a2860b1f7b1f1c3a44cf9891a022c67c4fad8f6616d2699c07900fa01ec6788de3031234ca0c6c18d0c153aee36a83591d753eae03f807d20953d2610c82b49e7b3c7c1be4f3b8aca165a798c4a908a13c5e00e80bf02713c2606180b509510d0e1a187fa9dd322fc2614edd8c961a4a76dc7af0dde1a7c2db4ebf808e028275ec9e50742274a75dc2631e91081e10382090d693ad635a820906a93a7e2308385077e40142054e9588ca0e142e283be9d2301dc23186fc9d1f03b415080a09d1303dc734c1c101a1399607b81c301a1397e23e83ce9caf0b3c14f8e4d83f609f271ec1c105a60dcc1b84e3181e205926ffc0591bfd1c762a58525096a1c72710c5a30b713876026903c9c1b3754068807b06a938261cf83a31175381e2118421199538163be87c4829b334c0a68cba9c0718a431684149bff01742854dfd88fa1b826fcc0f901d633422ebc4fb07261b842eb83ca9bef14ec2024df387ea0fac6e24deb809204ba6f4c5dd0479375e16983708c87181c3214dd580fa0b640684db79eba3c6c31686229b63044c7d04d99984a181c60d4d91809a00a26b4c5a90d69359e1808635012a0aca6aac2bb05ce3eec7f84d4d819e02f46a3c2371a87004c0314d398cde) (ReplayFast.packedGroup 6 0x160443b8dcb029632622c0c1d100b6015c47088e911ca23042c083730f46094c3d7820d187921de02c8057077a04dc60e887702aa049469648cd826e20d2464c8d70d96032405b88d11192128c34686871056209c38c87d706f9232600d800d0766232402d805900ae2332468c01b001a0ecc06480b700b6016402b84a911a1235e36580c9016e016c02c8057003600342fc84a90766234646488cd983a0cd462e48c980ba01640a58dcb07b2370a463c05900ae231c60e8149187d231e0ad814b1b09230e40b834689db1b0c3fe84ec8f0715e43c187a09183016c4608333066a393a460c05b00b2366c1988db89173032405b907c916f094403546f5857a1fca080c0db036e061c29d90330dea040245ac1f311330b2c1164895808201a2447cf47079522362d386289117033405e81ec91130e2420a41018202061c0b648879f3608d20b7c53b02dd21a602881b90e09219625d8861872e1ad2391c10900260c6c09442e58b8a01dc30381f70fe608b4391872b05ca1d4c320485f8d823ca242dc1e30936166242cc1071f41215e292900d1e761cbc834485583be207a429c7c70f252026404811b10d1213602d8237003e0342424c5a30b4a2d1a41ec6e30cf61b3a41bc6510dc120a625a86b4904b0e8c411c5a30b69207e2a585989037241428648198382375240bc51d0be220561d1885c902717b42d085b5085220363b987b490171fa43b8842e900f0c74090832a8f77056c0b085828e7318d404d82b28af701fc03e8e0a8ab301844249017094f17f436543b58f561f72043c07900fa0bec041c219055d01be37786a109890186030889900c2020c03780870d960ed42fc8828876b21344148895111e030c05a807900fa12a424783351c8a343c14682911c92093470f42618fba1ec419a85c8810f3c9c030806f111e020c78b80c3016a008400783b511161b34365888904c2021c44383af0946202a1dac50f00c201bc4478f17018602fc05a80790042003c03d84e50d8e0ed42ac84a71112153c2b883c91e5a06946e78c2109ae0f646e345598aae2232253c4af094e074403c807b09de1e143c3877b0f1e1e9426284c30af6223408c839b09063bcc0d2825f0aa2221a253c07900f6067c0d181190a9e222444684af185e155c3bc878309dd0ed6272806100de223c78b80c3017e02d4007888d0ae2079c796855721010986444880d017e02d403c801d001e01ec0f3812b02363fc2037cf1700fe0074007807b1ff641ac406888b1e4e14ac444812b095e046c09b8f7f1a4634ac29d888c80c33c5c0308ffb00de41ac13088571e4e201c03f801d001e01ec295812b10aa12bc08d81371efe348c695853b10b109867fd8f1704c241ac40a80b500420074007881b1e4e14ac409812b1e5a0ecc09b83a31a4e055460b4261810641ac7fd8f17076a05a4793807b00f233bc045801d001e01f4295812b094e163c2c985891af609842ac88c3116a1bce13181371ae5156603f80790042003c83a4261816a003c796807f004201f403d8605204600041d988b5026e09821dac359010641ac7fd807f00fa01ec2ac83b504c6000447c8f270a563c5c03c8021001e0ecc37985490b1a237c45b813704bd1bce8118f1700f20074007812b11be232445b808b023604dc65d455986be0de479385890dc90ed68358317067e1d1c3be8f2711be14ac464832382363faa037c0611ff62194411806f11fe21941ac8ffb10460c5c0b4832320022492191c5490c5a3e64811406f9e2e030403f807900fa007c03d88c7011601bc131892511fe05a4677823d02cf169c32c862880df01e403e807b19e205a447f4061862e3c5c03f807d00c2219403788ff0646231c0b3892504c6100c6d38bcf20bd059e030831700de0c8c47f886500f201ec1da88230a9e059a1dac1691f562f02191c54d06461ce4492432390ca098c2a688ff06b201e403d86f302d2208c0b3c1a5024a220a037c06110ca0d6418b86d51e2e237435d806f0ab20c8c1da89251252242c06180b5095201f42478166876b01fc03e862d0c4e167c2d38f0b0d8a247a191c06100de242c432807f00f218c419184510aa223fc411816920c63eac49243238c62237443283b510921474318807f00fa1e5c3dd877f0f661f1c19189250c4e192448a859f123e0e8c2f685b4864718e413183230c151eee2ac84c3074624522acc4b111fd0ed643280c100fe01f400f86810c4a249413183b520c208d21dac8dd01860084007807d109217d448f83cb122a0ecc1d18e871cfa1714720406f80c2219478b806e86471694328891e82cf0c5c1318ebb066636a2037c8c711ba242c06180c1016a01e4010800f00fa007c1d784a309120e7c4058e811a3e08d414682911d4208fc71a40619e2e030c05a80790042003c041806f00c2059c1da8f270d96143c04384a3075e156446688f3117212c41cf84c306461de43c6853f0846097c19a8e588ab33c5c041806f02ce0ed4010800f0d96021c1d780c3016a128c2ac835910aa202c42945599e2e020c037806102ce0ed4010800f1e4e1b2c04383af018602d4251850f0daa1eec40588b709621562405c489073e396419a8dc28f7722cc24485790f461bbc5df83351799156635d807900f63e4c3f581d10f02067c08c84c4876b01e403d854f0d9a0694092886e82cf)) (q (ReplayFast.packedGroup 6 0xf8476347b186621f143d885c88e6318cc39850c785fe0ada862c3a320b3209482c87b496e712c42578b72a1870e947c250c182c609741aa485d874a2172858c549216142fe12e8724a14b348c66147c9a14a1ed2216c3a50f8a1f243d587731bc20a6421650bd955a17b455950bb86120dda774c6bb1dd10c2e18580d0a1731d3c2db50b786121a4a85ac4990b3142ce7bd837ca16312642ca50af8bda2092406c42d101a16e2856c6e10c721822855c04501493f061d286bb0fd61fec7e087730f5610b41488de090c30e5443050a98bf21b2a853c0ef013d42963c084c8a147122440948bf917e1322473c3a511cd105e1c78475082d42860de81c106a5427e36885a31fa942763d58e20a13707544b650998d722ab27c3c48f0b050d167c38344a12f033409c43478f1e0d1a84ac7c70e49424e0118fa0a1230bec15b508f897600a2846c025002a04ba844c3970839390e263874f8f021ed234dc47905b6422234cc74f0d321a6c30688530a891d3e3fa874f0f1a390a845c2db0dcd422614280270839421e0e2810d02f1421607c84a89c0b3814262508390ca1072840c781098d41fe24787f6a0fb143c793507b8f8641de3ed8672a0eb079c1be47e1897a1ad23e9c7e10fa53e1625887131f0a130a834c04d0765418e2d1860d0f8a1eac41247a18f1a1e82830d00306ed417e18082b6a0670ef42e3502387463daa802c3c90bcd40060de80d08e9f1b443a743b7876e16da7f8c5f110493f7628b8b569fa70c0c1bb4fcd84020b5c1424fc18da2168c3a74fb394860d6c4a64f998daa1b4452345118a222a3a7caca4706b62542172c2bb05c9340e10e8d029edb04147b648138742204a7bfc3591f8134e60738d388ed711f43b5400381b2000a617c0f50fdd2fce2418bf283170d6c0c5491187ca2442612cc25185d05be0db816e9d131afc41442c585a63a220cdc0fb033509a616282689d1b038c3f647e780aa1f9a745c1c902f123ee2a888fa9d0f15248114e81837e04ea73fc5eb187937a616f8de89cf303bc7e9406781e6019a731c52711c9186e30d8e788e6f0b5c39b4e4f809a0ec2724ce8b1d020f646364e458bea0f2a721c6a30a89390623f82db01a1387e23b84189c2712342bc4e0f83c2207a705c5f70d9538262f486ca9c070e842da4df18d62178a6f7ce030c45379e18c83508fbf08fc3ef473385121cca6f1cabb06b625924b3c35b12cd37861d28e209b9f151c26e415982b22fba6dcc5f10bde2e825f9c3df1a151f8648c87e08fa7246465887d3196924665f98918890b03a42424da983f6088a3fcc0db08be1fe26d3c6b51ebe366e2d580289b2b0e1c7004d838ba2416a255c201095535f6078806a9af718b42d684110c412f362a58bcc9af307e411e4d2f808e0272601cc03029634ba6b8c5150a322d826abc0411e59351607988b69133171444c48e38192031c31888e29a6715440d34cf580b233d41ec83df1b8534c62a684e0995f0f4c6574d2b8962130a692c7a30b05348e0f986f48fef1fdc2c14d1f8b1a1b72687c4bf0d69342e68583eb07e23b8a685cec707ee3b2a0f5c0c5016e15440f5410185960b0c74640398072040267fc5370a6a33ee2a684b509c130fe61c8c3f07a630ea675c2bd19d533d602c8057182e33be1e98c1c92230f744884ceb8586319a617cc2f1d920fe47654c2f87de0fc47724c2587b20f941f18ed497e70f8c1ef83e51dd52f660fb87f2979f0b0c7e648f9819202dc21f88f909491c6e38d873c979b18cc36e4bc189ae23a2467cca3084a2faa458ce0911620e8446749219c1e0f7c709491992320fd41fb8ee492333b841fc8ee292230f5c646490f802e0034097890b8256241e3608f0c8e9b15343a648ff91fe379c0c38cfe91ff06240c18cf491f718d404d845491f3006c0068631076123ce359850c91db23b45f98bd5030a2fc2476c8ed17b6061c61348ed8312060c5ec48d9818a02dc0f6858091af16842da484380ba210c1ef83eb1aad210e02e8057107f2ff41e98bfa8b03016402b88d6826b3c9c2c0805d00b204d441f83df07d605540a58d2909ae36fa41fcf27026a160402e805b00b2015c41f8c59181e05145fa84d711d920fe79381350a4e1b2c2c088d9091e210c09b883e908723bc2fc8834907f160402e805900ae308460c8331182a210c36f8c250b8a20fc2fc891891b3017402c805711c204dc60c8839077a17dc48141358d96016402b801b001a23cc09a83b311b2232c47c890091b3006c00685810766016402b848f11b217e441988f91075236602c805711b2244447cc3a3066a305a421c5f70be6210a09ac8f90b0104ce09a81331f6523e61f5801b001a0ecc0a5805d00b223d61ef8dbe91e7160402d805911e60fac0a588e91b2923ce02d805700ba316447488ed87a6315a474c01b001a0eca421c48f1085239e25784c291cb017402c84b50a11238e31686668b03160479348df829e303246bc8c911ae054c46ec14917dd235e02c88c900ae2346606814517e523260ad815502963492460c0c9016e12a443bc63109451606365850f0d7a032405b88c90b0221dc25484a30d0e3a9a43bc6bd104e231c06280b7003600340f3854f024a1b7419683290d66024427086350761160636686cb0bee17e406480b7095217a4062805d00b2015c46381ed03ce) (q (ReplayFast.packedGroup 6 0xedc2db47e39c0a16da14cc6b905311e0e2d18f0a8b6f168c305457f9d6a3a9a14cc6d11e86208a07ec29901fa3df41b390eb02c61b8c2aa90f5228e1b3435e8f0d0c6215fc5558a9914fe148c850457f8c7215fc5498a79091e1f94894457f8c72123c2f886730fc61ea47f3857e863f0e8c69540fd85321af478686310aa203f42db8a5b14a6295c52e848f0be2148c18f88230736438c52886c7026e155c259878309dd16de88680fc863f1ed43d787a90fb6456207ec2990d7a3c3431880fd226905d624788c281fb1db418c831f02e6058c03d82990d7a3c343188b050a3e05d419383290d963c9c1068f61031e064c2f4824d0bee14bc41e86e10aaa13d42b681350d6a03442cf80fd090615e43d187af0f1e16dc8948b14907b18c42a8883d11c6199c681847322820e3422641758d7a0a64786863106322c1428f876d063e05d40b9813902c601ec4e786cb0bd217f46f090f90d3a44ac3708555091e15e43d1878f102e44a44f5512b8bd2154435e86df107a17442e586630a161ad425f84ad004e006c00a8f5f01a2088c049832b089a0464241915aa1f31db418c86bd0aa20d348ae827f040e1b8c1958013004e12b441e811903260ecc87c915a9bc30a6435e8f0d0c6217f42f4876d063215442978de1064e0ca434e8fa30232048c0c98223004e07f40ff83b3095a44ac8ad883d21f3120c22650a18746204a83bc48f0be2205c83b4de18d7a0d3413f820709ea1b92582cb01160e2c1424785f10b46270c19386cb041a17dc2db8b030f5e18ec83b431f8532154489d8de10642454c18f90a121f207b40978043017a0054025841d01f2113218fc31f0692452a89aca5b14a6295c5278a5d0a3a0e8c2f884b120b144ae37085010bcd44868b18afca1af1b8c85fc47f0dc937868908ea6967f04dc36384b314cb155c74d89ffa1ae13ba41ec47910c21072389c71310a618223d0c027097d1db61b686e305b61a721a3c4c70e9e208a14cc3471efa0d9c87581630aaa43d48a3842f05322a5c5368f8d14f90a6614c8a7914d23e34549429985321e82217c6bd0a9e149c36e883d0c6d0a6628e83a310260e8c28e86b913fe299424485790f461ebc3b68b3f1bc20a642174813a26a44a21a3c813068e295a766c5ed1879204e1a38a5b1d9a0d1c52986bd149e29342a784890742100c36e8813085218dc52c87710d9220dc3d3912a9d9b0d1c529914f14b52c963da876507fd0d1e1a389c7961e271a1a3c347161f44f436543479d9a2c944ee8319160a1224291854f024a3a4c8848347161d2c9636585e9227a2c944ee851f22be08343744ecd9d9a1b2a7c2c403074a34ac7c2877f02c61f1c85f83549d9b445418c86bd0bd244f48b48ecd064e0ca47b381250246065429782230dba07f431b867b09ea1b82766c6bd22d6274c2018b011d9a1b248518b029d9b0eb4250848907423b328b5c54f024a138c195804d1ebe0ec289ec3190d7a17e489e5169a2ce130c57a5167896214748624277874a09da8b2c6c71e15458e57d90db8966436a8b0cea706aa008c8b050db8aae436c74d5161804e12fc103513d8c6e1b7489e913a8a871e343e08542a2bf0e94695874f0b7545761a681fb2295456e262877f0ef61bc43d191598ce6455e8a48578a2ab122c21451538342068c021812ea2a30b7c443514f898629328a6c0cd0945452e879827e8f43148c3d047e58f261e3c37887a30cee1f942bf512b8a1e44aa8a4c6390aaa1b828a3c3670d3a43cc13f81fb0dd14516088813ca28744cc2bc4ef3a1ae3bca1a3c163068d450625d86b4a27f11b420c513d832a0ca289dc31922733d9c3745137825e449a7c6c39f091214747c68d2aa26b1e443be8d2aa2671ea43f15131a24e011c0d250ad8966155c7b8454388063bf42a186a30aaa42b2890c013004644823dbc7b70fb144be0fc85e29efb0d9c7be406f8af21e8c3bd806ea25b0e7c7b5512b8aaa15e2261c4b1080614741cf8489098610a43b8877e8f43298453a8a7d0f4229da894c4b10a81449e0d081a501d60282892c4b11df92cfe3bd86ef0da61a8436884c3073e2cfa891c72f0a0d44860979108a23f2a9428e8a80a1bb02fc86e4f3180f201fc05a80c31e6109de2578ee884170064105827701a1446688c851d1ae22d6288cd11916c1447604980d0a23701ec00f8ea6a233144c5bb511780ae016c12c50f586ce43ac371847f0ae202fc87a43479d36155c1a347a1880612243d051158832436623b90d8a227169431d860aa2231b4c3688a968f4315e43d08542a21f17bc559510d8632442e0928328a21343e41a881c10341441e03d807d06a544168808029220705d47535101863e0c8401450ff80f601e40d250fd83da068a7bec35300fa3df284bcf5d0832425c28650fb86ce0de287cc1a1034a03ac0f650f78da61b445c650f5839243727bec3671efa0d4c879c2db0dc543c62b8847f0dc543be0678570a1db0d3c30d86b4a1d70d9c37250e983ba0dea873c4730951439625684daa1c712d429384daa1c3178c2f090df88fa0f2286ec0cb039e3df286dc7910f0e3dc286cc4790dc1433e25a90cea1af1e1c3c850d5831e05e2869c6311ee543461de83a1026e36fa867c5270a0943362d586b4a197010c864c0ed01393a9e1aa835105b209fa3e2c6bf0c623a9a1f0c3f307da) (ReplayFast.packedGroup 6 0x64429f80fd1ffa2db459c8b5b080613d424183a108521dbc3d585b91c4113d659c8b6d16b6100c2a58b0903c2383c2ce85631fee10641d683a11c2205246e041918322025a0b1c0fd03c23ff42a58e0f0aaa454c0b190a115350c7e5c684b101fa07842a58e0f0b3a155427a857f02c60c7a1a3c3471a5514fe83580fc832303f4829836720d62cb407e905306ce41ac5848a5f01fa1594829906b072e446c0c883671e4a18e458c84b10cea14fc40f88ad05251c4e07e81e10a963a9c1aa81a300263a3c1be466582e643722dcc20d064e2a022d8c0fd03c2152c89d91528a830e8c2f89058885f12bc841439786de05cc1a8431f8a821e443be831e812f03f444f8397012e10bc5968397012e10bc58484ab9f0a2be2217c42f14b62c3c4e6442f885e12c42598afa885f03f42a58f730c6e1af48b0817302c6446c2178f85149a2c3c4e0442f885e155444e820a885f10bc57d4397812e2c644e38a528417152c44886e083230db4845834e812f03f47fe911b012e07847be836721d60dec0b9834f0dc615a425582cf0c3609fc00c802703f6082c14984bf083a024c2dc86d91e69025e33285b114be03f47fe911b0a961af4869916102c605cc58e85b90d6a0db42cf8b3f140a27ec4258a0709620e5c04b8a030bd618ec82c81910e252cfe07e86bd22363ff48b08b1d0b720db435a854b21a61b4c4338b3f14b906461cd840103212cfe0b980fd0d7a446c1cb809714b60a5452c409781fa05cc14985ab220a025c59f856903be4224699804b03212cfe370881f0cc6077a2d8c0fd0b62227e0f090fa8b6303f43608ffd2236458458e85b1115a2e0a1cbcf5f072e06422d8c6c10d6a2cfc00c800d003616c419386cb0bee088a332c0fd1ffa446c44f8a9b0d7a458458e866514a5227e07e8ffd22361b048b0889f163a199244fc89f17050a562f5863b05292e0e07e911b1ffa1b0489c8b1d167f1b0435a8173223603f43b6832905261b04091818f103e15a4844903d03212c760b984bf00363d7c1ca819110a70db4879834e8323152c149844d0322024c40f856901a10a4e24d849301a10a3e2a784dc8517214c77e40fd852603f4147828b06322a92147c28f05160c6407e8ab69187387c84b428f963a230c145831901fa282444186d106ce3df487586e302e615b431c828f0be20a5258ec28b06322cfa461c0fd0d720a2c18a83190da2168c54786c71536155c25988c2901b1ad43f2c5a91b3508c62d582310bc51f8e1cd90e48b6f0ea4270428b851603f42db8aa48f2b12d42708793809a0ec433bc02704450a2e14586770f261afc25a86648cef1e4c33b80fd0b6e3d940b190db151d1e4e2db8b3e8cef03f42db8a9a8ccb0d9c2dcd0ed0dc516de885828a8a87085410e80288a7f063c1944511897635a2145c28b052703f4556914701fa2ca2145c28b01fa2e745c18b1d0a862a92145c80d052603f4504880d189e203428887e30fca12c407e90f705263df487586e300f6058c0b985550ada15043c887930f2a1eac3e386f105150a3e440853f15710a2e31c86b90fd62adc44085a30e2616dc29f840108060a3c1458ab914e234f42dc86770bd615441cd848315661134332911c989f03f41498a5e8fcb03f41498a9a8fc703f4406829306ce297a149d147052519d618c8f6706aa0cac12e81190fc50a4e14980fd143d10b62b686e0852703f4596829322ce2c6214ac6b9052a1bbc3fa909f0fb61f0433a82890b6d0a4e36085f10b462c6459789ff15f2100c1d287e5085a1834147829294cb08741954295852a1f6c3d787c31a7a0a3c2db480d81fa2a045ad8b6d1612150e18c86c11efa0d9c87581630dc61a742aa863921da097425685b710a61502288c511189e03f45524511901a150c7be816301fa313c5478a9b0a2212bc532480d901a150a627d1470a8520367be816301fa20322a1c543167f03f452f45438a862c7607e8b2093ff18c478645438a8603f489d816313fd2996363813714c927fe58c8b110aae12c428f842f8d8e10ba406cb5916b635c459f4543a276058c890442f826e10ba29fc6571ef643a4068442f93fe15021a3c74f1c410656627842881fb0d1c07e8a9d032a0d1c07e8b1a868f03f41a38aa1085e06560ca90f4885f03f458e83479d6a3c2c406834701fa3df41b390eb02c610bc2aa86d10d7214fc2a187f48a7f2a4453b84b10a7d3c2e40680fd14a920361a38eb501fa3a4c0ca880c8fcb1b443f2480d86322bfc2908f0a85270a4c40643479d6a03f42a890d3068e1b345518a9114ee438e25890838be20e8c2909058868f03f475a855121a63a4c0ca8b1315fe12c418c8b1f065217c41d18119068d3ad687a8eb48a7f28045338a7708060e9429f842d0f221c943d5828f1c413ff601191029d6b03f475a8a548a872a442a18a669d6b3ad40b98fe70696442c8384fe7a1e21b92785cb131f0a2bca75ac0fd1d6a3c2c52a4fc1826e146c1de8dcc9e17153c18c812522113ad635e80fd22c20c6452a4e0580fe3ff26f0c67b0d952c163d58e7e93d71d943da419b8f561e920cac6bd06323a4c89d832706521b2c0c98123031e06541be83790dba0b4c126819b0d12088c31b8311004e02f41d990830899230e3fe8f70907b154486947e588063f021dbc54f21c505d628f8174852b168c33a828b052a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a66368869899fb165407c859699e71aec377418399e6061c0c18cfc99e733cc0c48de49a6f34dc66651959a6a061469f4d379a82061469b5193830e000a4fcc9f30be227e28c8c0d1003e08d28c7c14902b6057c60f518d8d7e2f428c5c02107614626103827ca30f0a3415d82e6a30b081c733518381720334252518187be34a28bdc01122f50d0618b8340a2ff073409f48dd82a6074446488dc99e301d40398cf09f4f3f6c45a4d3985823e9c69c4d5583ea0a246aa517d998e33041368cc4a2f700941d8517981e60df27d4c07505760a247d448e1866a23828bbc0f500d545d610082d7046940e609f813d017240e28b9c46b0c8d45c67d28252a2df18cc158516d820a04f28b5c2df047541860e5813e8d3b0d94830869ca2d3013411351658b520f142f1516388ee10528b0c6b30a0d45763168f72876b122c1d08673076a16d28adc3090bf20a7485d825b22b307048a9c0f103cd1c2638485c6a29f169c2f0514d8c9a188a83dd07b0c11452e0268d18a28f1b540ea835b0fed44f60de8176a277064c0bc51398eee1d0a89bc07d05ae0342745c28104fa08243104437821a3a2a077c0ef08da10dc04f801508293a6e32586909c97016c02b800d00320c2411382529bff192c3114bc18ef61d82438c86d1072220443881349213123c463490388021882449c6d50da2224a480c1691d3521c62ab887091c30ccc72548cb87b23b4a41cc909226e04d42aa883900ba016c02c8057002e00345e0913911c2398c6ff850d1196143c25686b3028a052c5fa84c5025e1dfc19386cb1c161ecc10689010bd230f44815139a26e04d402e805b00ae13ac0a58c58a26f0cd45e0c839019202dc02e805900ae1b2c2fc84a9226e372c60c83eb02aa0fd46df8d291782373289bc8390bf2032405b84a90bee240c00d800d19ea0ef41d98e6311c144d631983030d2134e61608d38900715544014e758c5639d2329c5f50ca5270604d89c08d37187434d512b820a3a0242bc54710ad04ce0288132889f1ae47c9411d85aa0472226c44f0db611323f6c2bf0e0a1bb43f651298d721bba76dc6b91db5448618082f101a10d0e08d83429ed3012c7b4812aa23b14a4367511ba25a1dfc3788e090ce5442e10c8326a21311cc370510581f60df21d7c04b075d440e18e8328a1f303e47f050f783c6437243cc6d506b61bba32ac65510f143d610c86e89fdf3fbc37250f3a1ba1b9238bc4b10236131438b818aa1e3437437186e506f243b61bb90e585aa399286ec36b06d20342850c2b7056a0bc4142509f8c461cdc2f34e2580f601e47124c4f984a323c6278cb491eb01e405a80bf11e9194e17b86530d2903a607480a0a12f078414e45b383c216ca849c46d0945422e0ee837ca11306f47d04deb834e068c0838deaa107012c0975059816e0324251505589760e62819ca771a562a42179c2b5056e0bcc1424f358c9e40cc3494e758c92188a716d09304f9389605a80bf21f9346603f8f349a27073c1a84d079a0e39d468c82911c59341e6838289052e344a683cd07051a3892819c2cf05aa188a7fec2cf04f93fd605c914c9fe3032c7fa4f8583f60a0a601cc0302aa051460f4f7d838a043409c4f65838e3e8279ac38900513c2e067827c9dfb0c0c15b480388c6200a777c47d0a193ad618182b106f63aa616c82849d432e345044e8f872a1052708c05903960444847813a9c1b13846f0c6b30651366e24c88d49ae311ec1e54d69828e377a0b8c171034206fc08b4d3d98f63a841ec8ea8989f0f5c64d4ba9870e2dc25c6ca4b04c62ada5c1c11f00512dc618d831d00512d5e27c86b4967f0b7c11e4b1d8912160a587c5210a462d82585c09b20a9294e2458eee939b152c7b949c78212042c35a406f8d7601ba4e0c551044123d60f6819e913f041c0d1489189120e7c28e8ed0909718bc36e436586c60d9240fc521103d1e46290879083df3cd40f7840d1e7d207e28d8b568f23146c5ac45159612145458843219b8623d460b40978642025a3b7c50920a2141239ac54b0db916c61138254812f025c2d88f2714bd025e07e80970b6214ac52f4713870e0f3224fc497093e383233ac5a30c11199612c8ef904a916c688680968a7f17b45d444ab896212bc5b8430b906e3e742fa830b06da1cd2185c8370ca23e742b4869506da0c2a214c543064d082e25884af161506462b28836812f025c0c8820b0643227c07e420b8632297a0ecc5a322c906460c880fd0a963dcc31b8319064207648a9834b1bc21b8a0eccf270a960c8418c84290b120764372800d069644da0ecc1d90b12082a214c00f025e43fa0c8c0fd20d6064218fc5f10cf106460c880fd0632227c52d419181fa0c840c881e10b620d2c1bc419183221ab44ff8319062a0c7c258854114b90c7e2d186d10d722a0c54c84af0d8e3ebc7f841918632293a0b1c63b2065025e07e854b2236025c0c8853f0852058c4918b2d03c212ac33a831f0d822ada255c6370e322ada0b1c429012e064429f81631f0a0e8c1a3820d064e29c20b1c4290322025c29f80fd0956078488d854b11fa058c3328675892e127c38981731ef603441b1837a8ccb18dc38c8a9a82c7025c0c8853f01fa10a447e84ab03c2446c2a58e0f02c6158c3328719216618da2dcc36720a512ae2558b1889eb18dc36e4429812e) (ReplayFast.packedGroup 6 0x40ec65d46f580ea07dc37a4f139e5a2f520a6c14d17a936461f28cd69a8f051c65d4d438c0a0a12690c5d51a9a0f2a680c05701e603422cdc149197515de302917c8a030af41618cc7200e33120b5c38f1c0101b67af8d9080d303941e983db00d2332c6698cd500da331c0b582eb835206b40d58cbb197a13f4690416b88b201dc7b08cc105d605ac66642eb9a3a16f42ea90a482d705ac44a8d0082d709241758cc319b20cc436f8cc880d33e9c65f8575036201dc1e98ccb07ba335c0368cc70082039422d805500d23d841248cc1198607cc15e86f50e060ef40b54205827632ea101c1f91982350c100cbb50026009c10282031a8e080410680bd01e203d40798cc7055e0804662828919a6334465f8577004e2ed41e485010b36266a6a3cce3079202f40314d4583f2090411b475d89ce336407882df0ba609246a344e78eba139c663475d84a235f2273c0f109ce3c4c03182eb19a1139e0788d571996139c01f8cc10702330c124806a87030e042e2875d0e5222d2275cd45198d139e27284e7201232ea273c4eb09ce33546a28471198e3f44668500981e206fc09d80111e26018c66882eb04a2331a273c4e509ce13ac6698cd50b123cca7f9c0b31e393f461ee8cd705d635f27d3c3df07a62f540598cca85d70bac1ef8bd49e3b0f5c665439588ee0e52680c3d319952f6603a8bd88fe70f7466b83df1ec22f523e8c0e3036200120bfc17f198a2f3c39587530fa219020bfc47b039e015c6ea834d01e232fc0d6817f19751f4630286071eba333a002c66d0b820af43e7807500e600146628cbd1eb208b41a682d9050e1cac14087530c0a19023e7c2bd00a61fcc3828fd703e207dc3ce8287198a19046808e670c0a0d24753443188ea017433685c1057a375466281f7179e3d6439582890ea633043208605082e10c466583f11df22f52396c3f717a91b260a58cba886f07440d681ab197632f4699843685d70b0433780e70492093c6618cc10b8a1c8445a42cd839604fc09c84fd0022334c1ed83e319a23c4c5ea426b83ee09ac44c8ccc84d707dc1658f1d19820a2411685bd120a333c303826b1fa21cf41668cd11e2a0094818872d197d0b3633782ea8377336407a8e0108de3c54272850309fe16f466a8cd308d61f3c66482cd037619143e8879b0abe15cc25484a30d921d3458747cf99b2072c07a846f00b2375466282c71c02140c66a846b1e2a16f43e78cd70266034416e82d31986178466381f70b4e10741168ccf0e56181c3a98f0e8f9f33640e580f508de01646ea8cc5058e38042818cd508d63c542de85d502ae17346618cc11b6e333c30386411f4e1f3a335c1330cd619b46688cc705a61f521c0c5c5070211a41df4fc7a01214327dbc0d10caa417423886929eff3dfc64783df1da13dfe1e983d919592b6e3688ada9b1f01240954d878c660bfc8e94ce389ee1ad2280c5011f350bae07382ea98833dfc11d48df91be31040a58d8691bf058446f4cdf99be0a441448ce299bf337c1468d8e9eff35e412d4f498bba397a56dc6d30daa2b6a74fc15b029635fa703ce071ab5109674f8d65084a334274fc4270842333a6ccc015079534de02080628c870b1c32148dd8c92453a468c355038e0d3a0bbc9c903aa24c2089c11302ed232646488dd11a1342e1ef83d3192531961f48ee0989316940b48f7e988f04942a790fe97c312342c14bdd8962046c262429b80f201f47a4418b8536062a494c6bb1fe61e0436987ea810f22940438060911b01fc03e888c923f1ac42ef491580f201f47e348ff8bd20f946854759818602fc29585270ae1118647f8d3684cf2f841338bdd05122f8a133c28d05223122132c0b51e5905b606080bf00c20dc2099c915123d040e6cc8c108113314c3038c64810b06cc081838508c213ac29d87e71d3e1d647db876702de05b4202826504ce02140448132922b311c7ce85e90d9624a448a4c47818202fc2f486cb110622946238370914b01f403d88a4988f17a4365891506ce018480b892897c32f84623829718cd38262d391ae925317c4494491f923e38242f68914923f382448f51dd829230ea8edc6331ee5476631a8f0ca3af0ad48eac0ed013d474e10c82b0876b17c41da51d18bce0eec31051cf902e34928e6c40f0c41472e2f385faa39311f480e51c7a02e0182777ceef0dc147162f385fe9f5f07842cb41879f5e16d2047c187011d470e11e8252a38315b482e51bf8272008c11e46918cae1a42355c6ab00b201742844d3981ce34e28dec6030bc109ee31785a70c4509d613a827b044543b62a6915ca1af0d9c86b86e50dc643b487d51bb85fa0ada5d9c6bf176546e68d985e6a36f0b747d1823504060c9a8dac4fb077546ce16e8886872b0e5420e51b186ce0dda8d7c6590bbd3fb60098feca35b010c05250e588fe43928d5c6590dc146a62b786e49a27072468951a78cb217828d2c3fb178234aa0b1c5ef02c50146027805100aa306238dc1b303563032107c0df057607d4017828905ce1c6c10751a38db6068a074c6db056500ee01d80e8a34340342a385250096136a7fcc4b31ff139d62d38e74a33f153c2704d0d893234328cec6490df1459603e82db21f135be70d81531add08c611891650051466e73387ff044d466616e8234a17f42fc333519785b60a126f2c46f079d)) (q (ReplayFast.packedGroup 6 0x5c0d4800701a2034c0558cc300a6043465e8073021e002c2728f6319aa06dc29d87030f36158206ecfa71bf102c600e80170352001c06880d3058a33240558cc300a6043465e80730222043c00580ff004a008c5da86df0d6a33540db8619199e118c748853b0e061c1c39d8fb90f361c2c0b78561067213940588285198a2f642de866706e219a47bd82ed198d02c630285a7081635f41c28ccc800f02ac66180dd0162331422b8053021a32f4039800b000e333423d847508fa33546678cd9036e14ec30387070e160c3a003c00719a200441a6400781ba02c46628457017a0b1466480ab1986043465e800b003a11bc0038471199a336466a85c5036e2f6206ec2c5199202ac08681a901c20b1c66880e317aa037c06e8cc7197e0dcc7ec8d2119a5038e65e80e119a211b4667847119aa14ec2378cd9016632fc0cf80e3198e074c45b85e483a702cc65f8cc301c233442378ccd0b8a074c4bd40b1821a32f405881b70356335465f847b08e2453c66640b1802202c423a846d199a33441a6c0bd081102c60868cbd00e6002c22b80ab1986014c3818fb90e0e1c2c05880bd01fe00440118ccf069a0a1419c816f19aa11ec2388ccd19a210261ef8f12869b333c66c845700e6002c02987070e161c143ce8605061e14ec66a847b08e2333466885c5070a19042458406861f115c0128011081610241c1841f0762332a058c45701fe008c23e847f08f2333466a8ccf0a7605bc1c280b08593140c6be42c7802e00740d480d301c203442398cd0858b02ac85242c1821e0434012846b08be11a466a8cd1199a3d8c70040ab8222043c0118bb5047a02ac66681f58bb61ad2055c111021e008c11e8235021a32f400580aa8163102c056c3391a8502ae5da802f015a02ac5ea40ad99b211a402a83b900e602cc4508249197e331c66b81ab01c61c1437685c281572ed435a85cf1b21002e0118bb50572002c0558cd9047a02c465d810f022200ba055c2c1198e18e4056800b0572008c0d4823d046a228412380aa8163052c0fa40ad80160ae400e8023035208f411a8de90baa336466b82c1198e1f54122872d19a102ae66b8bd5058e0fdc66840a98b0a1b72017c5d90d69002e15c80250022005c00e80230352330c16582c9057a0b0c66c8cc9198e33142808cd100160b146808cbf17aa02a488080ab04fe23ac333802f176a09bc18740ab99860b2466482cb19b202ac36f8cd48157330c1618cc50596336430e8ccf0c0a0b2466480a9069a32f419c82bd198e00740058017058a32fc2808cd1016202b407f80250aea14ec0b787150e161e7c205855b070a139486f8ccc8153330c15e8cc70352007415c800b0592332400b80d1058633140118e6706020dc2017c1111a8d002e66182cb19b211e4667847d199a0e1423f8cd5002e140466882c3198a0af466382c9199202c405680ab01520ae407f80230cbe09fc142829f06720d346608cbd03e614ec0b7870f0e2a002c3cf802f0aba2f542ba87ec8a030b2c66c81a908e6140230cc6190839019e23e81a905aa3404007813300ce335a7e1c3db199922de07d88b69e1f0b547f04d21816622a60b08bd49143094412285e481cb06a415c82c11a02331a070c0e101ca3fca3f6c0b3197d07d60fa8bd483533c3c5ea80b3197e05240d48cba88cf119c3f68ccc835306a466181cb22f91fb6235846319b2333c1c78d82838b1a1425441bb840e0a120d4c1a9197e02cc0df8fd083533f0c0d481d102b62f5412482450292335c6638cbb01c6072c0e281cd19920dd465e8cd500e606ec668845d0aea19c43f688a91142166436d869683773f0c0ad8bd5029232ec1228cc70492335c05c90191e5a00546908cd90cda3c740dd8ccc9a433f0c0ad8bd504924064665815f19a6052465d901f1a42333280fc5dd09fe379280ec0cd017212a2804c0e301be3fce65f80b317a9170e16085c29f873f0c7878bd49fa3402465d4fc3817201aa7ddc15f197d3c3e0ad8cbf037e1b226eac46908d611946668cd5236a333a2e1c66d05d910c602e813301a2375415c82dd05a633146618cc703ee170c11680df0e561d4c1fb8f0f19a2181c2188cce9afb11f41e843e5839604ea163c133058e331415c87d5199a35f41f28bd49afb09148ba42c785760b1c6638cd901f611cc7ff475d83ea32ea273c0f720390c3e1ef8ccc85d3056c65f42bf85be11f4333426987ba335a0fac0b3029232fa059c0b3199607d47e18ccc82cb059466041f59fa207d480f8cc683eb03c43ae8cd702663f447f991c919b202cc336826903ea35f2134ccd7199611bc81841f59fa2090466084e719920afc0df80f100ae44dc662830f051207d465e82e91f7609a28e4c2df23913fce7f98cba9e2b474c78a4ff39fa2139c1998cc89f871d74690c3d719ad1d766908ccd1fe61d746644d2181e23f0c66182491a42474e00a8062a35f0054796517d866233223aec75d214b0cc46614ff39fa2139e07884e700c6092466b90a51fe633328a7cfa719a1139e02084e70492453c66b44e780260b7411b917d19ae17542e98ccd09ce33628bec041229f332c85283d71999429602b80f1038204cc16e80d108de3344059903b87d2332a818c3e919a140260a58bd4a00f005486f4fc384563f422e1c1330b8617046668fc319b13f460788cc3066a) (ReplayFast.packedGroup 6 0x330c10180b3197e015466481af0156334422f8068815700248bb40698016335c33682e30c7200246688695108a210469c40558012466201bc00b19ae04cc07280b3197e00dc66a81b100d233240558cc7201219b402a8e8c815700dc66a80b3197e06c4235800b19ae04cc0728057035203cc8018cc5179e2f64393872b01c21e6c3a98cd10c8a45cc33486070952333c2b980d502d501a6235800b19ae04cc0598cbf03521f4466382d31a0100de0058cd7026603940598cbf035200dc05781af0356332465e866b02fd00de0058cd70266039401b8cc7201219b40ab805580a6002c66b813300ae001439f873b1fb61c4411688b5199e07c4660838f007e00a201bc00b19ae04cc0d480aa8013002c66b8133035200dc6638245198601540708cd100d200243ea4069806e331c1228cc30352002c66b813300d202ae0048d0080d3333401b8cc7049633041228cc30352002c66b813300ae01540708cd101c633642e088b50e561d7c002846d08e2333c66a8e950fce13941024055806e331c1228cc30016335c02b80690a020b2c6688cd900ce0152034c00b19ae04cc0d48037198e015c0348cd901c6019c02a8cd080d3002c66b8133035200dc66380691a02115c1228cc300a6092c66080b3197e170445a8fdb01561c040d88cd508e20bac23d8cd11f86334a055ccd71986170431c807702ba333c23a85e480d300dc66382451986002c66b80b3197e0ae416a82d3059e33646648cc50b8206bc5ec8dd5029900de0e98cd101ea3be40058cd701563364336813300ae074c66880f50352092423780d10572402417180b3198209ac661913705ba08cc1ba8cc5055e01a403a8289006e213c7eb863d143509ae0058cd70cda0ae480480b3197e17040f9822d1eb23f6c144873f198a3a3416c8cc88157002c66b813300ae074c66880f50352092423780d105c60b7c12a81d3015509260e98cd1199a002c66b8241a0323c720e9c0b3197e166c059800b19ae074c02a4157a0120bb202ac3dd1999002e3ae85e90482139402a8cd102ae002c6608cd904d6334c27f9177203233341248ccb0702330a135c0b31f7501a60598cbf03623354175814c80ab09040598cbf000a06a45da8055036206bc0d58cd5199232f42818ccd00d2333c23b8437082a3e841a5886480ab01542754241800a06a409d40558166015466681d3997e00140d4813b09fe05360af8cd280ab02cc65f8069199e00141e98ccb00ae010468c845b00aa03840d48bb507b6334c7b0813b198213e47d48207198904462e885fa816303e43408473204d002e0e98cd70906002c6fc80f505d22f52005ccc70d0211cc0d4800b01620534068807d198a090466185d30221053602b805902990906669868104822f3c2de811084830af48048fdb0e7e0b9c1448cc102ae22a20b7c3871b05002e34084730952129466381a90b0e164c66a8cbf08ce06c41358cc3048216f4160800b0cce05bc06842c180ae01647e8426b998e40240d4805b05be174c4269137048615dc3334241a01206a437a815b198a2f5403e82db00ae03420e9ccd70d0211cc07d88b717aa12a40b08cd30b260ba20dac4a50a9212a20b7ce870a5617ea088cf270bf504365ea86c9000a06a409c40ff8c5e0ada071c0fb1e1d03762c38570800f0dcc4644005800e2f540598cbf000a166a003c6c9000b001c0028cd901630b7c661800b85c245f2002c007000a331c1688cc300130b4c8be40058222043c0118bb5000a330c0048ccd001607d411c400b801233340028cc3000e033c0128233079500260868cbd000e001466182dd19920b5c662833b01624024039800b00122f5402784690e061d441b04009821a32f4003800519860b7466482d7198a0cec0878357016640241718d55198209041ba89b8800b40240588007019e043465e8073001600940028cd508d600245ea80dd199a41048048bd9198a0b648be40dda01217146918cc10fe602ae80a8cd0801302c4029810d197a01cc00587010eb61c1439481a9015633342e2889900120efc272813e8157001c0678111021e00940d48bb50fe23aac66b84ff07f2334a002c025000a117c2348cd101fe3332002c053201202c4003810d197a01cc088810f00160094382872922fa402406780bb05b200146628cd703ee09ac44c8bd501563332058c007019e02ec0868cbd0222043c0128017003a02bc0db81ab036a335465f8cc91c8e02cc66c8bd5015633341f18cd3015b13f48bf40ab83522ed4218850319ae3d2c1e84007821a32f4012800701ba333405581b7205a3352055c01d002e06a400380d1015a32fc6fc80b119b2139c663866f08be034c1628cc90156330c0868cbd00e6038c3e740ad8162336416080ac81ff140c70040e381ba33340038025208102b60868cbd0356001c06e8ccd004a41040558cc30016007400b81a9000e034406980ad199e04440878025176a2f64662841d0c3e1ad206ec0ad199e02c466c801d002e06a400380d101a602ac6618053021a32f4039800b004a171423480dd197e06ac382879d083a181432340ad8162336400e80170352001c06880d3058a33240558cc300a6043465e8073001603fc011846501c633342e280dd197e06ac3818705059a2f647dc879d19aa33140b780ad0c8d038e0038025079202c466c8465003a))) (q (q (ReplayFast.packedGroup 6 0x13e45508561156a12342ec85790f4a1e1c06a8a8b0b863dc2275c6ef091e1e8c8ab8cf8876f2adc35e8a97076e25442a885cf0a021e1427c8aa101aa42b454543b78c7a291c27c8aa101aa2a2c54b855712021e3c3d185231f2d03562ec80d5156d0546183908a81ab15dc2758951076e1b3453e80d50c322aa206ac4f91542158455a848f0d7a154429d87610f460ffc2c181511ee6173c06a8f99066d14ee27c8aa1102e2aa21dbc4eb12a2158455a84f9154229b42468ab70aee14ec3708639152e08b43ed87dd0ef61d8c1db8d2b0c820fea1dbc39b073e0eda29dca6d156e15dc27c8aa10ac22ad424684eb12a221f443f85550ada15e43d386f1045a19e431c82e30dc6422c86e44eb89d644442e344eb830213e45508561156a21f443f84eb1f2a0d9c87586e3235215542b6863922422a5c1bd81d10afa1e8c3d3877b0de22f7453e853b14da08b42bb8ab68c830ee48678a7c8b8f171c32045778ac215dc55a464189f22a840ea85611f0e2ad231ec87d10fe435a30fc4890c1118762ab8a968c330e6c1d183b7876e29f2305c1fb232d14ee27c84eb0d7e15348ec853a8c13380c1d08b248bb313e42918aa08b9f13e479484ea8b8f14043d144f989f226ca280d129155113e627c8501152e173c5548561156a2abc2f786c30966139455b84f90aaa04dc28d85c709de14ac3c2881514f9173e7058ab68b8f2abc27c8a8b0b8e345c7e0453f8a7e408a2e3d17f09f1170e2598a968b83152c64186b68b7f18d45d945b98a963e021a1c6bb068515de2f789b31c162aba2bac54b1f5d14ee4a8835d0b7d13e62b08ab50aee13e42a3854b0a921634536857509162a5c4a88a7d025a046c6b58d650a7634ec52d90871a5a04dc54590530b72071c0bd44f98aee158455a887d10fe2adc29586e51fde1b842948a7d0c722a2c2e184f9223629b4149836b14b513e62bb8ab70a522a2c37086390a5629f427c85990dca21f443f85c08b8715dc55b852b14fa14a454586e10c721b9443e887f0906166427c85c1a1ee296a2dfcf29140913e62b08ab506c22abc36183bd0bde2aa42d083a309f21eb42da459b88e6019a2bbcf27156d15d62a491148ac32adc85489b28ab71ae42f685a11e86380a29fc74f0b69140e2a490b48a03159454544f98b4217b42e3415d82ba3b82275ca0506b20d7452380fd12a1139e67e84a50b29071623981c488ff196437c86290c5e1cda23ac54d09b5020626b8080806700cc66f8ce088db448c2cb446b8a1204143b7446786ce196437144639e4e3fdc372444384a610de16e823c886314ac367440b83d22322145c403051618221abc3570dc910263168f0c835f1b8c311835f035d0efe1d183a1166d0eae01e80e4870b19fc36e4381a1ba46a432a43618ad2198c370435786f20ddc87286e2869b24dc1ac895686770d741ad8a12867301745d443378d7622fa173cc8d0846322a164c25f1b810a5e16482e713b50206025908d076500ce0408cdf1b1a0a5c6d0402b805600cc01a8c4a861f352c1e442eb8026008c09542e985ba3ab2173c39f1d790b5e091811f0fc90b36025903c85930e8c75e42c7883a1132162d0110dc90b062368414857b098c88942bb8216423a148c60b1f7a0cfa135c62f1ee5062e1ad818a829b041c0a6426981d60976021809e8497352c1e642499b722e946dc853e848b009c13e828305b635ea120c443202508de0118011044508b62468672840b153486942038c623bfa100c6330436431a0fbc64b0dc507c617b869083a718cc1818696837b193c6a841b1875634c20d7c25d067d06ae2d483c50bbd06a631a82b6832b009400a812882ff28ec518848d144100fe01f8d1b1a120a2468a416b82d634b40aa8c1c82d705140a58c0082cb05946c4814b188505960ad8149184105767bf83eb193505662d385fa82af16b48a0414d837a05e2086c07105760a347eb4109880606547fc40f581f63c8a072d18f11bd038617d837c81ab18b431a80fc816706f471687ff020e4352057c635161502ae193832d0212010c0ce809f0a9a04aa034cc03029e05840ac406785c239a202ac1072275014e29d8b3a807f00fc73b82911c5d00fe14b828d1c4d00de7ae844c801718b437c4009894a06d47944005821a0924002800b19ae00dc66c800901ea334423e8055079500160058cd7006e33640338cc7001203d4668813300ae00142de85dd19860af4029873f1fb608b40f881f3198200fc0148055870e40ea029c03719b2019c663800b19ae177466182bd001203d4668867102ad002601b8cd900ce331c23e80090016335c09980b3197e015c0d480d105720b7c16d82e11986331466481f700a616f41168fdb0e7e1ccc0b24053816632fc01b8cd905c233240d782db198a01d40338cc70016335c16f8cc300a60ae4804800900aa33443388e8d0e761bf422c845d066e333c66a8cbb071e0b2201bc0090016335c01b85bd0b8216fc6618ccd015633046a280bb00d102ae0058cd7006e16fc66685c1198616f400480ab0176080411b40ab8016335c00480370b7a16fc66685c1198601a60318d4d1b31015607a8f14806f0154668800b19ae00dc1208ccc80ab00dc666800b04d100de004800b19ae00dc05e846f19a234dc81d40378016335c09981a9006e330c02a8cc701e63ffa02ac009006e) (ReplayFast.packedGroup 6 0x17a4063833b0906032405b891311b612a428e829d102a07446924aaf8c5a23962a487188677031c02d8057155e2adc2a388e5108e3f3c12c8253104217a41068881113a1ffc1948913112e0cec35986d509c22bf61cd8f4491cb2abc55b8afd0a4a239257ecaaf11e22bf426b81371477017402c805719ea0c8451d8dca95fb23c4557805715fa017402c81371b9a307c1ef8dd895fb143c28d88e511e12ade55b8aaf118b20e402c805702d6123c24489270f8a231255bc839155e031c06280b7108e220409281e7053a231c247892692f7031405b805900ae21c409281e712f52ad60638017001a2ada557cab5018e005c0068aaf156f3f3c0954ab5956a016402b853700d12ad602e8057156a23a40ae4ab5818e3f3c55a880911d2210a55ac0c700ba0164194837d0d663f1c2994aaf80ba015c554c8e9154314dc0ae484380ba015c4218d5f1ab60f6460041eb866207aa54bce13229208b2455c8ab06551f2e09287cb0d66467a545c1250f961acc26e4225801a00641128a05044529f602e805911e529b63188718844b003400c8224868712c41a14a5b82560caa48ec3d91c2d23360cc842a907742a4413482f8d7a41ac48e8203106a146c41788cd00b2006c00683b110760e846e288cd12ad2276063805b00ae0bec44e4a4780b20f641ef815512ae135c47c8d2c94770fac60c495780ba016402b88a70b260c8229fc3a30b4214fa48ec0c7016e016c18485f90cc90d3e18c834e921f154c36e48d9824a467a455c6b309c121fe092887e914717ac48e41a9813606a244ec21904a5226e2d08fac90cf0c641624851824a37848cf428d80ba016c02c828c905714ac7318870901f005c00689cd02550a364708db483d7016c02c805718aa0cd460a40c790ce20ac06280b700b2015c45188d9018e03940f28125113a23a429083a31b8a052c64740c7921e236444d8957016e031c10c831310a2228c36080c900ba015c00d800d011a07ac45383a3113a0494407809d115628340a58c3b186e2f6c1e9828d118e30d42548d1f0c5a2002506c05d00b2015c456cc0d07b23602455c1d5107214ac45648a780b2015c442ce9f182e11560a48c3883d7006c48788d9011a143c44d89571156228c2f8821910a2031405b8fd903ca1d140f58125089a115444e84010c5a229c04b888520c5236606380c500b2015c03487ff0b0223642c483710dc9243e4ab80c7016e016c02b825306261e7c4ab80b7018e0c4c44d8635121d226e45189571156032405b805d00b2015c00d800d113612941d883a1091641bc190490f9796243a502c6330e312216131888493b7016c02c89b386660cc46cf47638ec6394a4bdc53501c9255e45686cb0bf220aa4a8c63b0ce524de2d085eb0b69247e1b3910721ad23ae36d88b6919727cc2f689f48cdf19bc65888cb1dc5237e02680908bc71ac435985e322a2247a45fc243239522de310862705b64622454c2d90d2122862f481d313f119be5f9866f193d226605690610dc921fe2a784e290fb02f4050485b9d8a3b043038e7a903704e440d484f8e2214221c0c38121ba1b8a426c1cf0dc121165d185f11755210603d9000901703c41be47f3970234ac5ae43d787ae31923f6cf1f1c620df23f3ced51dca0f4c77547dd88ee3a3a3e8c403218501d635c86bb16cd01c603a807100ee3442377c4b315f90b2635786ee84bf097c1648ce9084e374a22fc45b08be116476f47cf8dca165c2cd85948f5b0e848aa471b86b625520d6c71b184e06b460547a58b0e12823cfc21906590d2e03e8e4080e701cc7a64113838e0d2c089479d96660e8c5a3479b8d1a03ec824847300111e3e7118d05051a38aa1a7c367069d1e1e76c8e850c0e3b3a3b1c3351b791d7e1ae8a0c8ebb072c0df83791fe11d6e37190e50dc91d4e7b2819e8ea31ad4194810b00d91cfe07d84a88e670ddc87b837c8e5b1acc25b84b90a861f2a395c3a50f924192394c6b10bc111462288d2f08950a2e259816905150fee2898f6b17820fea28bc5ed0b42380a276c5170966155c2764727874611a238bc1d50a3e1c5a38ac5230a4229da388c3870cfe0f2a387c6590df11c2e0e091a88e0f003c8c547058aca1b9479d870383820b12380c4b512351bd64aa811b15011bbe08b87e4831333cc3d186bb073e122428e83370b06062440546c989321a5a354c2471f9a0aba353d17b09c11a4635686b3037519fe2b68dfc8ce3043c1f242078d621acc1038fcd232e1782321c94b06b62902084c5570912042223fc5a708fd166e07c859a876f10241db446588ca190a337c3dd1a1519b606c91868cd7229486b464f83863ac2125c6a90495071607d81c4857f177415f45b78a9a16da323c6311a1919162d391a68c830c0c8b7463d8c5637fa30ec6331df909a62a4885a831f065c134414d831e053230cc62b233917660388cf08b9f12d48d045c78c663ad2234c6bb0d4d0bce31982f2852b1b4414a42e588d20b922e1c0111ed915de3158f3487230e1c1c884e087c701247c8415d82ba3dfc1f183db07aa32320aec15d0aee0fbc1f38c988aef3b1c1fa8c8882bb0574764424b8d62092a2b0c2dd047514ee41b82e91f39035606a8a5a8a0327ac77844f98c662eca1dbd1d901f9035643e887f01aa435c7cc40d5876e29b428080d5151613e430e8aa08a03)) (q (ReplayFast.packedGroup 6 0x20e600190f28cd7000c3354231800608c241ac00322c920ce0019190905f000c890482b80064372413c00321ed208600190f88d3b000c34e46558006195240cc0031a310d9600183648617000c185480f80062dc2149c0030525127e001849e9013000c85945438006150a3eec0031b4d1f4600188188f43000c732470d80061c320efc00303bd1bee00186fa8f07000c68146ff800639ca36bc0031ef5034600180d08053000c01446ab80063bda31ec0031df5184e1268692812f152c5e6890d012d16be18c836f1a261b922c8c2d903ed162e1dd85e68b030c5c2d18263052113a600180cd23062152273c00306c243ca272c6351ee513163d187db152d10a6358831b03ee399c31e441d850a465c16c86e286a71b04101433d8b4e427a19dc55122b90b9e0b48bdd0dae0d02146c63501360ad2097c2d91d1604bc8c2405da09a017431e422d8b46100c25883a50fa2239c234877f067a4252112c00306ae0dac87891212115060610c82fb065a096c7df837c8283376c6b681411c3104d601187a0825f3a3c3ee90468253000c87883070e6504563a784c481931b8c3098352818f000c2d740c5800610a205bd0650e9e239a02ec5ad22c5016e3158e9a80b344cc1164057a112069a016c3a908e9006e0fd919a8033000c0918b82802f30e40a9814917f6411460b400d85ce2f92001c00d00b6017406381150d7a000c00c8017065a3c9c193852b0d6238a455a86cb0a96078435b801b1c16179c36f879b0b31006e00c81150006031c00b8f270a560cb4474800d1c5207841468115002e000c19680191e4e14ac55a86cb101e1a2406480b70b0e015c25240178032045400b800d1e4e14ac0978581001a006408a80170a5604bc063801b03c2164c40483b31085006608a801900060c9c36581350aaa1b8445c8a7d1e4e0cb429781250f05006608a86cb022a032405b801b002e003441385f9095221c4731812f0766139a001c11509ca000c83588351e4e14ac47484e88007162c272833b022a017402c8017001a20e409a85550d5617a409488e90b22143453e84ad0652046409588211476000c00c88b1018a13140a4802c818b04544698e0b106500b619d820d0efe1dec3d987a30b762c7445d4019818e162c00b84e50252003408a81350aaa1aac474859114fa0ca409588210d7a0324062801b003215448ec915d04461074126844d005a0df2001c225002e13942c58129001a031c08a81350aaa1aac2c88a7d065204ac2de85fd049a0df40cc87190006015e47186e08007031c2c58115002e1394094800d026a155435588e90b2229f4194812b0b7a08942fe824d06fa066438c8197113a208451d8181116218dc30286e121d61bfc0a5805718ea31a40018be4844b005c272858b025200340638115026a15542c88a7d065204ac00c90a9044623341124821822a032405b84a9107a4162094c6ab1072045406280b700b2015c73188c1025220d40f385f9024a23bc40ac48f02d51aae36581148b171394436811520d6398c0068017025e23a406480b7107612a427344e5822a3c9c2c584e5022a031405b852b118220543ff81250d55205627281150a56162c46080c5016e1e0c092854f10a20ca438c8f5b1b6206923c1c0c5016e1aae0f381288b17139408a882b1e4d13962c584e50b2341c408a458b822a20bc08a88e909d21af406480b7001a00641118009051a28ec0638017001a07840958145108513a608a80c70d963c9c126837d156a164c273c843028a28ea271c3d91cb1058e2d28162867741f408a432f9846056c6c5418b99ee069a094c05900ae03942c084d70519045609480c700b2015c0c58881065e049408a853303c20392197c18b0252031c02c805700d216040f08534851b229c02e8057118e28ec1e983eb23b9062e4408129018e062c46d811503c223a445383a31225045608a80c7108e0c24064805d00ae1cfc554418b8252045406388470612032438e81250e7e2312094c115018e211c18480c900b2015c00b800d02522204493818b051a04ac072852510721cfc484428d8252005c0068881031604ac25a80c5016e017402c8fc703cd062e05b805900ae0ca40348581204a29f2094c0c7022a003400b818b025216041b9805900ae01a405b90250dc9062e08a80c7108e0c2402e805b00b2062c1968329049a37c449388f11226160409b88a306e6276c6de41eb82960524622418b802e00340958847018e045417d805d00b60164431882111e20d7409b897b0a36151c38c818b06e607ac14683311b3a291c6cb428d83d601641468a471b7507ae02d805900ae07ac607418b818e1b1c09b8115108e0c2406480b700ba016c02c805701ca135c4ab8a3b141a12942c3815b155e05946078c19175e2eb4491891309d20cbc3c141158676031c08a818b1f9e230429b418b867604540c580c5016e164c0f3418b86fa031a08ac8470316045419d80c7019202dc7e788710952416435591d91c95062e08a805900ae005c006812900d1045619d80c700b2015c40a837d0b26045455a8068822b0cec40a80c7108e0df42c9858b0d823c6488b85912026074444e8fcf00ae016c12980c9018a006447c84e709c6136c5578119064a045475388931226208447e88970d72062a40ac33b102a23064608bcb20b1205641c8847222e) (q (ReplayFast.packedGroup 6 0x1acc5da45458c621512388c36711611ab63888712840f1ab4103464f8a9e2a2a1a4c0f90c9d06361a488a8821b1b440c6408581b2043203bc07701091a76452869c82c71b0c0b14939809638a23afc93906b61d7a49cc95906b224e24afd16d220604f249fc93f06ba0d644af493f94220d6c49f4485a1ea0bec3cf8219090a1aa40418e28890b43d417d910b04321b04632848481071e7c09390f505f633540418cd91f9a2eba274ca1506b22aea147c12509d20a3a4b3c9671579337e31a809523751aa6021803d0d52094a66cc2fb0f3e08645e1812701061aa47da809e999b1ac4666880e99af18d410c879f22160c6c66c8e2901320adc66b82b499b30a340d48cd785de0a1266ac219205e3f340414cd38dc6213642683708107442c10c82531f4a3cb404180bb0d2133460c7837c975f08645d78082890b096c10384850105333e331886c97b70c2414e86fb21751b662fa81e701e203e436c82588df7194441b83690df61a5255ac29d0bea194442b91c10f2d299636082cd14ca40f22d5c5ab17b514ee41b86510bea14ec55a4b1d8fca2c72666c3c50bcd332e3608339101929f64528a7c8b6f1acc2db8bb49993311c61b83a910a11cb662381250e59331e54b85430659331618c86c1207a0b3410e881c998715245b84cc1878a309a5dac31b152e06c440746ef8dde2bea381c7030dc91c0625c86c1064e0ca435a821d0e0112e635984b9096e0312497cbb5125e0d744c84cbf85f6096a65ec6e3141f15b4415489f83c2152c44f85b293f727ec1ac8a3c92bb178c194493d927a25741ae8a0e927b0d641ad893c98cb18d4632488b8dc20d5c1be8663060e22c2420c313145d06960d2888b108132ee31b871899572e0c64dc2a71955320e09e916d0972373a632c6c104320bec87a910b040e0ac262ac94f06ba280a624c1d50b05310623891088d4b414c3528f2497231acc4438728839b1abc3588117039a072c3724b7f8ade1b822f1c6ad0bc528be620825892ff25fc5178b9316fe31245c84c45a382311232ad1a90caa1b8a622c34b017207744044a1b8dbe1a5250cca1912d925be4b7835d14350d3e3748319069d310e184825b04b235e416e83769877073c1bc4a5b804e009400a822314b530e608981c7026304c41944ac186b22b0261bcc15043a08546064c358eba0de40e7850c984f1acc18e876e982b0c9c1968123101d303640780190651301e1938329180708dc6c7438186360e02600d12f0c792f660458bd897f705347b34bf38c6a2f2a488c56708d9239e35f88e691ff23fc4888c8907d232625f4c80f17b72a5c1944a1986ba28625ecc11b0009287650e8359158d2f560968004979f414c2b2826910552f063478d950bc92ed61ad835912552ebe7d2825a8ccb02ec119866491ab23548d14bad8cbe10525d4c9c702552e0e0228049034d2e061c390e096e315942cc4b5d94060d641ae8a4501fa253a37fc3790b2e1bfc2ce4b4789a61b720e9d13503a6166c7e94495893a12540684ac59eee271a561ca1906b22b0a505ca1b06b22b121a6c34d06b60d745054b3b804e2cde00a8222966712d42864b259d16189258ec6ab0d69237673a864911ba44d439b498f93420d644c746d98d2a00bc36c8696952f049c54b4b0b892e0342380c1210fc9173e2e783b10e012ade814829c956b17842f285a920692aa6083817c8f9f15943e74a97824200a223ec47d00cd29f63ff8319064e085410e90f50d820aec53e880d05ae169c09089da94fb0aec35a4a478976203251dc1e3141b0c1c1be49db86320c9c10e8f670ffe25ee083812a92af1aac016472d8e5a13723cbc3090f2e1a543188f04924f19243cb46c98c621b22236c4b50a8e11b2491c5250e0111b6806852508d9247e31889068b8307847fd85c10ae9244e2a4885e8cbb196c32e80d0868b0c5c13183448fe3352c3f8490989aa2322097c64b0c5604bc0fb48fd906e238c7ce48f98ae20b122a2c30d1f15017632586bf096a07dc370918500b90d1620184b302d20d142a248f1809a1aaa1a7c34f1ecd04be097805c91df0c1c17a80d091d342fc37148e7896a20323e7c7cf0dc11c96131872491c7073c87783709157138445584b9096e087c10b802891b70bbc17e80d091a716648c182c4919f052c0a28c06919b06fc09f41e5817a03340f2400380061b8a463c56d01a123161b9875a9183031c31448bb84be052c006c00d0843233c210842717d122e60e48fa0916305b441548a79eca3e842b586e480af015c0d248a3996a052c6ef489d9eca46a47d0489786c204a2438c40d0e7d208e3708fef10e20b120cdc19b1045224e0e5850c9103095c6fa825489d304946f04445817e032c06681c7038213a44238445234521c6066866687030bac195434f82f2245c11b881c869747041c040b386ce379c1a78319236243ec88582f501650c2e41b856b0615000e001834a9083000c420486d800643c2164c0030591218e001891e8f9f000c3e743e380060f8a396c0030e591d6e001875a8ea3000c3a8473380061cca2cdc0030b35170600185c086af000c1ab48558006435a15dc0030575211e00188548fcb000c3f2480d8006203216bc00305ad06f600181bc8703000c1c0474180061d02036c00300d9210e001914a81c7000c07140678006019a41dc0031f6d) (ReplayFast.packedGroup 6 0x1b041b0882704d20df43cd81ad835a0a5c2024671865a38a400a8f270a5e0c9c35886b307061b0468a83e5a3660d8480240358bd20e0c3608be51e4e143c297803506fa0ddc0f185930b1e162c10b821f07ca172c5d487ff0652465c33889131eae111c6679115117622cc45e8d051021162e3608c070d661ac418c832517d50f9601a8f270a5e0df42c486e0853f052c19040359e4e34541c18be5006a0dcc14f8237180e0f9419288c8853f0dcc2e5821f0b160c9414f458b8d822ea419440359fd23c9c297803506f203dc2c9858f0e320aa41888c070c6e0b44358832511be162c226403585a63e8c01a855d8622301c05e86b106362cdc802403586e600d4194829f8ce2232201ac29f043e0aa41438fa306e63fa4360832502562b940128107076600d42e689c6806b3c9c29786c11a3e239420d8035035b0a5c74f410198ae0f4c62c403580a223fc0d6855d011231b400683d3006a04043fc8ca097e331f43038c66888f0eb442f844701d12f9e0618be697d73e8c0488061002a2f9c033900497cf333c370847b23712f961c185fc976314bc2c786dc89c7138c1f583df1ca9138e2718e6091ff2f945f583d317cd23866378cb70c0e3292424ccfd10070f3c0ae40898112316a3ccc259086e0dda3b3c24f0e130cb401e8e2887070e0c365466f91fe19ba1c1cf2720e2382c1c185930b0e0df41cec39d0dc116160a48335186515766348c950c0e322a1c1d07114762fe43f7907117f20bac5f88e0b0216003c00880150086012406283cd12be0c54221824707060cce19984558296157c19043338d860ccc1e988e118310cce190833318fd0e0e4af8e0b079a12644ed85e9147630e41b98c050c6e1c642c2841b0706056c0a58e9f07d636121c1c8bb02ca014c1c1886c880b11541904383835a22ec424816510061b440668481002e157431c83d30f3a1e6464b8bb1185a1b143848767070614f420240539932328c6188053183930162a4844d1e7e1662361cc5d066232122afc3eb07b2372a2aec5730da221b41b584570ad2436400b86e102ca113445d879d0c7215742af88490d8612cc1de8bb10e11110e221837682171b04095831d02162ed25fccbf120e212644ed8a3b0d820ca4196831d12be021c126821d049e3e142a1837d013a076c2c78589227a1b742ec8637083e11341dd840d1c0a0ae4659816b195219b406d873d0dda116c37b803117f92fc68388cb907660094095832d049a0df42c9907119720ecc012812b065a09341be858912be0eb424c89db071205f4122837f1476027420f8d571c161c4c047466d8cda32a2047ccb3195205ac06d866d0e7a1d9c37b803117fe11645f84031828a00c40478c0a97e32ffc6028df717e119b65fc8145182219b46094d4582aa052c8c04cb9809601341964cb382aa052c8c0816a97f32fdc3368bf899532f5c0a2800488b70f4c22d832110d23242636ccb31946181c6364c71995231c43038cb89a87146c4f445958b2a1f4c23d8f3898031abc60049f593d227d409b8dd093eb27a41de89f4814f03ec0534d3b8c6e43242264d399df23cb4093832c9a5f34bc2c9837d049a201c19386b30d620c6c0438cc7073210d489f4d378e8a283404e4d2f89ae1ffc31b80611a5b135c679c3a919e52dde291851b16ed346e37086e306d6346a695c4a11e12348e2a684b908ea13741d4812111520312690cfdf1fc60cb268dc47b0ae1346606780bd1eaa41ca391c7df1d720c9c391832c92731b0445283190ffe16ac49c4d1586f21b941bb80f72049344e35883988b571ac42d485aa9a23345c72f86e096b304dc5ac4d0da0c245fc3724d0b873e46925ccc63b1731342624586089a0b046c5e3c3a30f9220925b0c97916c22b5c0ea835b178e41fa681c263144d34066208cfc8e4f1b442d1872699fb1cfc842837c97330ef43844b75a28619e25b1c6df23712b96193832900923caa1a7c7ff0dd20c6448b8ae5069d2d7e16a86668a3b0d6c173451396be14742898b7496bf3f745af40b19e4602c43704ae5854a0d52046c04b011a2b56012812a9307020c30149819eaa42124bbcd1d073124e626686b48fef24e419646a38d761fa43d983a30b6a1a8c774466b8d96382c24c89db127e19ac56a897716be2d8c36a81d5091e1ae43fb466b93b61aec3358b9313062b9449bc48f228d19ae1d1866b0d5341dc8a481748cd726045cc811b0f9224da24cc2fb0f3e43d410c86a91c510bce24582f287f70e7c1fd42698a9214ac83586c11e520d843358c0700c21acc35883570e6621b424d80ed04d21b7c8dc83bb1e721132182c5eb0b421caa179c39f077a0fea0f7c49903de42c204fc305013e0bca67ac745013a126c2ce413185be1b8a06bc0d702611f8e708850a8ddf465c0c686e28417082c37746eb8da2168c2da87e30dd5061e36885a3030d2b061aa88d1122d285e5608a1699e722a41944cf19e7e1132674c339184d16de2db832899c30f1466cc5370edd335629b8c2691f723ec40c80ae98cb2f0c09288df10a10c1631980bb060a1a441584bb59eee1ad2562cac502552ebe79286a508e607945b84b43891e254255ec48f1685231e2b788c695770864545c63305fe284250ac2d10479284615882b700ca45c20b8c13d027e043c0b849598c664632458d09b1635175e33f85d69153)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x276c8e387910a661fdc1bb859b088d1c2601a8241070206b4320870913b708e48cc8f9c8c8319048cb9134933f06b441dc6cb15c9204634b8631075a1ca614b83f68e1306b43658035061a1e4429987090fa61ca41d683870e2618c486f8bc08e531f4c1dd83f7052e18c4226868f200e02721fbced51da20fdc64747098d821a148078709088f313c23783cf0e52111a0d6c2410dd2090441d8f270f2220441c08283035a257c196874513b6341c4cf49db86e61c8c031483b907606b2492ceb923320dea413c04b175111ee23d905c8be7012c1d941ad848200d4360895f06fa0de4193832d0fee0c3434486830d1a1c8c35986b11c521c6400a81ad1e4e17fc2f38be7079106b6299852f0be634442a481ac9023090401a868b8c823f4c0c68326848300d41208ab71fc5111e52d8e00848320441208827124a00d422390bb0612096424b86951e921f4a24bc1c101f2079c24b8710888f09044088827124a111c34586db180e0c6c111801509461f4a345c4470482209c49280350d1e301c18d8223002a437c3e944478482209c49286cf0f2200d436089db0c6219f43458c07075a0ddc35991b30e52111a4edc8110482209c49286cf006a1b0438c89891e32032c0e08ff506ee10f434287910d82301c5c88446924b1b2c2994827848220440e9803489470f247cf8f548483249401a882710221b044af83770382128c12085f5043a276c3188069075a04ac01283cd02b9276e01a895f216e397c034812b004a26fe1d9815c84832494120895f180e0c9403444a38d0e2622120c925104e204401a86c10432085c10f8633137e17fc38c84a30e62172c5d483770ffe0902251cf1901f23d543eb84a2937f249479349899e323e3a492c811107700d42978589100a207a413c811006a0c24181868912be207c6018068903f14cc297858f1ee5111e6f28c4e848318cc3608ea9088e0acc120815d0ba21cc2120c241214d2046408895f1191204601a829d064a10ac603428b8e5218e44f989e9126a27dc4df89e113da168c14541d3a02e074a3f6c68b1a3d1d9e6a590de886710cc849473d864e1cce18d84428a27144c62f4709887a0eb22e2c0491f61144e72d83eb1cd50b0e16182cb18e5139e1b4883a821731d463d8c7718fa2f8c21385c50f39018e0318335066236ea031cc6b1ca100d601a810b103e139c031895f0d9614cc4228c510e11139e085876700c7042c03187ed02150cbe5b6839f16a5042e01a810b103e0cbc2998826865f042c36542698b2619ba0f5c1eb065d042e13484e70216138e0438499912e17ea085c26909ce28ec085832d1c52010c00a803509321fdc4af83270636021c2f486c11e4e382c1e68443048e0bd468a836b10da231440890d9180a040419a832104be1e745a48b350a7e2cf2080c4e30201139e08580350dd214bc79385131746262c5be8b6d15da0e8c25786d506b63ba2085c269006a08644ed84e702163c9c2fd8925112d1bde4c48b6b15d60b9c5c5410b84d2093410c89db09ce0ddc10e8a3b013a30e41be82150506257c36085330b12164c5d88e0b0c6e042c043841f0652203c1bf8d110e66436404740318bb232cc654866d01b61cf4376808f0dee210c018845b17f9139e01a881f0a5e3c9c03a8bab13162e7449b8aec84d300d440f826909ce1b3c413c84517c9139e3018f2704d314cc36585fd104e139c299832d1c52005419386cb0d6214bc134837906ee078c3918c84904f14cc273832d1c52010c00a86cb0fee257c01a852f122617f413483790b26106c4ee426989ce14cc1968e29002a0c9c36586b10d6614bc360826907c9139e29986cb09ce31bc2978c070bfa1ac418c831b064a01841118015104e0de41bb81e3190b0c4482480cf2009209e35886b312be14bc36083e50cc6209c46444e78a661b2c29786c1190a139c78083ac990b14bc360837906ee163c7a744e7806a17f44af852f0d8232142c781e30b26139c19486b30d62244c5f38f5708322772273c52f190a078c2c485fd043e04ac00e84e6990b17f410f895f06fa2324180852f025600741b0886c93bb22ec4ee46778cee0eca637c7df1f460dda633c327065a1ac401e8ba898a3093c8148c4d9c3605246ef4c4b9daa32d462783eb1bca3baa619c3870fa530c60128015025530b6714832c827f32d476a83eb1dd640744c0813f1ad2386a5f2c95f11452cde05d80cb03cd0e762c3839c9023347c1498636806b00d44088be5065a38a4299879112be003c00a804b007a03944518b3713f2225c1244bf9999e1ca25f2cbe517d740a479e4be5806a257c3c885331022039403480490256007401283b3114627e412488970a662cda45ec46f0e7d2046408832d1c5200f4025801512be00d429988bd010e17ec0728897166d038e0718e010bcd2cde7aa8981166d204645e8035043a093c2fd8ae5010e225c4af853310223d54034812b004a0ecc59bc3c902b92b96299895f01c9204680e813f102123965138bc71465018e196803d1f7e45e403148bd806a180a459c0f703ce032c1884811930203921c1cd4b1e8e0c3a01ac3831a4200d436547f9876619ba01ac383006a17f2053c0a70b260df2338cc4d18a20f4c6254035806a3c9c1c1867104d23452080c10118b90a7e14b829e84d317441968e290096003c4af8f270a5e) (ReplayFast.packedGroup 6 0x3663658534806300c400d8217043e01fc5f4838901b108d67aa837c81b3085c10f807f0d560364698911481b3085c10f807f0d82048403bc325163900c610f821700361b0406c8031202e18cc2158fd30d56074c8c681c10c662cdc7aa81e70e1a03e41598693031a3f22018c0d9043e085c00d80830d82092c11a86350e0e45ec1d886ab070e00c403b8dcf055b0c943ee40778a56135c301895c8063036412582350036020c10f863507620e1c25080311e4e180c3e9403181b2092c11a86350942006c041821f22f6085c38386ab18de0ec41c3837f06ee0df40e0813b0b560ab415285bd0d82135c3ff8b63187205ac6a28ca900ee33ac0188489091627ba03bcc6118a6303c6148c5b00ee316211ac01b0d822f4410f82170036020c11a8f270c06340416087ff0652081c2f182b300f20ce2160c21f042e09bc61983b084df13641d48f31152d092e06c821f042e006c04186c104961b6c1528635055a0ddc1be81c105823834090832504de3c9c48d8603070618f2137c01b0db638341be852b0b26180c4fc837d0d821334192912b0cde277413782db98e21e1c1f5814b1bb50b0610f82170d82079c05a85ab11561aac19286b48497006c3608bd101b2087c10b801b046a042c12580790d5611d4668424b82160c94090821f042e1b04159807d163908d600d837d06ee2cdc7aa81c10e1a0acc49c8ea881b3085c00d80830d820c0c15482f101b22f4412582c1065208d43588b810bc50b0615486c120ad092e365853513f206ce5bb813e8217378426f40e38a9a114a06cc01b06060aa404186031e4e1b0468a88990dba0dcc484403598c20fac72e401b8d82006c6338beb003500761b28e670c52019c1be401b803a006c14e80e3037a00d200dc0e3003a0b0400d838104b6162c2fd401b803a00d410e82150432014c00d4073894228ec2524053875a0ecc1c4862d1af600942d6862705b61e6a00dc035003a038c160821d0432006c199805302b9006e1dd83cd1cbe092c01286290256006c1bb40539a221b04071837d003a086410e8377176200d42978aaf014a08542c481c1086e021c51d895f0c0a0144080865d05720b64170836301ae11542ec88ff0c4a042c06c80530c2a2ea4336816b0e761bb422e807310d2116c6bb405388aa189408088bb0002014c0d983d3066a30620d9c321191230ac64a8c6903660b9232ec65d0c221b8232ec0d10cbe1202199c2c101c63794199837d0b2619743c885fb189d197619980e306fa164c79342c181c6007401a85a71c1614cc32e87f70dd20cb412d82531c5217542e98015008605743d28737067a18a431682c08f4b18bc848479b84fa04ac3ff465d803a08747058533006a169c4af86c1175201a2199c0e313020df2071c01d12be00d4184830705f60bd432e83810fee0c9c374832d0d623ff471480150ed6038c11e82570bf63c9c2978aaf0f360ccc388865f0ad21b823cdc7a522121292071c08705ea0c1c1848e0b0a661e44627815d048e1d040718aaf23051dae1dd90df0c51197600e8309049a1dac29987910cba09245f2465d8ed60074043824d047e087417a83070612257c01a85a70f36207c0ed865d0bc1207e29987411eaa1f4c1e48025102304ac034479b8ed62b923a0c4a1203a07143a0800a8ed70074342c24d0d95179611980d1082611fa2c5ce0b0885125e1dd85d10c510f9625284730e82030c4604355894a460c3ea84730bc909d672f8628803b348400e41ad968a2d545b78891173d00760d6801d04ea1b2c3c88533006a1fdc374832d1c5223746278015079909d61f2801d006a06b431581d304ea1a5c24b837684eb0f9400e8275035a074c01a862b1cae1b2c73a83550a66397c34287d287cb007441d43558c461ac4603401d806a06b41aa801d037b18ac36081bc803b0d5400e8381006a06b43158303103e1ba47938ffd0b150d5600e8381035a00d4315842b06fa0c9c37486831ffa0d5200ec3e5035a00d431586c1003a06f61bb81c113123b7200ec01d0ffe0f940d680350c56395c40f8f270b1500761f281ad006a18ac360804902560074012879b06ee07044c486930ed606f40f1852f137d1e6e1818c0287cb06b41f280348b1739d42ff43e58c5610ac1be868318061ffc1948e5706ab1ac431141ad86aa06b42c543558c0606b60d68381006a1b0479386cb064e1ba4196852f0d661ac4714800f002a17f41aa858f03c6076c135865d0cb60f941dd83771ffa18a232dc5e723723ae41bb4355835a1b2c01a87f70bfa0cb47148043002a3c9c2978aaf064e1ac4359850f12be1ba4360837906fa0d7c1f285d10f36196c20a829f853e00344dd89d7126614744e941ad835a09d601a83190ffe0124095810704ea0d52320c4a10cdd18966488caf193906b60d686cb0b171e4429989f917c9157616d827c8483188c312807f018d06b630186c11e4206b41208377006a17f4297858f03c609ac2c54241806a395c3018f2701ee14bc2c7826b0fbe41242fe85a70bce0eec31441ad86fa0de4169895f006a06b463785fd0cb215720d6c6c1043e17f42d38ba9119100d601a8241035a190414e87099f7e0cb2320cd21035b09041c08035035a166e184825b088f17d422141ad84821ba40d680350d961c243c8853310221c2401a8241070206b4365899f0c82)) (q (ReplayFast.packedGroup 6 0xc470680170056246c10884b9003d08464528060803f3c9c2a38719042238340938223027e18dc00f849b092621b2108c6030c6e021c691402b8422006c01580070a8e38340188017027d092e19a8e6e847309fc14180bb0196033c34e42118036257c01580070a8e383429583250b26084412481ea84230df407d803106f20b4c18880870e02006a09fc66f0776113465d402b8036001c29584e30c05005e7f48fe4800f00c400d86c1000e0c9c374832d12be1acc18d8061024e2fa400b87c50056135c1c384d90e3204fc3e9900f049504fe33d868906fa3d547a886e08057001c193801b002e1f1401886e900c20c6c14186b30d8200ac79384db16ee1b6c09f8c4f04221a5c34783091d720a2c72f42119fea11bc4c48808827f001c3748031064e0c6c141801700563c9c00d87c50d820b6c09f8309088d04fe0ae85ff0ba2346a015c01b065a049c19387c5014a0c6c374806117d20dfc35886b312be1304360853509aa456c3658f891ee6404c11c86891a220e64200802b08aa099c4c9899b2146267200bc01b000e0c9c18d832d024e00c4374806117d2005c26c83a91975005e0188007064e0c6c37482830d66006c00b8f2708ea2ddc250815d07760844170825707ee0afc09f884507e22382170c007002e3c9c00d8b77064e1acc23a84a1042205744af85fb0baa094c072806386e6018a108c60313f20fdc65a83eb1dd5005e00d8007064e0c6c196812700621ba40308be90d621acc4af86c10a6a135436586dd0276005c69b858b048e18dc22683bb0202115419881f306e61b0c64083d318fd07ce61f82e10809005e003801b065a00c436084d50dba005c31b402b8202115433888ff03e600ac108871f0eae0cd41908c1d084e0e9a00bc007064e1acc358801b06360cb409380310dd201845f486c109aa1b7409d8017077611341bacd3b1fc9005e003801b0a6a1b2c2fe86e9064e0c6c1968127006201845f486b30d621b0426a86dd02760a0c4af83990cb610ec68a86df08aa0dac312801706e6099c4cb899b0aae266200bc455187e005c170c149040b33bc60c413b894233f421a846f0731001e00d82e1000e0a7485d8375040a14d410a821d0382079c05a8be9004a04ec0348215043a2fa41c686c1064a1d421bac01b05c2001c14e90bb0382079c05a84b9040a14d43e28f551e0a0c2408583250db2200a170c00700361f14018879305c2006c10285350062042c17281272036088c59d81ff21c10b86003801b0f8a00c459d8e4f040a17fc018801b000e14d4085812704460b841be8f551e6620da170c6c10d121c6426881fc85b71a1c16d4205800e42a41028f2685b71a347fa898906f9081610286ca84970df47aa8f04840b001c7c4803116760f3400380310496006c3608205002607f42668090840b2cec15182050836088c0078127008a257c22a800d05c20df47aa8f3305b50b8646288c88497006c346837d1eaa081478240078036001c170837516ee0e0c69582490bf6092c65a871312310e0e1708375000e00c430082e50e2618045bb88cb046e1f4c80e813b11450dd679382e1800e14d4170868506e90d961b28d3a86eb0df459b8f550cce3ccc370434f914a1562170c535094e001e003895f00d2006c1708087064a1c02178c38302b90b860038f2716ee3c9c4fc860317c9081e05a80c10621001e018801b0d8214d470586cb046e0a8c003837d06ee070459b8f5513023a042b8870d0dc2081c2e8863708321b7426a8cb3001a0b6e1ba8624800f006c01885351c160a8c103863705b6001c4598378800f257c00342db89aa3dca151c04d09ae0242103c54d02cb1b047068127099a3ec2018c01b0d82020c0188327065a1a2c4af831b02ca08e4103854717a2244c2fe86cb1196350c21888a309ae0bc415582a305b642fc1bc85930cde0eec4ee878710b631c41f583311cdd0b6e1b9839d0b3234743374207864e0c6c19681270dd215645f482071e4e1804172871307520b82103c4a70a69059600d8031065a049c193831b0d161ba404181650a8e244c1a7852b1306081c16d837d031e0aba16dc6b106023ae4870802117f1059600d8031065a049c345832701060b6c36d8635069e0594218c37d06ee063c0c682ae869f1acc79384db0c061c1c19c85e282cb00c4193831b0036020c75c83010d62059403f83bb199e179a0b2cd150d820c0401883270d62006c16d80830d662f9c1b9832d09ae049c31a91d50d1612844af834f0792008441781cf02ca22ec1bac9d913aa155c4eb434f8d621acc1cc880f117620c216dc32706361acc37486c121420b6c158818d03760cce59b837485b70c9c18d832d024e01e4345808306023ae48ea80ab17f21394301403180360ccc4ac801b0666151c018821f042e020c36085fd0862232c5e889131eae0a941548d4305b6320c45142db86ee0df40e0801b0b260b6c8bd813b069d0b6e2fe82db06cb0eec337434f8e2617f421888cb13e90b6e1bb837d0382006c2a38e0d05b6246c355834f0ab10b6e89585fd0862232c2c989dd0cde397c16d4333842e0ccc1b1c3030c6610ac7e981c1166e3d540f3870d01f20acc77a8692866700c410f82170036020c2fe80d905ca1c4c3e984a10c6a0b02172c6cf1196092a170c4a10fa50b062a683a91e622fa2125cb771895) (ReplayFast.packedGroup 6 0x3c9a038c0171972003400d800721da0ec41bf917b0e0e12e47f688191c161c4c302821904860934052837d06ee257c79381c122f61b0429584d709422cdc7aa87ff231205f42b88001196605ac6548423011d005e0068007003601c40ac80d9064e021c35985fb002e348c48d84db09421b6c0ae83bb0ba21be200bc32706360cb4093808717d21acc374853509aa1c6431780db04a63ff424b801681b728ec12385e503b60df206cc071001a006c360821d042a17ec0438be90972009406c810b1a46246c19284a105e103660068087112e14d2038c00d000e006c70590ed00e20c9c374832d1e4e257c358831b09aa14ac250858b04d6091c7fe801f014f0eec13a40718036001c876800d1c16086410e8215049a0844355837d12be2fa42d6807112363d5442440718d8214ac2508f550d6a0f3c192805181ce32cc0a2883f02d50036003801b0d820034193832d0d661ac4028862b121a463401784d509b23c9c03885ff05c901c6315864923a1014600d800d065a257c00380510d9627e403884d71a86228a038c00d000e014436589f9064e1acc00d8071123606ca038c00d00e21ba400380510d960c9c18d86b10d6614d455780a7005e19bc1dd86451cbe0f3c785862880e3003400380510d9627e400d86c10c5e2f4406c81b280a3180c00d832d024e0c9c18d86b10d661ba43608f27005e14ac26b84d504d63dcc2fe821117d201441dd85d10c5209f48c28b3706f1014635886b3002f0e6430885e6801b001c00d86c1002e18ac486800d099e136426987ff06521ac418e831b1e4e210c30c88b70bfe00c60e9842a801b005c00d80070c56463401886cb0a6a003408586491cea049c89a8da88063005c00d80070c56463402885350216049c01885ff1b5239d2018c6c10f8a18ac8c682db00610146360801b000e005c3e2862b231a0b6c7c4803116760f340ae862b0f8a1b0448684cb09aa1ffc19486b10aee22dc8c4914d082900c63258730802f001c00d8051002e00c410886cb009a0a8c3c989f9046e2cec6d48aaf0c5a031c313876b16ee3c4403840318036014400b86cb009a001c360862f042e00c45e880d913f20b041948b770e0e128419c8071923232d200bc0510036257c003807113f2036c10882371676040455785471c1a049c6d480c70ed604fc00b8204827f151c600801709b5040659d853516ee0b940858cb50b4e049c6128da90ed5036e360862f17a203645bb88a280e31b2c028c60300a2006c00385fd18de169c793852b1676346432c900480a3001c31785fd0b4e31bc32c91d08063006c26b86c10c5e085c5e889f904de2ddc25083b1196a0e1c48c4017814e19ba006c53505c9001e00d8031000e151c0068327065a084418d81270e322fa400b83a90c6e166c006832d003600c41088327002e135c79380070a8e1c64093831b17d20ea431b83870d621acc4af802f006a178c6a188cb114500d633d91c4802f001c0188211006a28ec028801708f221b200bc007001a006c1938035002e094c02883bb0a8e1c6412b86890d66246c29586b1239501460288035002e003412980070036151c38c82570d1200c419681271a75014600b800d006a094c003801b0a8e0c9c38c82570d121acc48d8031042234bc44b8de4806b006c003800d064e1acc48d85470e3200c4108803506fa0ddc0f185890b260144402869508fa19ba028c0070036003419386b3123600d41be859300620cb43a2854700a100d600d8007001a0c9c359891b0a8e1c6401886c1006a01c417c83850d122e44337808988f60f3a038c6c10062001c006801b064e1acc48d80350422151c1ab8369062203b4028c13f000e003400d83270d66246c2958602806b1fb42c980fb06220da41bc40178036001c00683270d66246c2a38719065a049c18d8031002e00bc01a825b06fa110c2c485d30dc100d6184824706c900be360872323660dda00bc01b000e003419386b3123600c418d82110b260de40178924801b006c00380310d820844044821d042a12e45f4800d002e373c1928f5e802f005c0448309043a00c40038a3b013a006c2a386c10422040412c9013231a19ec4af821517d200341c38389004a0a740ed82390cd215cc26b85890ffe120489e80d1057205ac22f805100e235143368ca90e761d0c06d87770dfa124401a8423194d040685d8215005f225c21b400d8112005c18486c1042a42ec00d8031042212e400385471c1a0c9414e891b0b2600bc4af800d0776007e0dc8100801b022400b83090d82085485d801b0062084425c821d000e28ec04e85471c1a0c9414e891b0b2600bc12c918d0cf614ac101823912be19a42b9814d1ece1c4422b801f001a052c12f8975159a28845a0826302d235ca017c243086e00bc34a40898062005c00d800702ca0a8c02685470f26024467a808882cb001c63780170036151c360816512361abc25b8f27231a07bc87088cb040b350c62541ef8cf617fc80985e7094616720b2c0070062006c2a3816483730cd4073c3210abe0812044c63103dd00d60db81b9181500ae01a8e6c801b31b40068089058600ac07382ed22721242015cbf118f1007e45d8b52802f00c4108801b000e005c00f85470056348c65d402b803e151c36087931e421c6421f8594803f151c1088d2d1975005e00d80070a8e))) (q (q (ReplayFast.packedGroup 6 0x4a60668440820318c438c843d0d2e05bc34940e381be32c46b681431bb5037e06f8489091e277a06fc9ef09162762044cccd078a1b7c59940719c2a324c0a38dc880d3148c4f84017a0521c22003c007002e2fac1964007802e001c0918fbf1fbe01365068f2c802f001c00b80710aa2036429781e10d6e01343ff832901120682026c007009a005c034807101b214bc09180df0d6e3f3c16980e3054e03b4342831081cf073c22240e3800e013400b806900e20364297812301be3f3c2a8915d0d6e0b4c1928ffb03c21b040d181c70526244c2cc86cb049a40f42e283950899037e35b8fcf05a63fec0f0855122ba30543748327004e3aa435986b1051a27340448f7503460c4473c84490876382c4bb859881b3311c696885080e3001c03880d91f9e152c0f0832d195616ca06cc0070246047c034801700e23f3c2a58ffb009a1b0406c83250dba0aa431b80c70d963f3c295824d1f9e152c36e86b505522cec25f40d98d6e3f3c0f086e9064e273467b91a30113071c6d84071800e005c297854f024a21445e1910d22f61c6403881dd1eb6015a038c54f024a1c644288cb903160df2034c017000e1b0429a81e11ff6152c7e78533024a21440d38cb90e6a34b467b40179e4e005a031cdd91be6307a00bc95f00d2018c19280170d82001c03882cd00ef311c0928cf280c7005c65c80070c9e018c03883b3070e1f4c21f890680e3005c003808f075a1c1c7f681250c9e23c426e4063809a180c00380170b822ddc03885fb12be32e40438c370716018c01286c1055a01a2031c0e5065a04643018087186e009c69185510bd2065c38c86350c5a08e403b8d07048e018a03bc8e5147101c60038017009a023c301872d0759005e00385c1000e21fc3c8801700e60134003887f0f22005c627801d88de33f200bc007002e241c2a8885f009a180c4af8211186e00740ae83bb089a01a40cb80e4803b17ec2d4860319fa04ec23784730d6622fc1934017800e013400b81e10aea16e423891050949005e003887f0f2201342508073009a1284360800700e21b7430185fb010e30dc00b824d04320df41bb863703ba05742d4802707760f0c00e4017809a17ec3018007010e30dc2d480270dd205741dd85d10baa094c17d8ffd002d01c6003887f0f2201342a584a100e201ce1fb807307d20fac65a4073995a0fc47754071809a001c0388603049a257c1be819900d1013603b8007009a01cc044883d075902260478c470d962f0c69685f923b61e4a039c0070a6614d409285b3008e02241d8838700e502266238d2c80e7425c3608073179a1e4a039c54f024a16cc02383b1071a078484b8fed124a1b04486881d0b8e46346cd8ebf19ee00d40448598809b01dc003807301b20494327804d09b9036603b8a6d0759023e2a78551075901de003807300ee023c06c8f8910a2345c6f28e0f0a5d03661dd80070a6614d462381250f960e440f08647115616cc5c1887d0791023e03b86c100e6001c428852f1f9e1fb438c86890cdd022650d90e880ef0364039800700ee1b3c42887910e3218c401886c10b8208440448729053a0c2485d86fb18850226807846f0cfa0224047879706f9036603b80070d9e21443c88c4e811f18c46f2902b0cfa02ec5c8408988de0c3a03bc08f00e6281403b80d90bea022206ccb3b08f60f22047c0730d82404c0ae40778d8201cc00386690f963c9c3c8871920261a2433d863100ee0c9c2fa873280ef05742ff85bd0baa144c14b8e37191e3b5c75188b50596037c3904073800e153c2a5852f000e01cc14e819900ed01ce039807792be01a2039c071000e153c360811f024606642158b3b044612fc0fe4071800e0cb44af819901c9013625b804d00371f141d840178c5218da006cddb07d63722003c01b000e34e469083071015001e003800d002e0a7418481bc802f0034003801b002e01dc0398cb900e2201c19386e9065a096c043831b0672203c7fe84d705ea0c1c1d4808f0fa501c60068087001a005c00d8073042a029c0388cb9000e2fa41c38e090f3102ce4518161029e308a053ccb900fe0e245f44071801a02cc00680710036001c00b807305ea0c1c043821519722fa41c383a90b5a009472b8629011e1f4c29a865f0251023e8c183e480e7003400b8077000e006c0398327065a096c12b80870d660c6c09382f5060e2fa411e80d90776029a039c017001a085404780730f31036e06386b480e7003400b808f04b2085410e800700ee006c332808709722fa406c83bb08261044039866e81b3169c360839903ea3d2418c91890c51023e0068215043a005c003801b060e023c03f83bb17d2029e2098411094a19ba047c00d060e0bd411f8fe9042a087400b807700e2001c00d808f010e12e45f485ad0732036405380b31ff903662d6839906aa0f0c06880d90db6136c29a81db1876166206cc6c10df2189c3b383191ff9023e31680e280ef086465f40718d96005e00680070036005c65c807100ee201c19386e9063620642fd808f01b211fc12940d98bf63ff40b3408f8c5e0bec37c85d304a501de00d8007001a005c038808f02b232e43608219042a021c5f484b9071201dc3ff88eb09b901de00b8cb9001a006c0388087042a2fa401285fb0d8201da047c535155e1c1c24c4071802e006c038832d09ae) (ReplayFast.packedGroup 6 0x29f417d84a10d8209342e68111064e0eb435991890a6e2c3c6f78417035a3bb47688e971dce181c19741478b563a2418e831b198d04ce006806900561284099814702fb0eb43374147800e093466a8326826700340438069000e16ac744831d0636331c00a81330fbe09341184133801a021c00385ab1d120c7418d8cc7002a309c03483070056128419684d70cde091c052cccf0205003605280690056001c099800d065a1ffc1948559028e062c0278301043e1dd440784fb078220e20a3c00d02660cb40158329063a01a400384b50d8205f40a3876f05522d1a006c02b0266180403487230942001c4fc817f06320c6c2ac8a9705820e1c06f81431cde32c427f8335001905fe0158069024e048409986c1064e05fc0c582171a96223a0c5c267036d05fe015813300d21b040be814709b23d3a099c02b000e04cc19486030bc60ca425089f902fe32e4383833882ff1dd427f805c826701a4003802b024e04840bf832511ce02d405f81331e2e180c0f381ea82ff049c8ea84a1000e0c9c18d860303ea2a5c1d8883100fe3c5c45d4069805601a40bf818a8357092c196418b89420eb42fd82b882ff05fc043806900561284003818b065a0ca410e83ad101e0f14550418b810e001c36081ab00920c9410a82bb0a6e2c3c107818a8357001c193825b04a61acc2ea837d0a6e1cbc284417f80d2029601580838a6e2c3c15340698056001c0348083065a08540de832d043a021c194880f078a0c74052824303560ddc069c6df206e2cca052c32906ee0226407831d206e0222041c069010e001c25a802b0d82049c090827d06360c94407825301a60f143b784d502fe0294425808282ff1ac40938087101e0f1409084b50ede135c82a8319017a03342f2828a81a710dc199823c814b00ac034827d06320c941298127010e203c3588121000e12d425083c504661dbc26b905506ee1cdc09380a5024212d43b784d702b23f1459981cf01a2034c20c860502fe34f4724826d1c6a19c41ec8e3a84fb04840938087000e0c9c473824b842a06f62fd879880d308d401584a100d206f4450860301be32c40aa8d6c83eb0f142f141bd865a08440de8329065a001c25086030bc6013c3ba89f918de13fc0fa80df049501a613e8069063600ac2508007152e0a7c30082c1070e27e406f8143196213fc165c14b03e90b0609084b50ede135c0be429f878a08ee30185e280d30484093802b0942001c36083270476228410b860304fa239c54b80df00d23bac26b8d4b02f909f605a80bf20e908ee1938121024e001c015821111ce06f60a381b796760f2a0a3c79302f900ae003802b006b0c0c18680348057001c01586cd0d960eb436082db21523e241be83771eaa2cdc0e0823b0586051c19683290636007c1e583631675051e0158f89000e42a41be8b3706ee07047aa870d0d961b0416d8f270a1e1b340db86b1028e36645d441b785d60d8c603414786ee0704161835f075a001c35983190a1a06f470f829e827f1cbc29b850a82071f942f34085839e14dc8b0405d919e07d2027ccb9067100e63ae8c350f421432015c02b061a001c181803584220d2a015c2c10a6e0ddc1be81c103ce02d47aa8f05166e1c3433480070d820b0c0158cb909a609d4502890d0e320cb43ff832908321e547268c3906722ad4621867b196600d433681450e7630245fb8bff0eaa119201acbef1826040c5eb8c0b23263042015c007058214dc25a83770d8200ac8db8f9b156a10da015c00706ee0b2c61c82c10a6e0df40e08b37058612d40f380b51eaa3c1438686690d8200d4129821d03fa08645f4827d00ba0a2c00f84fb1a960c94015814b009e00e40b583eb08b2368c6728d751b5e371c0db80848073374c1f58dc0805700ac19a8bef1836308460b8bd7181600e460e4035800e0ddc16582c10a6e0df40e08b37058612d40f380b51eaa3c1438686c1006a13ec78d85d70dc220dc35a864b20b60c6c3488363167604fa015c02b18ba2fd46148c5b17be00e462b413f8bfe232c09f803f028e10844c94035896a143436f86950d2600d42d585fe85970df416085370d820c643ff86e909aa28144868bfa85830ddc1be81c103ce02d400382c3058232e41658ce906510b2e7b484b5024211ac665884e8583001c1bb837d03820b0c7aa8f0505962c3c039815d05823914012801510210b068db82c0859712d426d85070db61b7c34942c38e5e440c09c42c180c60cd428942bf98660eca151c2a3057314dc0a1425f8a96403c12f8e0e855b16742cb80fb201e11c425242a78c06062a151c4b511b10a2e4618025083509d626b8f6880e30a5c038426f85a2221a133c0cf017a0c4212fc5670ac61b5a11fc5cd19c508e609582bb175204142e6850c841f3d2c23542058fa6402c0a1c14300e60fe41f683f3191907d60068c2283df3c9423986a483a714844bc41b98b4e06ca0c5c4a10371061623088ed07b2060c002818b030a34d20dcc3ad00e506ce3f08a470051069e2128e071ab1062e69f83d91a8105f62ff864082df169c744416596c614320acc26702b20fac1ef8e9d1cfa083c719415984ce34f4724820f0f1d05364cc8995125624bc1738990828f0fac71f8eb3041e3a620a1c07302860fbc1f38cb08287324c1fa8ed2827f324c71c8ea5041e3a1209dc521144d)) (q (ReplayFast.packedGroup 6 0x4a2042c0870d960c1c12680d1065a0c9c2b6867f088223ca017c007001a1b2c3668f2700021b040448635005e0ca419382cd05d6087c01b81b3010a08e42d48f3f02260df44c08095204900be000800d000e022431a8319063600bc007821f1972026485082b5056e0b3c1808741089a103c436402f800e382c359802f011218d4366810100420ecc01b410186360c646668659232e359c66740898d96382c3668f270d82301c35986b1063a34541b5813902ca13ec088403780f200dc79840858af606e203fc54d1e5100de03f80b5018606d4226400d806e00341be800114da02240808085120a1f5c069c49d012b03ac226409189624312042c007000200dc00683770072056441b4039914a2454030400d806e022400083090606084401c8905001a0cb41948fe9009e0254226400d807200dc18183090002022400690cb010a012404880959676419a048c9050cee1132042c0390112001c00680d2807300dc181821105f20c24044800d000e0f1c36b875d00720ca404286b306f214dc3d08506807300dc18483030112003400090cb028e001c1e283c70606084417c83090d821ba419386b30d62013c13791891cea0b1c34681c50bc100de044800d0002001c01b8039040e241400e81f5065a0ca4027844d008a203c1e081ab0122025443641f5844218040fa80491ea60ae2110c24b0e79081e0008037007202240068007078a081c1968329063a013c2a186031a020ae201cc07d00f2229403080e90071081e0038089078e00dc0068231044201247a98cfd0462081a110cd01044108c6360823100920c9410a81b30b9a176c12c423184b6175412940378112003400088bd046e00dc19683291fd20c74027844d071e150c10340378002003404488bd046e00dc48281f51fd201241184237801e01e403f82319ea611320fac00701a70c9c35980d2806f02240068001000e1b041e3873f03ea08847f48049064a051c10b81b9207a00da110c327009e081e30182b883eb003436082f505f6432c0fa8327059a093415c41f5800e29f40008089001a1b0435986b1009e46242268537028617446db41598dbe151465e4147864a301a099c2670e7d044e7f480f50899022600680890d82003c01080b50186021c4528061238e002430187f88113001c006811306520c9c02482eb0111044e66a800681130aec29b846a801b0004003854d14da00340448039022624140a381330652013c67d4133800e044c482854d14da1b04093812102660f2c44782171a3104ce2a683a916760f040998221012a00220a3c54d0072001c1968327024e013c45483c119fa04ce225844d0c6a18b41ba4113878a044a01cc8a500720182089c5ab11523a22044c00d000215345368007096a1b040438d231a5a33fc090802b01120f8c1928d4a81130c9c18d85fb0f320bd4099402b878a051a006c001001a00ac1a785b7001a0004015834f00021534536800d005627e409086010112407409c89810c0207aa044c7d31a5a19ba015c54d14da001c25a86c1005607f430185e306523a2409385ab044600e631a8f30805708ec193400d800215345368007010e348c6968cff0242003401582150bf61e64183866f203a3c8c09c8b328057021c6918d2d000e12d419386b1063622a42fd83990f3221c4337400d8002021c6918d2d19fe0484093850f0a9a29b400384b50d8229f440681470b560c6c192839908221034242828315b60034015873f048e19ba015cd0106ee3f1459985551a6e0df40ac81d1146625045188a1306b6113a006c08701120d5a000c02b001a1b2c01c80010bfa001c79384fb0d9604462e886e0800300ac00680390222001c79384fb09fe1b2c36684a10d82382c1268219043a090c1d6890506fa0ddc8558f55166e0f2c012837f1a9604ac18c81131c9a1b843338605000205ac45d8459080e1da4376866d07d605540a58d268223001c79384fb0d961b341968e29002a037e6c186e080bb128414b80df1d6e0cc472c4039800e00340158111046200e41be837703820b0c63786cd09420eb400f4039800e1b3401c82a900b900e600386cb1a3217f41038c6f0d961b3411b8c070d661ac42f382d5209200e407b813903e908c6088800d000e1b2c366802b0942093412183ad06fa0ddc094c1c10586007a088c00d000e1b2c01581110bfa0c9c35886b30d9a0e0419686c10cb608c41be83770e5e04a2118c32d0d9a38a400783270d66083c1808cce841f0b543658267209200e407b844103eb0de4094c6df0a190446366832d1c52003c19386b307023c9c2c583071a2a01a6436836b0ada1104286405d8aa63dca006c02b094201a400682f5022201740db821d049a14dc10240d38a6e38a400a8d71079604a4283405d80d2003404380d3000e07d410a821d17d20e4c1c381110056092412684a10d82050c67184ff064a01720fac11100d2003417a802b036f17ec09940d380561284069817d022200ac2fd40d3822200ac25085fb01a60ca433782750fa5034e006806905ea044401585fb02660854043821d17d2009400384b505f6128436086b10632309c8c4866f1086134c069862909e905fe6318331190d034e069835682670c9c12b831b04790446006808700d200ac250800702660f140a38111075a0ae2088c007010e0f140a382f5078e) (q (ReplayFast.packedGroup 6 0x305410b821f181901c600081d70586077400686c1004e009400a80710e7223ec41a80091af6033c142407193f2180c2508083024a038a027c00d0072000436091d901062f0c1548bb2807300040038c3704320bec0c08027004a12ec5e18070803b0094670400d842200040038c45000200741948123024a003400380390d9614dc027837d210a37ec237813e809f0afc0a14039800200741948123024a047c193800d0422001c360802f1e4e0df481e81dd0332065c0588f7300721e0c1f185fd18de13dc05240398976219435a844d0b5a18da017c6c10c0617ec5238c36803b0c7435982110002001c01c802f0d963364027801d054500be35886b3001a0004360802f0bfa0df41bb81dd17ce1c42017c6b3001a08440008007186e0df41bb81d703ba0b0c03b804f005d01de35886b310da436433f839880e71ed43b2815507f901c62c5825319b217542fd403986320c741088001000e153c092885100ee013c8988f7d11722cca006c00d000208446228006801b084401c80710fbe000400386c1001a0ca408f812300e6088c33b813303fe022479386cb16ae338c2fe81032092077401a40898c060a8a039c0010652048c08f80070d8230dc1268a470d961f7c5878537049239c44518fc506623b0a006c03901120844038800d02660c9446f831b0446011422687df0d620c7418c80731676001c0418f270d9613ec06f408980720c941088071001a04cc46f8001000e022436582a2811300e43ef86b1063a0c64192821100e2003409988df0636088c02280731676395c6c18db680d30efc40a806880e7000433785fd0bce41240ee875306f1003618e8001000e30dc12686cb001901c6000854f024a21448868329197201dc18e8c9b00ad00e61088001000e311400083270d660cb4091811f042230545e180070d820034365803904de17f466683c5041d00e60008007042230541838039078221b2034c3a107462cc201cc327000e084419683070d6623140348378805f283c286400d8d662c3c29b8cd9117a013c1e285fb00e500060008007001a00bc01c837d03c60d2a01ac45503e500be0038035001b0004003906b001a00bc48982190c0627e4038837d03b60b0c42b83ad013101c6003800120d60034017821913f2180c10f89130d820c041548bd100e202140be820509fe07aa038c7190d823c642c78204805f003400080070d820844017837706fa076c161807106521acc358831d06363f1c044867f18de2cec1e581e320d62f9c03391bc8113001c8358543078a06f2038c001005e08440068007064a01c442b8c0680e301241be81db0586001c8358215057602240de402f842200bc0388329063a02ac1698373062202e409c88c881570844017807106521ac4359800d0002001c3ef906b06f203dc0ed831105860b547e391bd031501c60038001065228ec17a800d063a150c0388373049a02ac042829303962322055d00d0156330c1d640ab828619bc27f88c880e31acc1bc81db01a20b0c1e08fc6805f00341088001000e0c94017807106e6301c29285470dfd01c60009053000d00be0068049042200040388373005e02ac56a83b2815700040038211001a01c41b9802f009204ac0128325049a28ec7f480ab155e3014249882a81571b04042814302fa02562eb8ce2810b12942398f2480e3093417a8001147601243ef800720d60de439781db01a2158c236812b004a0ecc03882690a1501c63ea83c704920b2c0bf400d80020cb41938071122600341be818f056e18bc218400d800201c44898085000e41ac360809506e6003430189f9075a0a5c70a815b19250256000832706f21acc003832d0e5e3f1c03889130d820214358906b0c0627e404a882701330a5c6e4814b192502562928923070e173a038c085064e0c6c359832d0dd20004003906b042201c41bb837d06be399c39787451f8e013c491860313f200fc09d814c80e3084404283270d621acc1968001000e41ac3608267012a0b4c1b983110172215c7928565179e11045d488270a1a00546c189f900e1025619683270d820214359826f04ce08443588001000e41ac1bc872f01ee3f1c188804f05aa248c5d48015237a0f2a042c001000e021404383270d660cb41be873d0e5e02261188fc6810b0bd40008007010e41ac44b81b6805f001c36085251a4600362928547055900060068001005e29b4042830308563f4c3eb80eb0a8a359c30e81fb1de9021600390a914da1b3404280070d9a42a4603831d0d663e241a7808906fa0ddc3eb80d30382056440d4089800e42a47c4834f061a0d2a042ccb90cee1fda017c00d000e1b3401786cb0bd23c9c28780010bfa0224042839b19721fdc5328cc5041a0854126831500a60df41bb823515b6074459b835f0cce1b842aa80950132040435d80ab022224f47c9411182ea0d1c56e40ab8cd624fc37b409981562b8a04ac09506b2044419f87470e961eac3be87a90b7615f43f98b95172618ec4bf409595b6025404c8113025228b43548a2a82530d1c7c18812822719ac51b411186b2098c33586f682031d7c2278ad281572b844ad8d0515a102663af844f144902565118a290a3a24ea044c4e5043218d48488cdf01550216003800d0d9600bc2fe8f27000234541b4836b010a0df439e823513021c34121844d120a) (ReplayFast.packedGroup 6 0x2aa48d68119000245b404286cb1e4e3444297824d064e093c01a828b8b1a161c46940718d460ed4578404d8da61b543508071159601345674085869a01e403a8b29010a2be43f58b73074a4202141c329024e048488586c105063c9c266852b0d6a031c05f816d1fcd0a0e88586c1064e083406f800100f20d341248b291f962be2125d0ab0002092a13fc8c71ddd09f6103882904ef0bac1024275819603f47b3826d02f109ce25a86a684df01e45948b2b15f22c245648b1916420e942d086c5062e12c428f846884db12f45da41cd849208fa08bc1cd022e060e05682c4800b060c8ca800483a7261c4b0897912fa262c4c281d30d8a0c5c258872684cf2d9c5a68b7917462e845c384031fd616943bf87790f8e1e3430690c12249097e17f86331b0e016c0f88690847b14cc12f4131847a10dc098425f84920eb43c8810b1da9095e0798a1f12e62be45888ac916320d14596424d8b121c0a112c225165d092e50f897315f22f645844247965217ac595424583d21ae44588bc8848715ac1b8423f8d721fa43d98af91c06145c2d18ba684771b543688aec84730ef468541bd965e2ca40de8b2a846f3c1c11486e2846b0dc447440ef8c961a4c077862080070dc400182c4833b43fc0ce4231a30a1a6c37141c99eca3e840e486e6844b2ca428a8b2b15f20c14584417b82f6071c0e486e4834b3c6c2f3411385de09cc0d28123003235ec2088113138106962a881a51a6504ee616803d02750886209865f0c41044631781110c4e188c00a8bac83cb07943e8875a843f3d7c6874217824e255c54b415b8d82030c0ad42118b4217220b3c6590b4e1b84371812f1e4a15ac2f3837107760b640b3415b80021544712815a825f19648d582e90dc5002e316865900160eec19e40df8c9604bc37040c38c5a3bfa055c1f706de22941b6864b0c561ba408187ff0d82243424a85530332037c06180aa841f16b432c8d4b0bce090c2ef42098c5a2f2a016c4b5005a2a5c3a640f381e6287a103cac10412081675380cb122d03a6074897283ff30fc49083eb1239032e065827f11a106f65968295143d01361d28e4320c900e63e68a19009a25ba017c039005e28d202bc4d70379011e0ce804700ad07d62a6848683e728645d288b120fe2e5a0d6c1ad02163b420c7c18f143d06f661885f283171fa444d818a811b14ac04641bb95ce098c51941b98be207a458786a316c104ee2fd813a8143028402b41b7989a053c0af8d8a836b22b46bf41ab8b2623520acc159167e0952043c159010e0b7c129419f863617ec067419d863a015c03b91270143028405c8fa0819f04ec44080cf0019063e1ac8ac88317282c14c8ba6830317d455d417f96da340c56b417d8d66344a0bac009027505967d090fc8227009c012838d0226086447d81c50351056e61b804f8b5a0914027415985aa0c4a0a6c2b5033a1c620a3c15d049e05341f081471da60f6c765414d829a1f9a041c0830b7505361eb8ed107ba3b220a3c3e707aa3b8a041c0831cfe0e943ce41438db60ad2088d1d70561042e085811116cd04ce3fd909d026504fe2d08b028277096c50a825682672db45a9827716f904a6085811d9d9a38845d341138c5a413c2ae862082230e7c1d18b4c82170e841d18b388207184c34740a786521ac435986c109ba042c36d80a7116d04062e1813c81e70d744b940e983aa2c82071c0cb0172021a06fc5c30271034e06580990bf628ba067c0bb04790026360800d1f4a03cc05d8008818742a429b40778632203c122807681671ae47ea40b18796416c48280cf164902ae61780e4814b2c9c2458af48133032c05c83128113047412940878626470a042c97915ae289c59c8b5b16b2022c0b48cda810716ec61e83a5169d01f631b890e802f01e435c80170fd21ecc61e8b7b1736155c5c4407b8cbe10b203cc6d30daa2b7a00bc7e91f26005c3d98e7f172d01de358804f101d01c636986d515b1017635981cf1125013e208904e809b1ebc73f403996d2147c5cd402f930e2da45c4835d068500864c68b6f171e2bbc38b8b9e802f2e6c5748a3506b23e4a006cef91e5a00f41964009855e0adc31781ba800f00f40264001800e000478f801706f9001e000832d1f7e0df40008ded06590006000800700121c7435b8fcf20d63fec360873504be039c0068021122601dc180882f0c060f04042817c80431b047fd8fcf04be1adc169854b03c20c4407d8b70801b00040048fcf0d6e0b4c0038ffb186e28ec01284bb01a204e42b183c10a1900260008007001a002480b8c448013003400080070d8200247498f270d96476425083ad004201f403c80b5017e03040618087114a156478b8833005e03a4157801f21fe0c9411f402f800e0024000800d0d8247647498021005e021c05a80bf018603044198373075a0172017c00d0042021c4528559000e0004360800923b23c5c03c807d00f63a4c1d684a10d963c9c0cf91a3056a0c9411f80348043000400380091d26003436091d9075a1b2c03b8039004e009400a84bb0bfa1f941e2865b20aa11e41124009801a000400386c1005e003c01080b50186021c62380090c060ecc151402f801a00040038077004e009400a804f063244343ff90f5005e14dc04189f911f6407422080b2809f000400680770072013c038837c80ef))))) (q (q (q (ReplayFast.packedGroup 6 0x229a026c0030a960004360832d064e2f0c091811f063604c44538089049a1c0c1a48705075a3efc68b815c808f18dc39a400f8d8202a402380c700060004007821922161e7c3178bc30d661ac4091829b186e08840cf818509420eb40048a11029a0a8446d8b7f0c721a6c02688bb15e62bdc83b8af0809b22ec57a400f800601f406683ad018e1b2c2508051023e048c02380010d8206140078215064a093c0ab8c37111e02d405f81ed0069003e023807d0006014408f8001113a061403d8f270a1e031c36584a10bd2048c08c80cd0d820c9c35986b1063604c404f80890db622dc11882410c72013420a838f01ba1554007404d943a2b0c2749077142d003e0268071001e2e545a58b651f1a2e12007c00f19f22f140a48bbe81131b7404481a2813f1c2c0f680f71e5e094a03ec0c7019a036a028c003008e031c00086c106520cb435986b1063a01f436d88b7013e1b2c03d841511120e3c12784a101ba414402840dd8dca0174162409f819a031c04f40db875a128458785370359033600181250a9e01f2063c0030a961b04023906b00021cd4792856500f618bc330860f115e01f442389c70f9e048c44e81aa808f1b0402380a981be0216885818104bd011e0428047002f41c400b40858006152c36087350c5e01f408f8123121a011c000916d010a0c9c18d88a7026202240d1824d1e4e067a044c03b19ee094a042c0030d821cd400083ad047a1b2c7938d11049e229c12681ab006901f6194832d043a0672023c003178604944288c470a9e0864194917b008d003e2458abc8007000c3748215114a1ffc10e800f05760c64885820515821b040ab86b517d2186c30b8f25121d003e00187ff0dd2085410e831922160814007807d15821b04793852f1e4e2ea430d861701521b8203ec319114a1b0409086ab01b5003e007807d0aa61b6c00186e9042a0c6488587ff040a2b0413c821d047a25ec325835102060dbc24f407d801e1b6c001831922161ba400082150ffe081410e88a502422fa426c854709aa031c0f4822102020f3c0728c2f028d003e00186e9001e0c6488582150ffe0814360890d0479003e360800306321ba410e88a5042a1aac88587ff040a048406d40058d72062a001c00522160c6c03e80030dde361a001c07d000a442c18d86b30f3e086400180010d8201a40988ac50012094c00782ef05fa23a446383710dc203345af40698f3e442c10c806880fb001488586b10f3e086400180010c5e044413881f700d202142fd807c810b41ac2a9871880fb0014885831b0d6608640ba40698d9a0212006cf43025100161258005001a1b0406f90a90002079409f85ed174e2da45c48b5109862e6a002c00d0496000c36080df000a414c79280010d823d0456282eb0172087401e813101110016001800d0d82037c854824b02160eb42b2905302f600047a0870303a602e40518004801b037400186cd00d20034360807c839b00f40c4402980523cb41cc80b909f60b120c4c13101c6094c162856d16be375c37140dd80d208ec000834d039a0792034c0030496000411f86cb00f601a40c28c310796000400681e9075a128406e8034809b1a7c02641859f8a041423140dd807a093c61640698002029c000823f0d9603740018001001a092c11f817b1e4e143c36585e903d20eb4250834d03120cb410690ab04de00140c284ff00d109be4b4896522be258a125c00300021b3411fc34d00f22ca4595855b15f10036001905300023d0405c906b001a034a100c10b165208ec11f83370bda2da20fbc64b109a07da0f2c34d169a2e8c5738985170e06ec0b484030d3106264b68b011636062457a41bb83762e8a09fcadb069a08fa06bc6e111c61b8a038c6a300e22c1a053c6d30daa2afa038c0710d4604fa00bc3ad223214b425081ac8007005c0019071013f00041374003814e45b4000801703d2000c093809f21523c9c68884a109ae0a7c7968034813f049c00082570432442c18d809f033d029e000801703d2000c06b86cb1e4e226405340d78f3e000412b401781ae3c9c00b83ad000642a468880010d822264126828b03ca2b1401e803483cb000406b80ff9e4e093444c80a70d950376127832c81af005c001800101ae046412b8219185a010c100822481af0004001879f04ad005e0008547002e2814836800304ad005e83680170432442c3cf8085824e067a00bc0030d8218dc5e840038506092c192831d002e04ac01e8043010a03fc17e82ef0c5e0ad4100800f18621b043588827027a00040f28003019a0f442528034810b0a0c1258001064a0c6c18e8017025600f421480e301ae010c36086b1104e046409e80851e4e344429782c5049a15a406e803484971e7c00b82a3065a41c412540879e5a021a151c2830f3e005c18e813d00020cb412586cb1e4e093c123c24d1191005e141831b00021b0400b90a91e4e14ac0988247064a049c26a86dd0c5e0a7c796808704a62ee4371429f817202f447c42478002005c793852b03d20a0c365831d027a029e196824f1191005e1418017064a049c0538a8b033d029e00b8283064a049c214819e802f0a0c18d86b300021e7c1a68429065a0834053850f053e2ca4597824701d2005a14fc34d00f2151c12484e115fa2ca211ec5fb04790a0e194828318620ebc360910b01be) (ReplayFast.packedGroup 6 0x42a483580010d963c9c2d785e9049e331428785d7088207a42868555006e00f42bc804d00721e8a026c57900de1e8c76d8b00807b120c01a4037962625ac57f8b1b21722f72016c0050d9a003a00bc005001e1b3479380171862046428786cb0bd242a4835800300021b040c2802d041a086410e834d158a04ac5d4862d016212f42cf850d0aaa029c01b80b3009900de5838ac712e22c5c38b8b1e805b00140078f270d9a005c0c28c3100ae000483581e90d96000c01686351422021412881c51b0600d2016c005001e1b3400b82eb21520004360802d039a2b12016c005001e3c9c366801705d604c40c28c3100ae000483581e92152000c31680b1185a00f40718253058a03d401a4017800a0004007906b1e4e07a436590a9065a093c00b882309fa232200bc32d043a0854002879f001e3c9c36690a920d6000c00086c10c5a013c029817b006e150c03b84bd022e1ad2007c0170ffe1ba410a83192216229400186c10eda16bc0078f671002041c062806d10c200b41db8ac0809b286458d8b01091e01ba016c29300aa113200bc003002e154400280010d8242a47938d1101b2241c2438823005a048c08f88990a5e09342c388a71eea068c7968043889200d2016c001000a000c00b85511e4e0364194831d0a5e093445381a0802f001479380170a5e0004002800f2152208c00b8f2700061b042c3802d011a2b14618804319e100b600080ff0009005e0028f272152000c00086c10a9a41b442f802d002e04840938057099a013419283e310c2035c14f809d21ce1132026c00500023c9c0168017024e000c2a6885f20da42a4193831b01ae0a7c043402d817e1d6416240178b6e000a007c0051e4e000c36080c303ea14ba002c0050632442c00180050d82003c3e289ff0632005c13b87fe802f001400780030f8a0d4c055400f800a0c648858003001e154400b800506321b0401680fd065244340918068805b1b04204400f800a43d400080f3002e001400186c1005a01340618b2116122c640078928809b0c6400180010d820134038821504e901c618c8277103901362a48bae805b005c002831900061b0425a86b5041209b42bf820702f2207410a80ca802f001418c910b000206f400b86c10812000a00bc0010d82000c061802c800b005c001804d19ae0012034c1ef0d4a2dc42fd903d0cfe3efc33740058002000c002891f009a06f2028c4af062e2e62026c00500061b04061815b00021544712821919be026c0d481130519005e0018cc90009004e01380c4800b000c0098631000a08648858d8705fe1ac418d841d01de0ada002c013002e000402680690009013600080510006013431886c10c9607dc82680bb05ee1a4c219890c800b2ca45848079069a0e8c59585ed000901a600987c50005004e00986c1000618d477f807100d2442c18d879f043204ea038c0010f3e442c18d821922da07a40388c2d0a620eaa038c0030c6a0a6c29a8216805f2dcc263402180422ca429b81b8805b092403840138002005c0168013041a01f403a834d00f20084594802f01072c143fd407da0a601f47a04013805a005c000834d0026020a042c2eb000204c45bf86e3185a0dc4169803d04a5020e12485fb0a6e2c3c5e98b2903720082009cf2520a63d0405c80d30bf63cb40098158805b005c000834d0006215c25a82490bf601e412287fb0f5602141068215010600b428781f3187a2caa042c6c1065a049c4408f9b019d01c60f480e900e1005e0008016810702d40608ef9108101f605c8ef901a501c62fd853516ee386a028c2370b2207da026cf2520a6159432b83710382140a014c523126d005e588851b00f22ca45958b1115922c6435c86c50b4204dc1de83170c7d003e4b9811b161100362d680fc8007003c001800d0ffe047c08c86e9041a0c6488588a5186e443400086c1072e42a409c801720d6055c07e40179a963c9c28786cb0bd2005c39a86370b5a1ad425683ad0052013408a8082809b2bec58190d115e100a65808b15161a2c8c57a80a50471003e001800d0ffe047c374821d042a0c6488588a5186e1b041cb8139001e0aec0ab8d4b01fa1594286400f801a0c6488587ff0232000c88686c1001e03f439a82670c6e1e4404b400f800600343ff8119221a0004112831922164434360862b0e6a02aa006c00f00060004006821922161e7c04286b306360024377813104a6053415582ef11d20dc471e81c72345003600680030d82003c85486370dba023c3658f270e6a12840268029049e01441928199030a025401a4051801a000c360800f215218dc36e808f222a1cd4793800106520c7444e805111ea30da028c17d1a3a0f043708fef0ccd00a6006804d00061b0400790a90c6e1b7404791151e4e000419683270246047c35986b1063606241328028809b003400186c1001e42a431b86dd0a9e1cd4838400d8002003c028820d009a01d4594823b031e0032026c04d00a20874001812510a2153c13980a122610136028804d041a003c11d8001031e2ca435c800316ee14d4147810b02650146026800f000600041968bc30232063c5878200809b1b040018735001e013410e863700a204940388f2520a615948e086570cfa05b4423407182323e1410683ad0f22042c2998e8302fe06ec3e4811c80a3152c1949127063a)) (q (ReplayFast.packedGroup 6 0x1de620807680f71b2c00740778d96003c2b48e0e801f003c52f40698d7e01bc03b86e510720dac1b4807b0cc601a409c810f04d901de31c855500ed006e00d906881cb278c0018a768097012c485908280c7041403140e389ee1fc206fc62f1af609ec310917503490376117813081b706a4305873881af035c59540d98696192c2a240d780022aca069c61f02aa1caa067c9a900022712031c4d7210500960548713079a3794012813d00c5033655185eb1539028635c80a0819717c42f78aa6810b021455640c78dc6414c38582df03ce1b8c0ee81d70caa00ac47440c59a92353c1448d528187364c6d682891b6503064d9876280ab015451d8b0a817f04942db40bd8bf200c205ac0ad016a1b9205dc1fb044e000c6d44045808a3d5c11140b9817602e41b840b58396060a059c13503f902c60e081c30dc9027e04f89ca815f02ec75740ab8ac245ac37140a9879e0f3405e91ae8137026c1e640a7800617f2052c297110901d62f7807481431aec53c409f8746270a047c7610f46023a04ec7c51349026e0ca8390813317c45e340978d7a030a04ac8610835024e31680bd081e124c228408f8a4201b6247806c81131ee410840878742140428b4085957217ac559407d8e36292a03cca0906b2292a03bc48f0af244cc339407596861edc0b1406d8f760ffa030c09b0c5a42442a8806d1bd5017602e806080e301ec436406f997a1b82034c4b504fd01760eb81dd0c5a3dbc02e886c80c343ec030862d06f23dbc1b3836b00d2024c02e871080d315440348d3280db07740eb863501360bec848873904e2034420789c1015e20846bd906880d321640d1406786d6139a02ec62d0056473202cc48f1891015680b87311fa610ac32681e300cd014e2fa8030809f218c4d0404d8c5617d4493404780063482021d0eb111500f636984ec807317c429f403799ba455431c8902805f29dc533839f206500b63f185048057198432f80d0804f04dc6ed40219d76412c08640098d8e002200ec001001d005e31d840320f5004e00184f918c9003e00189d0801b18ac76e400b8c5e196438791ab0dc611dc1b5857080131ff4856400580b22f82001c6c10006001418c800b0a22229461b80050632002c004910b000a0c6436080030a22229413e85a7138e0312005c6c1000a000c18c8009114a002c16b86b5023e049410f84bf2216003c002800d01f9003e002831900061b0410786e8801b1b040028319000621840138397114a0c2c39a8853001e083c006400f8dd20012006cea70c6e064c149844c80170024001800506321b040058c3105d63cdc35a85a722160812005c6c10006001445283190012049c0908013163900263ff80058006382c001800b0002003c002910b0d66002400b800d115e007461b400d801e001488580170012000400186b1001a01e401c8020802f000400186b1001a0c6c10c800b0d823c948298565006e465c7a081c1122602e400b88d304ba050a004c0010006001488586b1001a0c7418d86b30432003c03c800b10ae0494004803903d222bc5978b29198e00ac35c8cc10fd6135c3b9905508021eb457c8cdf081a12a407481fe800b002c00180010d820014016802f115e30dc0268510805f0014021802d8002000c0058005005a063c0078079024e00bc4578a1f165e1ac4407802b19822ca426b86b920aa2b243fa87eb08021f043b987ad15f2013c3928b2c800b002c00180011e4a414c0b3863906be0012007c00b0006000401e800f008e22bc61b8329009b14dc6604047807a003c3cf80438002000c005802d00f2063c010400f8f3e002c001800103223c948298f4102da072c04c81c7001e0c7402e83c50ba217742a18254801f000c360832b042a0874007403d8f3e002c001800110ae00b401e818f00f22ca435c87fb0f562cbc2f88b2d0b460a64701839b19f62be201ec00b0006000432c812f02de2234666821d065900be005800300021b0425a8121024e43344578b1c805b17d441b8f9d238215bc1b880bb03e221dc3294017a0a6039c39a400f859206ca005c0031c160004005800311fa2cbc00b800f115e30dc0168b2d16122dcc88c8541165100b600186591af6036a00bc00b001e14d4147400f8002002c03c803916521ae43fa878d159225cc5888b2112022c62005c003001e005c66480751226002c11d8001031e2ca45888ac9165a082c18b81d8802f000c686800f1226002c000817b046e287c4b98b1115922c6459681690de5003e0008003002e086401b802d1786003c594402d802e00043cf8119005a00bc01cc97306b62b22017c079161201d43f58781021600ba01bc65904f646ac3718271048500b600b910b0002000c29d83150d822f445948b2f0c5e17c457c83a1005a1ae44b38b19165a1b1c2598186805b0a6459640178002000c29d86c102ce011c000800302ce095a007c23b15f22c445648b19165a145458486c7045900362fa88371f3a194417485e0800b063c50f8b2915921604596400380021b040018005001e41ac00b85511c4a30dc01683192282442c006402d800a005c00080030aa2003c8358e25186e005401290a90d823c9c4838487104615bc27e8d1d046a02ec0f68f231e5a010c0b240178d82005c002800f0632229437482150ffe087415d86b50b3e00b408c820d2216) (ReplayFast.packedGroup 6 0x2a4403f80e50e2a0242015ca5500562a8c0198a9f0bde2a9454e85a10076143c01686cd01ca0e8c2da87b50f0240ca016ca9d0076143c0198a9f0b4200ac55185ef10e62a141de81371a22215444c802d073602042da80731a5100b60138aa5005a36fc1d08a670676252c548817b02d235da01dcf27154900ce55280319c1626b2016c9ad154a382c54e802b1546280406a8295153d00ae55289ad0bf20102013ca41000626f2011ce1d0655008677990ac801f408c3a78516800f2334830837a800b003c05480031106003c00285e9155a426400382fb2362292c0108053112e2ae455285230d5200a454080e70d7e2fcc2a7815114e2212c03483a101aa2a3c0848a9a8043003c0038bbd06d203840e082fb2362000c84c8aad000a17a444180d70b4200843178027005a05440118bb3005629c4540911f00de02dc547402d8006292c36a82fb1eaa01f40f3870d01f21e94006820d01062ae2013c021001e001c5de836901c207040028003110601542fd40218006001c0028883001e2ef41b480e103820bec8d885fb0c6628441098285056603ac273400780062ab400380d50b46282484c800f10c6292c03c8ea1062e0082003c0032132003c441802701ae0134003886323562ae452580790aaa225c55280290a46039c83c803e804f001400785bd004e0df400783090bf5009e001800f1106009c55c8309001a18ac07c806706ed009e00285bd0cd217ea008c35904c60c5c36285a50c760af43d88290800b0014020802d001e000c4418031061228248d8805b171a2f6c621829d01e20d2c54788cd026e1464008863106ee00ec11490290065004602d81f1050214d46d5400580062ae455685f10009001e36a8863149500160018aad0022035c020802d000a29c4013800700ee07440208ab9005a12d4291848f00861cbc0df8d3102720e6c087816f01aa066c2c14043896a01740218f2f1f7e06c202ed0851bf60f1c28640439bb6052c65840078006001453880271572003c020805d096a123c02181eb000e07ac69890190281010e0018ab90082004406b8027000a29c42a6848f0a461afc441800f00c602b4794804280c700b47758d6f203a110202ec003008200b454785190a6a0172030d16d228a05c2013c003155a2ae4020848f004d01760db916d1add009e0168003223e2a0455c8041004e07448e74027805a000c88f8ab90022035c0078041004e0df41718b74804f15540018883001e0df417d8042800b000c00280411572123420f8aad005a009c0018ab9008212340a4815302be107c01684a107423bac6ed8d6d00c63b4a013c4a11c3100160208ab903a201745f087a3157200b420f800f00c207742508041091a074402e80050c72003c44186e100de45fc0138a8e80c3010455c848d03a201745f087a70de219e41719099001e039c43c91b1149501762918040802301040018ab91106003c01685bd0d8a2ab484c808510c6292c18b801105f603845de81d106d60da45179153004629c4246805d0d7e153c42580d50c76254400287db0fb2143c3d786ea80bb2a0488f885d1a49008e17d80030b7e06a439c806104260a12008c003001e218c52586d521322ab40208a0900f20044011837d05c6220c14a88f701aa123401fc05d14e1008e01480e68023000c007886314962ab484c86c500220dac0e181bf03ae1b9c06080e70c7208ac43c80888023000c00785bd10c601e45048a4b0daa4264556802d00220da41b98a2f22a6008c12a820d0105008e0328d79237e00fc0618197028a0312008c003001e0104441802d0022008c03bca8f119a04dc28c85351bbd008e06388c501ba03c451740118006030409c8023002223142d84041805a1b2c552800313e100b604d807b223a220c03d911d0136003c4db8a3b00ee00b43f78f2d201a010437a8a81011602645db83a31559022e03d911d0136003c4db8a3b0fde4034540852100ee3e9407686f51e5a010477c80e714e20e7c0458bb71aba28240708bbd05f60abc3d28593031a02540d3402d80f6447404d800f136e28ec03b8093014603845de82fb03b6096412d81f9086e08cc10d80d10ac60f1c236802d075a09a2049c07b223a026c00789b7147601dc04980e1177a0bec78181db04b2096c0fc8437046603441498563078e11b47e3866f204204e2049c0ef01d244745568ab90be2024c47781db06f2072c0f540938a92158c049846d153603548718a8081df28ec1be837704b2096c0ed82dd1af207e4068829322d20f1c33740998a92121c101852101aa2ae404c8aac8147282407380a314e2022c07680ef201a24440a7816108822f5a077c0ed201a1494488844117da052c67640ed8dea2f5204dc07b223a007203dc07b0002026c365807b1106225c4db40e986121b2204dc6cb00f6026c054c001136d026e3658003151e04dc06b807701ce01ec28d83bd01d2151c04d80ed015205540778ab9221e374481c8c9e81df000c0188309188628243648fa5207229c40458ce681db01dc00180d7151e0ef40748547013645b485e8dd08153035c0018a8f077a02a46b18c43010903a629986f5025a00946b040e792aa000c49a40a9815240e4694407780f601dc2a586b71f9e07847fd82d301ce383c0e780d101da068c44f86df21f60722073c6b71f9e3fec03b80fb1055))) (q (q (ReplayFast.packedGroup 6 0x146c1de8137003200e452740198a56320c0128dcc801f007c0078005012e002a007c00500163c9c2958041003a17e42f4906b001e2aac5438a7905e629a2007c005001614ac287801d008217e483585a1001e00645398a63005e0c1200cc03900322982007ca7f151a003c537401f800a002c793852b0082143c00e86c50bf217a483580d510c6007c0158021149229fc2558317004500ae51f8a8314e60c5c25880238746010a010c63b0d8a0ef409b81630f721efc3d787c30f1642bc33a84f109e614e453a401f8b4a1b4405086c514862aac543805114f1007602080050bee29644318041000a17dc5228a591e4e002c2f4906b15121b1c55385f90a5629ec1d184af062e010c06a8ab10a3621ec51d809714d60eb4245885d07f61d841dc83ff1a1a21b462080328037205c1d1808e80330e8428b89eb006100561bb915906f9004e2918058801b1b3453040098d7226ba001d0db004214f40044001803a004c793801b003e0124192800100060054560858f01760a9438c4003800222943b6801b003e0074360801320d641b405980031fbe3434365800d00322cec2fe891306c2077c01140018036007c00e86c1002641ac83680b300023c9c001824d002a152c08f88a7008a068a00ac01b003e0124009801d00063f7c8358d0d20da1b2c793800d0d8230c45d4812b204217f400a85cb006a161c370401f8dd240fc0098003003a41b40008f27049a006c7ef906b1a1a1b044e388a70056209c00f402b8026000c00e801b1fbe41b48358d0d00023c9c12680230a9227340d18449003f027c442401b865a007400980011e4e1ffc126906b1a1a1b2c7b088c8802b174481a86e08027005400e86cb003600ac00080130bd2007c287800d0006009c2478047127220b44e589b90d72451c4988125017e012e250816a808f123c04f804700da0ffc3d181550ef613244e140478ec2270c40b89ca8057000c7b08fdf0659007e00180011391006e00e86cb001a029a00acf2700390036023801d1f12000c0558001001a004e00e8f27016a06143ff400d801a247c00e80010036005424191c100260eb47c48003003e008e1d680a4803f00743658f270162007c68e886700b5006e0068013003641c400e401b801a247c00e86cb00260eb400a84831f123c9c360906b0a9634447bc806100ba1b82006c01d1e4e0004011801b0056019400e86cb0046006c793800100ae003426b805e801b0054241800d003a1b2c011801b0736018c2f480010006378c4f2829913cd00ae00e802300363c9c00085290a4e0eb4318804a804700747c486cb1e4e00ac18c80231a2219fc02d402b802a120c00e8f27000200ac00e8f891e4e0004688867f09fe0f2c294852700cd018e00e8f271f12000426080631a2219fc27f83cb0a52019e618840a80c7007479380010046006c031906b00cb34340468246809740841d6801d00963c9a031c4c1003a008c1d686312042006c79380010097012c02fc0b50815015e34186e305a6334a015c0b5006a09340f44023800600747c48015090602ac000802320d6343400f402383d205dc0ff4015802a007436586810dc23c9c2c386e3039e00040018fd922ee02b4011801b19a602bc48f80571191008e00e8f27002a000c8bb80010d961a0437086e3039e3f642c38f891a3a02ac0568885004600ac0da40238002000c4e5817707460e84009891f13a5005600e8f891e4e000c01180151a3a02ac0568047003d01762c48034802b007436586e10cf641740118f891e4e000400a83190ffe16bc38c805b0882011c01a81990b1e07a202dc6c101c6344200ac003003a3e243728023000202e416280b103960054366805a802b00740008f8900461b2c37080030dca02e416280b10396017479386c100d614bc01a85d71b0600540b58885175220f414b405d803a000c835805b80d6344401a4023803a000402e86e500360b1405881cb004641b428183ac80371b0418c86e919723d7c00d4023803a1b2c02e86e10cf63e243568f270d82016c1d690210a5e012c479802280bb00747938003112a02b402d83ad204218c4025816a80b700747938003112a135c0b5402f82aa00ba02ac28716ba0d6462a8a4517660d9c06481730d9a3f9a029cf27154e032c287804da2521312021c6b9030d00fe7d580d8807717b404340378bde2d0a004c6d3001100ce02f8454806317bc529402f8be23422016c5211a0900ae0a58584804f273c00089b480172a940158a5500162a8c05e89ac80172954015802d01aa18bc0058749005e2a7c2d38aa51c16119c32c870f2356009c06f9163062e06bc19d8642805f2a9433485bd094e2954015800b0e9221cc5de835f10aa3c9c013850f005e252c321834102d22a42017c00b0efe00ac01680d50c5e0cec5d9802e80172a9454e802b005a035401990ed01ca09ac3d98031074600ac3178a5510e616ec46b820d153e002c32c870f00de10e482f4033953a299c015802d01aa18bc01886f10ee21ecc70183a10b3e00da016ca9d0cd2168c55286bd005a2a1401880330076299c6868137091612841d0851b0c1237646e1805f010205aa01dc07f005500ce0198a84806319a40668031153d00ce21780e4805b2a942d185f1005a299c24583a11c061ed43b286cd01ca1c545e3815507fd00b62f886bd0056) (ReplayFast.packedGroup 5 0x218c524800b0676254c0048a8d0d9a29fc38b8a988013002c001800510c6292418b80071556382c55885a10d7200f454c4003800a001c7058003154e002c4318a43001234446868a87026e0ef40078bbb00522532004c003000a218c52183170daa001c36585e91c162a9c3628f270a1e002c36680a100123ecc27540098d9a29e4050886314861b547058aa710ea05440388a9301aa12c42d29043006d000e00580051e4e143c0038e0b0d7a1ae436588630bd2123c00d80030d9a28f453d886b0daa00a42d084eb128a27ec0a891d900e229d4006801701a9000e0058007000a123c36585e910c6382c79385730a5e3444686800902a2153c001886f151228fc43686c50b42310400980d5002200dc31d826080271b5419d826b14c627f41ac855a8023168451f80d50c7600441da8ddd13fa298c17d80da8007001c00288631c16002c09b800f148a001c0028e0b0d72002c36a8317002603542d180031529004e2a78e0b0ae60cec1358a6b14060154029400f891e15cc1de80751b96035419d84a08013001468680071c16344400588630d720024007894f1286168418b803d1291003e09b800b091e15cc0ea8029148a0ef46e589811b0100260058947005228fa003c005001e009c00580131352268c2b98f270a5e001c2a789af0be20024287886313420c5c00a80d50b46000c4d5401593421b548ae826b134a263c02640138016003c01380050d9a1b2c4d385e9003626ba007c007000a3c9c287800b1f1226c44d785ed0b42003c06786cd134e034c4d2833b01aa459c4d5400f9f1226c401d883d1349001e4968005001e001c7c489b1135e17b40028f8913623c9c287800b0b42004c4d2803b01a6033c36689a6802700144d18f27001615cc2a689a70a5e00b401f80d4800f26bc496800b004e004c3d386f1091e003c00289a31e4e15cc2f8801b063e269c17186cd0a9a135400a80070095003e49689a3001600640078026803326bc0028f891362006406a892d001617b401689a70d9a26a401d809c803b098c6d24019925a001435e890d004e002c4d1800f801200a4027400b800a002c020906b0bd2003c4d48f27026e1b1c287852b134e12bc00c89b1135e00743c284ef0aaa007c3bf87b3104a46ac06a401f801e00140058f270a56269c4d7906b204626a200ec00f000a26bc0058f270a56269c287906b135201042f487af0ef621744128323134a035419d892c80330014005906b001e26a4793852b134e12bc28786c7026e0ef427887850f121dec3de8323225a24b44d2854b067603548698163004d003e0208005001641ac2fc85f7003a003c52e8a5714a2)) (q (ReplayFast.packedGroup 2 0x1c00580050d9617dc52b803b14b1000e0028f270a1e001c705800b00062aac55885a10d9617a40048a6f0076034c54686cd14fd002600380050006218c5248e0b15622aac793800b0ae6002406a800d151a3444686852f026e0ef42a684e5140e08dc00e400d8d9617a43668a7f22ce2a62004c003000a) (q (ReplayFast.packedGroup 1 0xc52e8007000a295c3548a4f0d961b342fb8a5114b201d410480d48013000c0048a51000a000c52e800b0d961b342f48a4f0036295a004c003149a) (ReplayFast.packedGroup 0 0x1000e001485480090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31705 : (runProg 6 (evenMask 217) (s31705,get4 s31705 0) p31705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [57] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h36 h46 h54 h64 h76 h91 h94 h100 h109 h114 h123 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u26 := (R u28 (R u27 (R u12 Z1397 12) 27) 28)
  have u32 := (R u28 (R u27 (R u12 Z1400 12) 27) 28)
  have u20 := (R u28 (R u27 (R u12 Z1402 12) 27) 28)
  have u60 := (R u28 (R u27 (R u12 Z1404 12) 27) 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31705 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z5201 u26 26),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z6743,Z1871,Z1871⟩,⟨(R Z2717 u100 100),Z7385,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨Z247,(R (R Z4306 u26 26) u60 60),Z247,Z247⟩,⟨Z1073,(R (R Z5380 u26 26) u60 60),Z1073,Z1073⟩,⟨Z2024,Z6849,Z2024,Z2024⟩,⟨Z2910,Z7662,Z2910,Z2910⟩⟩,⟨⟨(R u1 Z392 1),(R Z4650 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,(R (R Z5611 u32 32) u114 114),Z1222,Z1222⟩,⟨Z2226,Z6940,Z2226,Z2226⟩,Z3385⟩,⟨⟨Z652,Z5038,Z652,Z652⟩,⟨(R u1 Z1663 1),(R Z5818 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2479 u64 64),Z7195,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4114 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z912 u114 114),(R Z5266 u60 60),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1925,Z6761,Z1925,Z1925⟩,⟨(R Z2766 u125 125),Z7506,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z296,(R Z4441 u32 32),Z296,Z296⟩,⟨Z1105,(R Z5399 u26 26),Z1105,Z1105⟩,⟨(R Z2077 u100 100),Z6868,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2943 57),Z7707,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z476,Z4712,Z476,Z476⟩,⟨(R u121 Z1280 121),(R (R Z5636 u32 32) u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u36 (R u12 Z2257 12) 36),Z7022,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,Z3498⟩,⟨⟨(R Z701 u94 94),(R (R Z5074 u20 20) u26 26),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u36 Z1724 36),(R (R Z5855 u60 60) u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u57 Z2509 57),Z7227,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4177 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z999,(R Z5333 u26 26),Z999,Z999⟩,⟨Z1963,Z6789,Z1963,Z1963⟩,⟨Z2848,Z7570,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z325 71),Z4536,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R Z5514 u32 32),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z6887,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7785,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4935 u60 60),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1470,(R (R Z5730 u60 60) u109 109),Z1470,Z1470⟩,⟨(R Z2318 u46 46),Z7075,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3550⟩,⟨⟨(R u71 Z739 71),(R (R Z5116 u20 20) u32 32),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1802,Z6245,Z1802,Z1802⟩,⟨Z2620,Z7266,Z2620,Z2620⟩,Z3801⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4244,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z1028,(R Z5363 u26 26),Z1028,Z1028⟩,⟨(R u7 Z1990 7),Z6815,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2866 127),Z7613,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4594,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z5566 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2187,Z6905,Z2187,Z2187⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7823,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z4977 u60 60),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5772 u60 60),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R Z2427 u63 63),Z7154,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3653⟩,⟨⟨Z800,(R (R Z5146 u20 20) u60 60),Z800,Z800⟩,⟨(R u36 Z1826 36),Z6719,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2661 u123 123),Z7294,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4058 u26 26),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R (R Z5206 u26 26) u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1895,Z6747,Z1895,Z1895⟩,⟨(R Z2740 u54 54),Z7428,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z265,Z4384,Z265,Z265⟩,⟨Z1077,(R Z5385 u26 26),Z1077,Z1077⟩,⟨(R u36 Z2041 36),Z6856,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2917,Z7667,Z2917,Z2917⟩⟩,⟨⟨(R u65 Z421 65),(R Z4666 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1226,(R (R Z5615 u32 32) u60 60),Z1226,Z1226⟩,⟨(R Z2239 u123 123),Z6957,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3415⟩,⟨⟨Z663,Z5051,Z663,Z663⟩,⟨(R u65 Z1692 65),(R (R Z5830 u60 60) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,Z7199,Z2487,Z2487⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4136 u20 20),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z916 u114 114),(R Z5285 u109 109),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6766,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),Z7516,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4457 u32 32),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1115,(R (R Z5404 u26 26) u114 114),Z1115,Z1115⟩,⟨(R Z2081 u100 100),Z6872,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2951 121),Z7713,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4724 u60 60),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R (R Z5641 u32 32) u60 60) u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2274,Z7046,Z2274,Z2274⟩,Z3505⟩,⟨⟨Z705,(R (R Z5079 u20 20) u26 26),Z705,Z705⟩,⟨Z1743,(R Z5866 u60 60),Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z7233,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4184 u20 20) u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1006,(R Z5337 u26 26),Z1006,Z1006⟩,⟨Z1969,Z6795,Z1969,Z1969⟩,⟨Z2852,Z7583,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z329 71),(R Z4560 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R (R Z5519 u32 32) u60 60),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2162 u46 46),Z6892,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3118 u123 123) u128 128),Z7799,(R (R Z3118 u123 123) u128 128),(R (R Z3118 u123 123) u128 128)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R (R Z4944 u26 26) u109 109),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨Z1484,(R Z5739 u114 114),Z1484,Z1484⟩,⟨(R u126 Z2388 126),Z7093,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3594⟩,⟨⟨(R u71 Z746 71),(R (R Z5120 u20 20) u32 32),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1813 u100 100),Z6341,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2635,Z7270,Z2635,Z2635⟩,Z3808⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4274 u26 26),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1044,(R (R Z5367 u26 26) u114 114),Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z6821,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2878,Z7621,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z361 71),Z4602,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5579 u60 60),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2200,Z6911,Z2200,Z2200⟩,⟨Z3319,Z7834,Z3319,Z3319⟩⟩,⟨⟨Z609,(R (R Z4983 u32 32) u109 109),Z609,Z609⟩,⟨(R u127 Z1588 127),(R Z5781 u60 60),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2435 127),Z7160,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3668⟩,⟨⟨(R Z807 u76 76),(R (R Z5163 u20 20) u60 60),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u36 Z1830 36),Z6725,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2666,Z7301,Z2666,Z2666⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4080,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z5231,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1903,Z6752,Z1903,Z1903⟩,⟨Z2748,Z7462,Z2748,Z2748⟩⟩,⟨⟨Z270,Z4403,Z270,Z270⟩,⟨Z1082,(R (R Z5390 u26 26) u109 109),Z1082,Z1082⟩,⟨Z2054,Z6860,Z2054,Z2054⟩,⟨(R Z2926 u128 128),Z7674,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4682 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1231,(R (R Z5623 u32 32) u60 60),Z1231,Z1231⟩,⟨Z2243,Z6976,Z2243,Z2243⟩,Z3446⟩,⟨⟨Z680,(R Z5059 u20 20),Z680,Z680⟩,⟨(R u65 Z1700 65),(R Z5838 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2495,Z7209,Z2495,Z2495⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4148 u20 20),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z947,(R Z5296 u60 60),Z947,Z947⟩,⟨Z1951,Z6774,Z1951,Z1951⟩,⟨(R u126 Z2812 126),Z7533,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4514,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1124 u94 94),(R Z5409 u26 26),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2089 57),Z6876,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),Z7721,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4908 u20 20) u32 32),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 (R u27 Z1346 27) 28),Z5710,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R Z2291 u76 76),Z7055,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3521⟩,⟨⟨(R u7 Z714 7),(R (R Z5083 u20 20) u26 26),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6001,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2556 u114 114),Z7242,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4202 u32 32),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1015,(R (R Z5343 u26 26) u32 32),Z1015,Z1015⟩,⟨Z1974,Z6801,Z1974,Z1974⟩,⟨(R u127 Z2856 127),Z7601,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4568 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),Z5544,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2169,Z6896,Z2169,Z2169⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7808,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4948 u26 26),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5745 u60 60),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2394 126),Z7122,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3610⟩,⟨⟨Z758,(R (R (R Z5125 u20 20) u32 32) u60 60),Z758,Z758⟩,⟨Z1817,Z6470,Z1817,Z1817⟩,⟨Z2645,Z7276,Z2645,Z2645⟩,Z3822⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4282 u26 26) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,(R (R Z5371 u26 26) u60 60),Z1053,Z1053⟩,⟨(R u71 Z2012 71),Z6827,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2897,Z7628,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z365 71),(R Z4614 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1210,(R Z5598 u32 32),Z1210,Z1210⟩,⟨Z2213,Z6920,Z2213,Z2213⟩,Z3335⟩,⟨⟨Z626,(R Z4988 u32 32),Z626,Z626⟩,⟨(R Z1600 u91 91),(R Z5793 u109 109),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2449 u109 109),Z7173,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3675⟩,⟨⟨Z811,(R (R Z5176 u20 20) u60 60),Z811,Z811⟩,⟨(R u36 Z1834 36),Z6732,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2678 36),Z7329,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4096,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z901,(R (R Z5241 u32 32) u114 114),Z901,Z901⟩,⟨(R Z1921 u109 109),Z6757,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2757,Z7481,Z2757,Z2757⟩⟩,⟨⟨Z292,(R Z4416 u60 60),Z292,Z292⟩,⟨Z1093,(R (R Z5394 u26 26) u109 109),Z1093,Z1093⟩,⟨Z2070,Z6864,Z2070,Z2070⟩,⟨(R u57 Z2935 57),Z7680,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z440,Z4698,Z440,Z440⟩,⟨(R u121 Z1268 121),(R (R (R Z5630 u32 32) u60 60) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u12 Z2249 12),Z6988,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3458⟩,⟨⟨Z691,(R (R Z5065 u20 20) u109 109),Z691,Z691⟩,⟨Z1706,Z5843,Z1706,Z1706⟩,⟨(R Z2504 u128 128),Z7221,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4162 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u91 91),(R Z5308 u60 60),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1959,Z6785,Z1959,Z1959⟩,⟨Z2825,Z7544,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),Z4528,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,(R (R Z5415 u26 26) u60 60),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z6883,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7776,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4927,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1447,(R Z5715 u60 60),Z1447,Z1447⟩,⟨Z2306,Z7062,Z2306,Z2306⟩,Z3534⟩,⟨⟨(R u7 Z723 7),(R (R Z5102 u20 20) u32 32),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,Z6146,Z1765,Z1765⟩,⟨(R Z2585 u54 54),Z7260,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4224 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1021 u92 92),(R (R Z5347 u26 26) u32 32),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1981 7),Z6811,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2862 127),Z7607,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4578,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R (R Z5560 u109 109) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2180,Z6900,Z2180,Z2180⟩,⟨(R u126 Z3204 126),Z7817,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4969,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u62 Z1509 62),(R Z5759 u60 60),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2406,Z7146,Z2406,Z2406⟩,Z3644⟩,⟨⟨Z788,(R Z5141 u20 20),Z788,Z788⟩,⟨(R u36 Z1822 36),Z6715,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2652,Z7283,Z2652,Z2652⟩,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4295 u26 26),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1064,(R (R Z5376 u26 26) u114 114),Z1064,Z1064⟩,⟨(R u71 Z2019 71),Z6833,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7654,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4636 u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1217,(R (R Z5606 u32 32) u60 60),Z1217,Z1217⟩,⟨Z2219,Z6927,Z2219,Z2219⟩,Z3375⟩,⟨⟨(R Z647 u109 109),(R Z5019 u60 60),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5805 u60 60) u114 114),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7183,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3707⟩,⟨⟨(R u65 Z840 65),(R (R Z5190 u20 20) u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1838 36),Z6737,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2710,Z7371,Z2710,Z2710⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z5203 u26 26),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z6744,Z1879,Z1879⟩,⟨(R (R Z2718 u100 100) u114 114),Z7386,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨Z261,(R (R Z4308 u26 26) u60 60),Z261,Z261⟩,⟨Z1074,(R (R Z5382 u26 26) u109 109),Z1074,Z1074⟩,⟨Z2030,Z6850,Z2030,Z2030⟩,⟨Z2911,Z7663,Z2911,Z2911⟩⟩,⟨⟨(R u1 Z398 1),Z4654,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1223,(R Z5612 u32 32),Z1223,Z1223⟩,⟨Z2233,Z6953,Z2233,Z2233⟩,Z3386⟩,⟨⟨Z653,(R Z5043 u114 114),Z653,Z653⟩,⟨(R u1 Z1666 1),(R (R Z5821 u60 60) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7196,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4116 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z913 u114 114),Z5270,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1928,Z6762,Z1928,Z1928⟩,⟨(R Z2767 u125 125),Z7507,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z297,(R (R Z4446 u32 32) u114 114),Z297,Z297⟩,⟨Z1106,(R Z5400 u26 26),Z1106,Z1106⟩,⟨(R Z2078 u100 100),Z6869,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2945 57),Z7708,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z483,(R Z4714 u60 60),Z483,Z483⟩,⟨(R Z1282 u91 91),(R (R Z5638 u32 32) u114 114),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u36 (R u12 Z2260 12) 36),Z7037,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,Z3500⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5075 u20 20) u26 26) u32 32),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u36 Z1726 36),(R (R Z5858 u60 60) u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u57 Z2512 57),Z7230,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4178 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1000,(R (R Z5334 u26 26) u114 114),Z1000,Z1000⟩,⟨Z1965,Z6790,Z1965,Z1965⟩,⟨(R Z2849 u63 63),Z7572,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z326 71),Z4540,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R (R Z5515 u32 32) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2157 u46 46),Z6888,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3032 57),Z7792,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4938 u26 26),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1471,(R Z5732 u114 114),Z1471,Z1471⟩,⟨(R Z2319 u46 46),Z7076,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3551⟩,⟨⟨(R u71 Z740 71),(R (R Z5117 u20 20) u32 32),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1803,Z6270,Z1803,Z1803⟩,⟨Z2623,Z7267,Z2623,Z2623⟩,Z3803⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4246 u60 60),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1032,(R Z5364 u26 26),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z6816,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2868 127),Z7618,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4596,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z5568,Z1182,Z1182⟩,⟨Z2188,Z6906,Z2188,Z2188⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7825,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z599,(R Z4980 u32 32),Z599,Z599⟩,⟨Z1581,(R Z5775 u114 114),Z1581,Z1581⟩,⟨Z2432,Z7156,Z2432,Z2432⟩,Z3654⟩,⟨⟨Z804,(R Z5150 u20 20),Z804,Z804⟩,⟨(R u36 Z1827 36),Z6720,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2663 u123 123),Z7295,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4060 u26 26),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,(R Z5222 u32 32),Z859,Z859⟩,⟨Z1897,Z6748,Z1897,Z1897⟩,⟨(R Z2741 u54 54),Z7438,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z267,Z4388,Z267,Z267⟩,⟨Z1078,(R Z5386 u26 26),Z1078,Z1078⟩,⟨(R u36 Z2042 36),Z6857,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2920,Z7668,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z422 65),(R Z4668 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1227,(R (R Z5617 u32 32) u109 109),Z1227,Z1227⟩,⟨(R Z2240 u123 123),Z6963,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3441⟩,⟨⟨(R Z675 u46 46),(R Z5052 u60 60),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1694 65),(R Z5832 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z7200,Z2489,Z2489⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4138 u20 20) u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R (R Z5286 u109 109) u114 114),Z917,Z917⟩,⟨(R (R Z1948 u46 46) u54 54),Z6771,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2800 126),Z7517,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4458 u32 32),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1118,(R (R Z5405 u26 26) u114 114),Z1118,Z1118⟩,⟨(R Z2082 u100 100),Z6873,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2952 121),Z7718,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4904 u20 20),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1339 u94 94),(R (R Z5645 u32 32) u60 60),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2280,Z7047,Z2280,Z2280⟩,Z3506⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5080 u20 20) u26 26) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1756,(R Z5869 u60 60),Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z7234,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4190 u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1008,(R (R Z5338 u26 26) u60 60),Z1008,Z1008⟩,⟨Z1971,Z6798,Z1971,Z1971⟩,⟨(R u127 Z2853 127),Z7598,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4562,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R Z5534 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2163,Z6893,Z2163,Z2163⟩,⟨(R (R (R Z3119 u92 92) u123 123) u128 128),Z7801,(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z4945 u26 26),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨Z1485,(R Z5740 u114 114),Z1485,Z1485⟩,⟨(R u126 Z2390 126),Z7101,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3595⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5121 u20 20) u32 32) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1814 u100 100),Z6426,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2640,Z7273,Z2640,Z2640⟩,Z3809⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4276 u26 26),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1046,(R Z5368 u26 26),Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z6823,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2884,Z7623,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z362 71),Z4603,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1205 u20 20),Z5581,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2207,Z6912,Z2207,Z2207⟩,⟨Z3321,Z7844,Z3321,Z3321⟩⟩,⟨⟨Z620,(R Z4984 u32 32),Z620,Z620⟩,⟨(R u127 Z1589 127),Z5783,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2437 127),Z7164,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3670⟩,⟨⟨Z808,(R (R (R Z5166 u20 20) u109 109) u114 114),Z808,Z808⟩,⟨(R u36 Z1831 36),Z6726,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2667,Z7314,Z2667,Z2667⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4084,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z891,(R Z5233 u60 60),Z891,Z891⟩,⟨Z1909,Z6753,Z1909,Z1909⟩,⟨Z2749,Z7463,Z2749,Z2749⟩⟩,⟨⟨Z288,Z4406,Z288,Z288⟩,⟨Z1084,(R (R (R Z5391 u26 26) u109 109) u114 114),Z1084,Z1084⟩,⟨Z2058,Z6861,Z2058,Z2058⟩,⟨(R Z2928 u128 128),Z7675,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4686 u60 60) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1232,(R (R Z5625 u32 32) u109 109),Z1232,Z1232⟩,⟨(R u36 Z2244 36),Z6978,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3447⟩,⟨⟨Z683,(R Z5062 u20 20),Z683,Z683⟩,⟨(R u65 Z1701 65),(R Z5839 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2498,Z7213,Z2498,Z2498⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4150 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z950,(R (R Z5301 u60 60) u114 114),Z950,Z950⟩,⟨Z1952,Z6780,Z1952,Z1952⟩,⟨(R u126 Z2813 126),Z7539,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4516,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1126 u94 94),(R (R Z5410 u26 26) u60 60),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2095 57),Z6877,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z7725,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u27 (R u12 Z496 12) 27),(R Z4910 u20 20),(R u27 (R u12 Z496 12) 27),(R u27 (R u12 Z496 12) 27)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z5712,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R (R Z2292 u76 76) u100 100),Z7056,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3522⟩,⟨⟨(R u7 Z716 7),(R (R Z5084 u20 20) u26 26),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6006,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2576,Z7246,Z2576,Z2576⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4212,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1017 u92 92),(R (R (R Z5344 u26 26) u32 32) u109 109),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1975,Z6806,Z1975,Z1975⟩,⟨Z2858,Z7603,Z2858,Z2858⟩⟩,⟨⟨Z334,Z4570,Z334,Z334⟩,⟨(R u71 Z1163 71),(R Z5545 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2173,Z6897,Z2173,Z2173⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7810,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z4949 u26 26),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5748 u60 60),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2396 u109 109),Z7126,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3613⟩,⟨⟨(R u12 Z769 12),(R Z5138 u20 20),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u36 Z1819 36),Z6695,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2646,Z7278,Z2646,Z2646⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4288 u26 26),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,(R Z5373 u26 26),Z1056,Z1056⟩,⟨(R u71 Z2013 71),Z6828,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7637,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4624 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1212,(R Z5601 u32 32),Z1212,Z1212⟩,⟨Z2214,Z6924,Z2214,Z2214⟩,Z3341⟩,⟨⟨Z628,(R (R Z4989 u32 32) u60 60),Z628,Z628⟩,⟨Z1640,(R (R Z5794 u60 60) u109 109),Z1640,Z1640⟩,⟨Z2454,Z7176,Z2454,Z2454⟩,Z3677⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5181 u20 20) u60 60) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1835 36),Z6733,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2697,Z7337,Z2697,Z2697⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4100 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,(R Z5242 u32 32),Z902,Z902⟩,⟨(R Z1922 u109 109),Z6758,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2758,Z7484,Z2758,Z2758⟩⟩,⟨⟨Z293,(R Z4426 u32 32),Z293,Z293⟩,⟨(R Z1100 u54 54),(R (R (R Z5395 u26 26) u60 60) u109 109),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2071,Z6865,Z2071,Z2071⟩,⟨(R u57 Z2936 57),Z7699,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4699,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1270 121),(R (R Z5632 u32 32) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 (R u12 Z2251 12) 36),Z6990,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,Z3489⟩,⟨⟨Z693,(R Z5066 u20 20),Z693,Z693⟩,⟨Z1712,(R Z5845 u60 60),Z1712,Z1712⟩,⟨(R Z2505 u128 128),Z7222,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4166 u20 20) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z968 u91 91),(R Z5310 u60 60),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1960,Z6786,Z1960,Z1960⟩,⟨Z2826,Z7547,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z321 71),(R Z4530 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z5511 u32 32),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),Z6884,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7782,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z541 u76 76),Z4930,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1461,(R Z5717 u109 109),Z1461,Z1461⟩,⟨Z2310,Z7063,Z2310,Z2310⟩,Z3545⟩,⟨⟨(R u7 Z725 7),(R Z5104 u20 20),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1768 36),Z6205,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R Z2586 u54 54),Z7261,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4228,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1022 u92 92),(R (R Z5348 u26 26) u32 32),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1984 7),Z6812,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2863,Z7608,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z338 7),(R Z4582 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R Z5562 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2183,Z6901,Z2183,Z2183⟩,⟨(R u126 Z3207 126),Z7818,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z4972,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u62 Z1510 62),(R (R Z5766 u60 60) u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2423,Z7147,Z2423,Z2423⟩,Z3645⟩,⟨⟨Z794,(R (R Z5142 u20 20) u114 114),Z794,Z794⟩,⟨(R u36 Z1823 36),Z6716,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2655,Z7285,Z2655,Z2655⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4296 u26 26),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1067,(R Z5377 u26 26),Z1067,Z1067⟩,⟨(R u71 Z2021 71),Z6834,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2905,Z7658,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z370 71),(R Z4640 u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1219,(R Z5608 u32 32),Z1219,Z1219⟩,⟨Z2220,Z6934,Z2220,Z2220⟩,Z3378⟩,⟨⟨(R Z649 u109 109),(R Z5031 u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5809 u60 60),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2476 u46 46),Z7185,(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3708⟩,⟨⟨(R u65 Z843 65),(R Z5198 u26 26),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1839 36),Z6740,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7377,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z3942 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R Z5204 u26 26),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,Z6745,Z1893,Z1893⟩,⟨Z2719,Z7405,Z2719,Z2719⟩⟩,⟨⟨Z262,(R Z4370 u32 32),Z262,Z262⟩,⟨Z1075,(R Z5383 u26 26),Z1075,Z1075⟩,⟨(R u36 Z2031 36),Z6851,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2914,Z7665,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z415 65),Z4655,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1224,(R Z5613 u32 32),Z1224,Z1224⟩,⟨(R Z2236 u123 123),Z6954,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3388⟩,⟨⟨Z654,(R (R Z5045 u60 60) u114 114),Z654,Z654⟩,⟨(R u1 Z1672 1),(R (R Z5825 u109 109) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2481,Z7197,Z2481,Z2481⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4124 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z914 u114 114),(R Z5271 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1931,Z6763,Z1931,Z1931⟩,⟨(R Z2769 u125 125),Z7508,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z298,(R Z4451 u32 32),Z298,Z298⟩,⟨Z1109,(R (R Z5401 u26 26) u60 60),Z1109,Z1109⟩,⟨(R Z2079 u100 100),Z6870,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2947 57),Z7710,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z485,(R Z4716 u60 60),Z485,Z485⟩,⟨Z1322,(R (R Z5639 u32 32) u114 114),Z1322,Z1322⟩,⟨Z2269,Z7038,Z2269,Z2269⟩,Z3501⟩,⟨⟨(R Z703 u94 94),(R (R Z5077 u20 20) u26 26),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1729,(R (R Z5860 u60 60) u114 114),Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z7231,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4179 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1002,(R Z5335 u26 26),Z1002,Z1002⟩,⟨Z1966,Z6791,Z1966,Z1966⟩,⟨(R Z2850 u63 63),Z7573,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4546 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),(R Z5516 u32 32),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2159 u46 46),Z6889,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7796,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z4942 u26 26),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨Z1472,(R Z5736 u60 60),Z1472,Z1472⟩,⟨(R Z2320 u46 46),Z7077,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3589⟩,⟨⟨(R u71 Z742 71),(R (R Z5118 u20 20) u32 32),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1805,Z6329,Z1805,Z1805⟩,⟨Z2632,Z7268,Z2632,Z2632⟩,Z3805⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4248 u60 60),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1038,(R (R Z5365 u26 26) u109 109),Z1038,Z1038⟩,⟨(R u7 Z1993 7),Z6817,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2869 127),Z7619,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4598 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1198,(R Z5573 u114 114),Z1198,Z1198⟩,⟨Z2189,Z6909,Z2189,Z2189⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7828,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z602,(R Z4981 u32 32),Z602,Z602⟩,⟨Z1582,(R Z5776 u114 114),Z1582,Z1582⟩,⟨(R u127 Z2433 127),Z7158,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3658⟩,⟨⟨(R Z805 u76 76),(R (R Z5151 u20 20) u114 114),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u36 Z1828 36),Z6723,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2664 u123 123),Z7299,(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4068,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,Z5225,Z864,Z864⟩,⟨Z1898,Z6749,Z1898,Z1898⟩,⟨(R Z2744 u54 54),Z7455,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z268,(R Z4392 u109 109),Z268,Z268⟩,⟨Z1079,(R Z5387 u26 26),Z1079,Z1079⟩,⟨Z2044,Z6858,Z2044,Z2044⟩,⟨Z2923,Z7672,Z2923,Z2923⟩⟩,⟨⟨(R u65 Z424 65),(R Z4675 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1228,(R (R Z5619 u32 32) u114 114),Z1228,Z1228⟩,⟨(R Z2241 u123 123),Z6965,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3443⟩,⟨⟨(R Z676 u46 46),(R Z5054 u60 60),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1695 65),(R (R Z5833 u60 60) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2491,Z7203,Z2491,Z2491⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4140 u20 20) u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R Z5289 u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6772,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z7518,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4462 u32 32) u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1121,(R (R (R Z5406 u26 26) u60 60) u114 114),Z1121,Z1121⟩,⟨Z2083,Z6874,Z2083,Z2083⟩,⟨(R u121 Z2953 121),Z7719,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4905 u20 20) u26 26),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5648 u32 32) u60 60),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2289 u100 100),Z7048,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3517⟩,⟨⟨(R u7 Z710 7),(R (R Z5081 u20 20) u26 26),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5961,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z2550 121),Z7236,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4200,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1009,(R (R Z5341 u26 26) u32 32),Z1009,Z1009⟩,⟨Z1972,Z6799,Z1972,Z1972⟩,⟨Z2854,Z7599,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z331 71),Z4564,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R Z5540 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2166,Z6894,Z2166,Z2166⟩,⟨(R (R (R Z3120 u92 92) u123 123) u128 128),Z7803,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4946 u26 26) u114 114),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1487,(R (R Z5741 u60 60) u114 114),Z1487,Z1487⟩,⟨(R u126 Z2391 126),Z7112,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3596⟩,⟨⟨(R u71 Z749 71),(R (R Z5123 u20 20) u32 32),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1815 u100 100),Z6429,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2642,Z7274,Z2642,Z2642⟩,Z3818⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4278 u26 26),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1047,(R Z5369 u26 26),Z1047,Z1047⟩,⟨(R u71 Z2007 71),Z6824,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2885,Z7624,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z363 71),Z4604,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5582 u60 60),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2210,Z6913,Z2210,Z2210⟩,⟨Z3326,Z7845,Z3326,Z3326⟩⟩,⟨⟨Z621,(R (R Z4985 u32 32) u114 114),Z621,Z621⟩,⟨(R u127 Z1594 127),(R Z5784 u60 60),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2444 127),Z7165,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3672⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5170 u20 20) u60 60) u109 109),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u36 Z1832 36),Z6727,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u36 Z2669 36),Z7326,(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4088,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,(R Z5237 u32 32),Z892,Z892⟩,⟨(R Z1919 u109 109),Z6755,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2751,Z7466,Z2751,Z2751⟩⟩,⟨⟨Z289,Z4412,Z289,Z289⟩,⟨Z1087,(R (R Z5392 u26 26) u109 109),Z1087,Z1087⟩,⟨Z2059,Z6862,Z2059,Z2059⟩,⟨(R Z2929 u128 128),Z7676,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4688 u60 60) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R (R (R Z5626 u32 32) u109 109) u114 114),Z1235,Z1235⟩,⟨(R u12 Z2246 12),Z6980,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3449⟩,⟨⟨Z685,(R Z5063 u20 20),Z685,Z685⟩,⟨(R u65 Z1703 65),(R Z5840 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2501 u128 128),Z7219,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4154 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u91 91),(R Z5305 u60 60),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1953,Z6781,Z1953,Z1953⟩,⟨(R u126 Z2818 126),Z7541,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4520,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1127 u94 94),(R Z5412 u26 26),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2112 121),Z6879,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7770,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u27 (R u12 Z499 12) 27),(R (R Z4919 u20 20) u60 60),(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5713,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z7060,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3524⟩,⟨⟨(R u7 Z719 7),(R (R Z5085 u20 20) u26 26),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1763 u114 114),Z6030,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2581 u54 54),Z7258,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4216,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1018 u92 92),(R (R Z5345 u26 26) u32 32),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1976,Z6809,Z1976,Z1976⟩,⟨(R u127 Z2859 127),Z7605,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4571,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z5547,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2175,Z6898,Z2175,Z2175⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7813,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R (R Z4950 u26 26) u60 60),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5750 u60 60),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2401,Z7139,Z2401,Z2401⟩,Z3620⟩,⟨⟨(R u12 Z771 12),(R Z5139 u20 20),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u36 Z1820 36),Z6713,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2649,Z7279,Z2649,Z2649⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4292 u26 26) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,(R (R Z5374 u26 26) u109 109),Z1058,Z1058⟩,⟨(R u71 Z2016 71),Z6831,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7639,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4628 u109 109) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1213,(R (R Z5602 u32 32) u114 114),Z1213,Z1213⟩,⟨Z2216,Z6925,Z2216,Z2216⟩,Z3372⟩,⟨⟨Z631,(R Z5010 u60 60),Z631,Z631⟩,⟨(R (R Z1653 u92 92) u94 94),Z5798,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2463,Z7180,Z2463,Z2463⟩,Z3679⟩,⟨⟨(R u1 Z817 1),(R (R Z5185 u20 20) u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1836 36),Z6735,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2699,Z7347,Z2699,Z2699⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4103,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z904,(R Z5244 u32 32),Z904,Z904⟩,⟨(R Z1923 u109 109),Z6759,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2761,Z7495,Z2761,Z2761⟩⟩,⟨⟨Z294,(R Z4430 u32 32),Z294,Z294⟩,⟨(R Z1101 u54 54),(R (R Z5397 u26 26) u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2072,Z6866,Z2072,Z2072⟩,⟨(R u57 Z2937 57),Z7705,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4702 u60 60),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u121 Z1271 121),(R Z5634 u32 32),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2253 36),Z7003,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3491⟩,⟨⟨Z696,(R Z5068 u20 20),Z696,Z696⟩,⟨Z1720,(R Z5848 u60 60),Z1720,Z1720⟩,⟨(R Z2506 u128 128),Z7223,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4168 u20 20) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z969 u91 91),(R Z5330 u26 26),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1961,Z6787,Z1961,Z1961⟩,⟨Z2837,Z7552,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z322 71),(R Z4532 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R Z5512 u32 32),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),Z6885,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7783,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4931 u114 114),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1464,Z5721,Z1464,Z1464⟩,⟨Z2313,Z7070,Z2313,Z2313⟩,Z3546⟩,⟨⟨(R u71 Z733 71),(R Z5108 u20 20),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1773 36),Z6210,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2613,Z7263,Z2613,Z2613⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4235,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R (R Z5349 u26 26) u32 32),Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z6813,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2864,Z7609,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z339 7),(R Z4584 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),(R Z5563 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2185,Z6902,Z2185,Z2185⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7820,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4973 u114 114),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u62 Z1520 62),Z5769,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2425 u63 63),Z7148,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3649⟩,⟨⟨Z798,(R Z5144 u20 20),Z798,Z798⟩,⟨(R u36 Z1824 36),Z6717,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2658,Z7286,Z2658,Z2658⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4298 u26 26),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,(R Z5378 u26 26),Z1070,Z1070⟩,⟨(R u71 Z2022 71),Z6838,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2907,Z7660,Z2907,Z2907⟩⟩,⟨⟨Z386,(R (R Z4642 u60 60) u109 109),Z386,Z386⟩,⟨Z1220,(R (R Z5609 u32 32) u109 109),Z1220,Z1220⟩,⟨Z2222,Z6938,Z2222,Z2222⟩,Z3382⟩,⟨⟨(R Z650 u109 109),(R (R Z5034 u60 60) u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5812 u60 60),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7190,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3710⟩,⟨⟨(R u65 Z845 65),(R Z5199 u26 26),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1842 36),Z6741,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R (R Z2715 u100 100) u114 114),Z7383,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4056,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z5205 u26 26),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,Z6746,Z1894,Z1894⟩,⟨Z2735,Z7417,Z2735,Z2735⟩⟩,⟨⟨Z264,Z4380,Z264,Z264⟩,⟨Z1076,(R (R Z5384 u26 26) u114 114),Z1076,Z1076⟩,⟨(R u36 Z2036 36),Z6854,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2916,Z7666,Z2916,Z2916⟩⟩,⟨⟨(R u65 Z418 65),Z4660,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1225,(R Z5614 u32 32),Z1225,Z1225⟩,⟨(R Z2238 u123 123),Z6955,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3390⟩,⟨⟨Z657,(R Z5049 u60 60),Z657,Z657⟩,⟨(R u65 Z1689 65),(R (R (R Z5826 u60 60) u109 109) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2485,Z7198,Z2485,Z2485⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4126 u20 20) u26 26),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z915 u114 114),(R Z5275 u60 60),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1937,Z6764,Z1937,Z1937⟩,⟨(R Z2770 u125 125),Z7510,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4454 u32 32),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R (R Z5403 u26 26) u114 114),Z1114,Z1114⟩,⟨Z2080,Z6871,Z2080,Z2080⟩,⟨(R u57 Z2948 57),Z7712,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z486,(R Z4722 u60 60),Z486,Z486⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5640 u32 32) u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2271,Z7045,Z2271,Z2271⟩,Z3503⟩,⟨⟨(R Z704 u94 94),(R (R Z5078 u20 20) u26 26),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1737,(R Z5864 u60 60),Z1737,Z1737⟩,⟨(R u121 Z2544 121),Z7232,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4182 u20 20) u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1003,(R Z5336 u26 26),Z1003,Z1003⟩,⟨Z1968,Z6794,Z1968,Z1968⟩,⟨(R Z2851 u63 63),Z7582,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4548 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R Z5518 u32 32),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2161 u46 46),Z6890,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7798,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4943 u26 26),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1473,(R Z5738 u114 114),Z1473,Z1473⟩,⟨(R u126 Z2386 126),Z7089,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3593⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5119 u20 20) u32 32) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1808,Z6333,Z1808,Z1808⟩,⟨Z2634,Z7269,Z2634,Z2634⟩,Z3806⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4262 u26 26) u32 32),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1041,(R Z5366 u26 26),Z1041,Z1041⟩,⟨(R u7 Z1995 7),Z6818,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2874,Z7620,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z344 7),(R Z4600 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5575 u60 60) u114 114),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2198,Z6910,Z2198,Z2198⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7833,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z605,(R Z4982 u32 32),Z605,Z605⟩,⟨(R u127 Z1583 127),(R (R Z5777 u60 60) u114 114),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2434,Z7159,Z2434,Z2434⟩,Z3663⟩,⟨⟨(R Z806 u76 76),(R Z5153 u20 20),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u36 Z1829 36),Z6724,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2665 u123 123),Z7300,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4070 u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5229 u114 114),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1900,Z6751,Z1900,Z1900⟩,⟨Z2746,Z7461,Z2746,Z2746⟩⟩,⟨⟨Z269,Z4396,Z269,Z269⟩,⟨Z1081,(R (R Z5388 u26 26) u60 60),Z1081,Z1081⟩,⟨(R u36 Z2047 36),Z6859,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2925 u128 128),Z7673,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4676 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1229,(R Z5621 u32 32),Z1229,Z1229⟩,⟨Z2242,Z6966,Z2242,Z2242⟩,Z3445⟩,⟨⟨Z679,(R (R Z5057 u20 20) u26 26),Z679,Z679⟩,⟨(R u65 Z1698 65),(R (R Z5835 u60 60) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2493,Z7204,Z2493,Z2493⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4146 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z944,(R Z5292 u114 114),Z944,Z944⟩,⟨(R (R Z1950 u46 46) u54 54),Z6773,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z7520,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4464 u32 32) u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),(R Z5408 u26 26),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2086 57),Z6875,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),Z7720,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4907 u20 20),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 (R u27 Z1343 27) 28),(R (R Z5650 u32 32) u60 60),(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z7049,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3519⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5082 u20 20) u26 26) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u100 100),Z5963,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2551 121),Z7240,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4201 u32 32),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1012,(R (R Z5342 u26 26) u32 32),Z1012,Z1012⟩,⟨Z1973,Z6800,Z1973,Z1973⟩,⟨Z2855,Z7600,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z332 71),(R Z4566 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R Z5543 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2167,Z6895,Z2167,Z2167⟩,⟨(R (R Z3123 u92 92) u128 128),Z7806,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z4947 u26 26),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5744,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2393 126),Z7116,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3608⟩,⟨⟨(R u71 Z751 71),(R (R Z5124 u20 20) u32 32),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1816 u100 100),Z6469,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2643,Z7275,Z2643,Z2643⟩,Z3821⟩⟩,⟨⟨⟨Z194,(R Z4280 u26 26),Z194,Z194⟩,⟨Z1049,(R Z5370 u26 26),Z1049,Z1049⟩,⟨(R u71 Z2010 71),Z6825,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2888,Z7625,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z364 71),Z4610,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1209,(R Z5584 u60 60),Z1209,Z1209⟩,⟨Z2212,Z6919,Z2212,Z2212⟩,Z3331⟩,⟨⟨Z625,(R Z4986 u32 32),Z625,Z625⟩,⟨(R u127 Z1595 127),(R Z5786 u60 60),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2446 127),Z7168,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3674⟩,⟨⟨(R Z810 u76 76),(R Z5175 u20 20),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u36 Z1833 36),Z6731,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u36 Z2672 36),Z7327,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4092 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,(R Z5240 u32 32),Z895,Z895⟩,⟨Z1920,Z6756,Z1920,Z1920⟩,⟨Z2752,Z7469,Z2752,Z2752⟩⟩,⟨⟨Z291,(R Z4414 u60 60),Z291,Z291⟩,⟨Z1088,(R (R Z5393 u26 26) u109 109),Z1088,Z1088⟩,⟨Z2064,Z6863,Z2064,Z2064⟩,⟨(R Z2930 u128 128),Z7678,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z436,Z4695,Z436,Z436⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5629 u32 32) u109 109),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u36 Z2247 36),Z6986,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3454⟩,⟨⟨Z689,(R Z5064 u20 20),Z689,Z689⟩,⟨(R u65 Z1704 65),(R (R Z5841 u60 60) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2503 u128 128),Z7220,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4160 u20 20) u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z966,Z5307,Z966,Z966⟩,⟨Z1954,Z6782,Z1954,Z1954⟩,⟨(R Z2821 u114 114),Z7542,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4524 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1128 u94 94),(R (R Z5413 u26 26) u60 60),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2117 121),Z6880,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2965,Z7771,Z2965,Z2965⟩⟩,⟨⟨(R u27 (R u12 Z503 12) 27),(R Z4924 u32 32),(R u27 (R u12 Z503 12) 27),(R u27 (R u12 Z503 12) 27)⟩,⟨(R u27 Z1358 27),Z5714,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7061,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3531⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5086 u20 20) u26 26) u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6138,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2582 u54 54),Z7259,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4220,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1020 u92 92),(R (R (R Z5346 u26 26) u32 32) u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1977,Z6810,Z1977,Z1977⟩,⟨(R u127 Z2860 127),Z7606,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4572,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R Z5549 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,Z6899,Z2177,Z2177⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7814,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4966 u32 32),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1499 u125 125),Z5757,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2402,Z7145,Z2402,Z2402⟩,Z3641⟩,⟨⟨Z787,(R (R Z5140 u20 20) u109 109),Z787,Z787⟩,⟨(R u36 Z1821 36),Z6714,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2651,Z7280,Z2651,Z2651⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4294 u26 26),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1060,(R Z5375 u26 26),Z1060,Z1060⟩,⟨(R u71 Z2018 71),Z6832,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7641,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4631 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1215,(R Z5605 u32 32),Z1215,Z1215⟩,⟨Z2217,Z6926,Z2217,Z2217⟩,Z3373⟩,⟨⟨Z646,Z5017,Z646,Z646⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5800 u60 60),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2472,Z7181,Z2472,Z2472⟩,Z3696⟩,⟨⟨(R u1 Z823 1),(R (R Z5188 u20 20) u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1837 36),Z6736,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2701,Z7364,Z2701,Z2701⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4112,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z907,(R (R Z5245 u32 32) u60 60),Z907,Z907⟩,⟨Z1924,Z6760,Z1924,Z1924⟩,⟨Z2764,Z7496,Z2764,Z2764⟩⟩,⟨⟨Z295,(R (R Z4438 u32 32) u109 109),Z295,Z295⟩,⟨Z1103,(R Z5398 u26 26),Z1103,Z1103⟩,⟨Z2076,Z6867,Z2076,Z2076⟩,⟨(R u57 Z2942 57),Z7706,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z472,(R Z4704 u60 60),Z472,Z472⟩,⟨(R u121 Z1279 121),(R Z5635 u32 32),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u12 Z2255 12),Z7011,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3496⟩,⟨⟨(R Z699 u94 94),(R (R Z5071 u20 20) u60 60),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u36 Z1723 36),(R Z5850 u60 60),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2507,Z7225,Z2507,Z2507⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4170 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,(R Z5331 u26 26),Z997,Z997⟩,⟨Z1962,Z6788,Z1962,Z1962⟩,⟨(R Z2847 u63 63),Z7559,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4535,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),(R (R Z5513 u32 32) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2131 u109 109),Z6886,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7784,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4933,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1469,(R Z5728 u109 109),Z1469,Z1469⟩,⟨(R Z2316 u46 46),Z7074,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3547⟩,⟨⟨(R u71 Z736 71),(R (R Z5113 u20 20) u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,Z6213,Z1791,Z1791⟩,⟨Z2619,Z7265,Z2619,Z2619⟩,Z3791⟩⟩,⟨⟨⟨Z141,Z4236,Z141,Z141⟩,⟨Z1025,(R (R (R Z5350 u26 26) u32 32) u60 60),Z1025,Z1025⟩,⟨(R u7 Z1987 7),Z6814,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2865 127),Z7612,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4592 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R (R Z5564 u60 60) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2186,Z6903,Z2186,Z2186⟩,⟨(R u127 Z3257 127),Z7822,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z4975,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨Z1553,Z5770,Z1553,Z1553⟩,⟨(R Z2426 u63 63),Z7153,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3651⟩,⟨⟨Z799,(R Z5145 u20 20),Z799,Z799⟩,⟨(R u36 Z1825 36),Z6718,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2660 u123 123),Z7288,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4300 u26 26),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1072,(R Z5379 u26 26),Z1072,Z1072⟩,⟨(R u71 Z2023 71),Z6848,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2908,Z7661,Z2908,Z2908⟩⟩,⟨⟨Z387,(R (R Z4644 u60 60) u109 109),Z387,Z387⟩,⟨Z1221,(R Z5610 u32 32),Z1221,Z1221⟩,⟨Z2224,Z6939,Z2224,Z2224⟩,Z3384⟩,⟨⟨(R Z651 u109 109),(R Z5036 u114 114),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1659,(R (R Z5817 u109 109) u114 114),Z1659,Z1659⟩,⟨(R (R Z2478 u46 46) u64 64),Z7194,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3712⟩,⟨⟨(R u65 Z847 65),(R (R Z5200 u26 26) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1844 36),Z6742,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7384,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31705 ok31705)
