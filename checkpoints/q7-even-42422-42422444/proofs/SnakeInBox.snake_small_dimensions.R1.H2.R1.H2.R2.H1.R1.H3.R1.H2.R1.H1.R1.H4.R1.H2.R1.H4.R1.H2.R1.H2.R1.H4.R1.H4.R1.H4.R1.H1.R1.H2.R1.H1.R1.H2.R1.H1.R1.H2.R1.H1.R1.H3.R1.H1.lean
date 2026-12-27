import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s37261 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441023) (lf 675621312126959636) (lf 90117)) (node (lf 123705863938193) (lf 7084360464600666636328) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953452704) (lf 8855392018564662329398) (lf 12953452704) (lf 12953452704)) (node (lf 15504007331) (lf 1130525561388253192) (lf 15504007331) (lf 15504007331))) (node (node (lf 92368641532036) (lf 1144013270459334708) (lf 7453367393773962166294) (lf 92368641532036)) (node (lf 127005875298467) (lf 9150593959243499175976) (lf 127005875298467) (lf 127005875298467)) (node (lf 12101460469257547055112) (lf 9372062984415078187066) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 140203773452463) (lf 1130517866417356832) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14026940557) (lf 1117004866834595916) (lf 7674728336952530599984) (lf 14026940557)) (node (lf 1062944631225090188) (lf 7084369478396991160372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085556881) (lf 1080980466318344264) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114808542) (lf 5903588682303826657288) (lf 17114808542) (lf 17114808542))) (node (node (lf 729109) (lf 7084369465202851627036) (lf 729109) (lf 729109)) (node (lf 1387137825643986964) (lf 8412724202890844700724) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8120901717) (lf 1144030862041235540) (lf 8120901717) (lf 8120901717)) (node (lf 3178821) (lf 7231916385199915925512) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204359) (lf 774711504212951080) (lf 7969714097152671875092) (lf 1204359)) (node (lf 15235063971) (lf 7822239234749645635624) (lf 15235063971) (lf 15235063971)) (node (lf 55530236715075) (lf 1008906379203444790) (lf 55530236715075) (lf 55530236715075)) (node (lf 9003074083391570215076) (lf 138004682342412) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 80999653353768227677749252) (lf 1035927978913873974) (lf 7305631313796454940698) (lf 80999653353768227677749252)) (node (lf 2751766537) (lf 819749695013699628) (lf 2751766537) (lf 2751766537)) (node (lf 44535388872717) (lf 8412634137495366893632) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507191877809) (lf 1130514568285077542) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111059) (lf 15301959780) (lf 7969885260326791331908) (lf 10403111059)) (node (lf 1450033) (lf 7822284277342989189172) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1117015860944044104) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 7305577260705321746440) (lf 3162383) (lf 3162383))) (node (node (lf 837756402579759242) (lf 7527136358968959959068) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 100617260679318) (lf 9372062981116543303732) (lf 100617260679318) (lf 100617260679318)) (node (lf 794701) (lf 15033253984) (lf 794701) (lf 794701)) (node (lf 3244369) (lf 7674755336560062316552) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483134469) (lf 1026913083077722152) (lf 6051252714582900473878) (lf 2483134469)) (node (lf 125905424130211) (lf 8486367057400671240232) (lf 125905424130211) (lf 125905424130211)) (node (lf 954875284410613892) (lf 8265006138411358617658) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16711999717) (lf 1130491477466808342) (lf 16711999717) (lf 16711999717))) (node (node (lf 385035) (lf 105562176553024) (lf 1071971071261540384) (lf 385035)) (node (lf 32438613270563) (lf 7896071249239915102252) (lf 32438613270563) (lf 32438613270563)) (node (lf 5436465227) (lf 9150548936441364922432) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 1130514568956166192) (lf 2056371) (lf 2056371))) (node (node (lf 117110136348821) (lf 131950724382826) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751766697) (lf 1080962874132201524) (lf 106114751766697) (lf 106114751766697)) (node (lf 103367511432038939215151174) (lf 136353133035596) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326245) (lf 5903651732698609958920) (lf 3326245) (lf 3326245))) (node (node (lf 87971467575444) (lf 8412634117704157593628) (lf 87971467575444) (lf 87971467575444)) (node (lf 434217) (lf 105565330604086) (lf 434217) (lf 434217)) (node (lf 140202699579599) (lf 139654083887216) (lf 140202699579599) (lf 140202699579599)) (node (lf 3506533) (lf 7453151215494289850380) (lf 3506533) (lf 3506533)))) (node (node (node (lf 581639) (lf 864790093561856052) (lf 7674593214670058078230) (lf 581639)) (node (lf 8412490009117514285188) (lf 8855355982071061905448) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 963883583311200390) (lf 9371900854828492554298) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 199018786078794) (lf 1130500273828397082) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 1695919) (lf 116557292929096) (lf 7305793449980110340134) (lf 1695919)) (node (lf 26941055131661) (lf 9371900847131911159852) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 9150620994035402981440) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798679) (lf 1130514570432561222) (lf 7986798679) (lf 7986798679))) (node (node (lf 963870385950048390) (lf 6715389547731715719196) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466419) (lf 9150539922645040398388) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 131955623329876) (lf 1777753) (lf 1777753)) (node (lf 3260721) (lf 6272631650169745866760) (lf 3260721) (lf 3260721))) (node (node (lf 10805829783) (lf 131951865233436) (lf 10805829783) (lf 10805829783)) (node (lf 35738356244535) (lf 1116992771199664182) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025179297) (lf 1144050653250650218) (lf 123710025179297) (lf 123710025179297)) (node (lf 3482023) (lf 7231817308207136849932) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 9060286475) (lf 1071939184618553364) (lf 155659)) (node (lf 1008894837821505680) (lf 7896017203845363302440) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5033746499) (lf 8412679167994082541622) (lf 5033746499) (lf 5033746499)) (node (lf 195719848542244) (lf 1130485979237498892) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 352267) (lf 864791193341919286) (lf 7969885235038023893014) (lf 352267)) (node (lf 8486322021408760414342) (lf 7084360466799689891884) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328513094792527882) (lf 12885491776) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1144046262788145326) (lf 1130494776941264932) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 11879587985) (lf 1035944471588290644) (lf 909834881834975294) (lf 11879587985)) (node (lf 3288719399) (lf 8264961099116549947444) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322190992) (lf 1008923970718318664) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3318163) (lf 6493884492663606050824) (lf 3318163) (lf 3318163))) (node (node (lf 729097) (lf 100066027552796) (lf 729097) (lf 729097)) (node (lf 1098977826827436180) (lf 9371954894725486215220) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901705) (lf 125358687682646) (lf 8120901705) (lf 8120901705)) (node (lf 3211591) (lf 882780298319216648) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 819747500486737960) (lf 1071946881200062484) (lf 1335435)) (node (lf 12013887651) (lf 8412535045109425029160) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 1026920777712959542) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911075) (lf 1130493676355878932) (lf 16040911075) (lf 16040911075))) (node (node (lf 112711552868493) (lf 1080963975456096310) (lf 7674737332057157451802) (lf 112711552868493)) (node (lf 11342766245) (lf 8264961094718503436332) (lf 11342766245) (lf 11342766245)) (node (lf 112713566560397) (lf 116561118134336) (lf 112713566560397) (lf 112713566560397)) (node (lf 16174948529) (lf 1130500274902138922) (lf 16174948529) (lf 16174948529))) (node (node (lf 14161240211) (lf 16644137080) (lf 1071971073811677254) (lf 14161240211)) (node (lf 62125695672337) (lf 8412580087702768582708) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307530389) (lf 8265096220299510841420) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293455) (lf 5682272789415183171592) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236565) (lf 8412580074508629049372) (lf 18143888236565) (lf 18143888236565)) (node (lf 3691421737) (lf 7896044233139708969014) (lf 3691421737) (lf 3691421737)) (node (lf 630813) (lf 126459138850916) (lf 630813) (lf 630813)) (node (lf 3359063) (lf 1071975467697504264) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000343173) (lf 1080956278874701864) (lf 7231844335302459260950) (lf 10000343173)) (node (lf 99517413531813) (lf 918826688061177896) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 9150449853951027707962) (lf 1630279) (lf 1630279)) (node (lf 16711999657) (lf 1130500273559961622) (lf 16711999657) (lf 16711999657))) (node (node (lf 1187975) (lf 954868683179196480) (lf 7969759141945038684196) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 9371810775139363586092) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 126456722931776) (lf 6375989323) (lf 6375989323)) (node (lf 1126034062429536434) (lf 138004682637360) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 954862087519248530) (lf 1117024658043895920) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 132504104607917) (lf 112162266251316) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441748119) (lf 9150593979034708475980) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260711) (lf 6125039683181291503624) (lf 3260711) (lf 3260711))) (node (node (lf 1302559) (lf 116558702215196) (lf 1302559) (lf 1302559)) (node (lf 8120705065) (lf 864791191127326774) (lf 8120705065) (lf 8120705065)) (node (lf 1144037465621446814) (lf 9150612004428334268512) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3424615) (lf 1071938084570038284) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1630343) (lf 98965375221812) (lf 765694404186161174) (lf 1630343)) (node (lf 1368103) (lf 8412670153098246389800) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 126456320278586) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177957) (lf 1130514567479771162) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731789) (lf 1105992) (lf 7969786166841337839658) (lf 2214731789)) (node (lf 1351106279510458380) (lf 11543593004) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62127843418185) (lf 1144019866924957760) (lf 62127843418185) (lf 62127843418185)) (node (lf 206716307161176) (lf 1130517869235929162) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1543675913) (lf 7084360458003596869660) (lf 1543675913) (lf 1543675913)) (node (lf 12282405043) (lf 8412679166894570913844) (lf 12282405043) (lf 12282405043)) (node (lf 5973401685) (lf 8486511196778003169364) (lf 5973401685) (lf 5973401685)) (node (lf 3522869) (lf 7453223270889304653832) (lf 3522869) (lf 3522869))) (node (node (lf 14966579351) (lf 8486511165991677591580) (lf 14966579351) (lf 14966579351)) (node (lf 69823216705583) (lf 112162400469046) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709958062240) (lf 1130488177992351752) (lf 123709958062240) (lf 123709958062240)) (node (lf 3252619) (lf 720652910354235404) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 864776899422322716) (lf 693635710636474388) (lf 548883)) (node (lf 1008911880453062800) (lf 8486313014205142695976) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15235326147) (lf 125356540198966) (lf 15235326147) (lf 15235326147)) (node (lf 15906676963) (lf 1130494775330652172) (lf 15906676963) (lf 15906676963))) (node (node (lf 1400971) (lf 918834388870463542) (lf 1071971070590451734) (lf 1400971)) (node (lf 26940786663461) (lf 98967589650476) (lf 26940786663461) (lf 26940786663461)) (node (lf 113263389532298) (lf 105560230395968) (lf 113263389532298) (lf 113263389532298)) (node (lf 24696987728) (lf 1130514568150859812) (lf 24696987728) (lf 24696987728))) (node (node (lf 1812111379) (lf 14362402902) (lf 972886377069330494) (lf 1812111379)) (node (lf 4228243495) (lf 7084387492795500675124) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 15435874376) (lf 5839167571) (lf 5839167571)) (node (lf 3227913) (lf 7453115184498247565320) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 8855256896282189807644) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228309031) (lf 9371972909123995729972) (lf 4228309031) (lf 4228309031)) (node (lf 136904298930389) (lf 136353804124246) (lf 136904298930389) (lf 136904298930389)) (node (lf 3342663) (lf 130851011018760) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 92363808899083) (lf 7674728321559367811092) (lf 1597603)) (node (lf 29140078370853) (lf 102265856147496) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289283) (lf 1116992771199942710) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911015) (lf 137998641905684) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552966797) (lf 1144014370239397942) (lf 1071950180540301344) (lf 112711552966797)) (node (lf 97318121808009) (lf 9371765739143089799212) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323533) (lf 954868681233039424) (lf 130306155323533) (lf 130306155323533)) (node (lf 679987) (lf 1130514568553513002) (lf 679987) (lf 679987))) (node (node (lf 5704491029) (lf 1035951068658057312) (lf 1071978771064275024) (lf 5704491029)) (node (lf 91882494582086001678942224) (lf 9371810779537410097204) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9002984002601856041108) (lf 9371900864724097204300) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293463) (lf 6272568599774962565128) (lf 3293463) (lf 3293463))) (node (node (lf 1946378253) (lf 954848888547246108) (lf 1946378253) (lf 1946378253)) (node (lf 532535) (lf 837769593363054646) (lf 532535) (lf 532535)) (node (lf 69825498701911) (lf 139653278580836) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277151) (lf 5903624713299868942348) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074117765) (lf 954857688331354156) (lf 7969714098252183502870) (lf 11074117765)) (node (lf 125906229469349) (lf 1008898681950765096) (lf 125906229469349) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 1144016568389795898) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712081577) (lf 1130517865746268182) (lf 16712081577) (lf 16712081577))) (node (node (lf 1302667) (lf 105562176831552) (lf 7674728330355460833316) (lf 1302667)) (node (lf 102816082649251) (lf 1116987273641525292) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966989007) (lf 139650862661696) (lf 14966989007) (lf 14966989007)) (node (lf 2007221) (lf 138002668585022) (lf 2007221) (lf 2007221))) (node (node (lf 3691241495) (lf 7084306414808068325404) (lf 3691241495) (lf 3691241495)) (node (lf 132503030800529) (lf 8855355988668131672116) (lf 132503030800529) (lf 132503030800529)) (node (lf 122609976631447) (lf 9150666036628746534988) (lf 122609976631447) (lf 122609976631447)) (node (lf 3309867) (lf 7231844327605877866504) (lf 3309867) (lf 3309867))) (node (node (lf 6375612447) (lf 8855392004271011168284) (lf 6375612447) (lf 6375612447)) (node (lf 1531963) (lf 918834384642572342) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 1117015860944126048) (lf 1843297) (lf 1843297)) (node (lf 3441003) (lf 6272568601973985820684) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4899282953) (lf 12080701492) (lf 1071953478404145174) (lf 4899282953)) (node (lf 88859811120682653817520134) (lf 123156577386536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 139650460008506) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676909) (lf 138004682457114) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473609) (lf 123154631229512) (lf 7674728333653995716650) (lf 3288473609)) (node (lf 95119232770189) (lf 8412724198492798189612) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298487368) (lf 13690830920) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 2056429) (lf 1130522267685158992) (lf 2056429) (lf 2056429))) (node (node (lf 5972959255) (lf 98966515908636) (lf 5972959255) (lf 5972959255)) (node (lf 12550856883) (lf 9371909858729212428340) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882121) (lf 9371954912317672259668) (lf 66526426882121) (lf 66526426882121)) (node (lf 3391803) (lf 6494001586253917896712) (lf 3391803) (lf 3391803))) (node (node (lf 53330676293661) (lf 9150611967044938924060) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592289) (lf 8855355989767643299894) (lf 4362592289) (lf 4362592289)) (node (lf 1859683) (lf 1130496974085505032) (lf 1859683) (lf 1859683)) (node (lf 3449251) (lf 7969759128750899150860) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 1008892087766876188) (lf 6493974571253223391252) (lf 1138821)) (node (lf 2886000675) (lf 6863008542915004121128) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 136351656640566) (lf 14161633475) (lf 14161633475)) (node (lf 15906676933) (lf 1130511268005314572) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143965709) (lf 12214951990) (lf 6272613645666841002010) (lf 42333143965709)) (node (lf 26940786663433) (lf 8855247897879028072492) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 7822338327135587500096) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194349) (lf 1130496976098770982) (lf 16175194349) (lf 16175194349))) (node (node (lf 10134659219) (lf 1080981567373705302) (lf 130855843004478) (lf 10134659219)) (node (lf 11745452199) (lf 837768493851426868) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 17046683720) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 5903624711100845686792) (lf 3195149) (lf 3195149))) (node (node (lf 102815008792731) (lf 837755297430192156) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638307581975) (lf 1116991671688314932) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354006221012) (lf 9150621006130030886998) (lf 136354006221012) (lf 136354006221012)) (node (lf 3195211) (lf 7969876220142187741192) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 963862688294420520) (lf 1071975468502810644) (lf 1409359877)) (node (lf 88253503491431971867082756) (lf 7896071247040891846696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289221) (lf 864793387868880954) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 1130517865612050452) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046286980976582794) (lf 12483387450) (lf 130852621631520) (lf 7527046286980976582794)) (node (lf 792726454291169416) (lf 837764095804915756) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1062963875027697804) (lf 117660629778496) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007251) (lf 138004682588202) (lf 2007251) (lf 2007251))) (node (node (lf 117108525670547) (lf 1080989263955099748) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751783085) (lf 12080185396) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106488855) (lf 125358016593996) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178785) (lf 7674521149379438624776) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397517) (lf 85769021095964) (lf 88521223397517) (lf 88521223397517)) (node (lf 991287) (lf 864791188845625398) (lf 991287) (lf 991287)) (node (lf 140202833862871) (lf 16107044970) (lf 140202833862871) (lf 140202833862871)) (node (lf 3375461) (lf 6493920523659648335884) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221798021) (lf 1080958477897957420) (lf 6493992586751244533782) (lf 13221798021)) (node (lf 125905692565637) (lf 7822338313941447966760) (lf 125905692565637) (lf 125905692565637)) (node (lf 118211393151171) (lf 116560715481146) (lf 118211393151171) (lf 118211393151171)) (node (lf 136354878750888) (lf 1130491477735243802) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 1433735) (lf 1144019867529101376) (lf 936839987327385638) (lf 1433735)) (node (lf 837764100167843978) (lf 8265096202707324796972) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714443) (lf 9150611986836148224064) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 1130512371275055172) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782145171) (lf 92369446043676) (lf 118209782145171) (lf 118209782145171)) (node (lf 8855234388183685070992) (lf 8265096207105371308084) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 999917878962176150) (lf 123159530176596) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3522861) (lf 7969714090555602108424) (lf 3522861) (lf 3522861))) (node (node (lf 4228112407) (lf 123155772080156) (lf 4228112407) (lf 4228112407)) (node (lf 137451504287914) (lf 1008906378532159542) (lf 137451504287914) (lf 137451504287914)) (node (lf 6510223393) (lf 1144039658134257764) (lf 6510223393) (lf 6510223393)) (node (lf 3375473) (lf 7674521151578461880332) (lf 3375473) (lf 3375473)))) (node (node (node (lf 79174032212100) (lf 98965107064884) (lf 972859988790198294) (lf 79174032212100)) (node (lf 100617059377319) (lf 136350717116456) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120437257) (lf 9150611983537613340730) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192058031) (lf 1130500274231050272) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5436219409) (lf 954875280248963148) (lf 1071971071932629034) (lf 5436219409)) (node (lf 130303739076749) (lf 1116987273641803820) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573325) (lf 963886874261880904) (lf 123709085573325) (lf 123709085573325)) (node (lf 210015244697662) (lf 138004683014238) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 2214764553) (lf 8855247889082935050268) (lf 2214764553) (lf 2214764553)) (node (lf 12550824083) (lf 12080463924) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 9371972926716181774420) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309887) (lf 1071947979906400264) (lf 3309887) (lf 3309887))) (node (node (lf 106113677910173) (lf 94569274638376) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953452704) (lf 116560447045686) (lf 12953452704) (lf 12953452704)) (node (lf 15504023779) (lf 1130512367248523272) (lf 15504023779) (lf 15504023779)) (node (lf 3416479) (lf 1071971069919363084) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3473791) (lf 7305586274501646270484) (lf 155653)) (node (lf 123708011454621) (lf 810740296735686696) (lf 123708011454621) (lf 123708011454621)) (node (lf 1597507) (lf 9371900852629469298742) (lf 1597507) (lf 1597507)) (node (lf 1035953273856082082) (lf 138004682309640) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1138699) (lf 864791188308672519) (lf 7674728322658879438870) (lf 1138699)) (node (lf 127005875364007) (lf 9150611973642008690728) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 918839882200711232) (lf 1663051) (lf 1663051)) (node (lf 1144046262788341966) (lf 1130522264463933472) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10805715081) (lf 14228217940) (lf 7674737344151785357360) (lf 10805715081)) (node (lf 1062946280693858444) (lf 819754093060210740) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178579089) (lf 1117009263874179144) (lf 132505178579089) (lf 132505178579089)) (node (lf 3162371) (lf 6051162634893771505672) (lf 3162371) (lf 3162371))) (node (node (lf 270345) (lf 7527091322972686172188) (lf 270345) (lf 270345)) (node (lf 99517816152213) (lf 8486511179185817124916) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769417) (lf 9150666041026793046100) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227973) (lf 7305703361494888349704) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335431) (lf 810740300963545128) (lf 6125057704176870785044) (lf 1335431)) (node (lf 11476983971) (lf 7896026211044618059816) (lf 11476983971) (lf 11476983971)) (node (lf 46734412161093) (lf 8855446061760190873654) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1130485979774369812) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 1035927979182309430) (lf 8191102050933888303130) (lf 81000833945388945089052676)) (node (lf 3288670217) (lf 7822239236948668891180) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082885) (lf 9150503900445091135552) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177937) (lf 1130517866820010022) (lf 16175177937) (lf 16175177937))) (node (node (lf 12013723795) (lf 15436177510) (lf 7969930296323065118788) (lf 12013723795)) (node (lf 35737416605737) (lf 7896071253637961613364) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972254741) (lf 1117018059967332424) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211535) (lf 7674512142180183867400) (lf 3211535) (lf 3211535))) (node (node (lf 837755303000948874) (lf 7896071240443822080028) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12282282134) (lf 7084387493895012302902) (lf 12282282134) (lf 12282282134)) (node (lf 794653) (lf 131956428636256) (lf 794653) (lf 794653)) (node (lf 3342673) (lf 7969930263337716285448) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630618117) (lf 1026913083346157608) (lf 6125039690877872898070) (lf 4630618117)) (node (lf 99517413499043) (lf 8855301938875533361192) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026932878448541828) (lf 8412580091001303466042) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15504023721) (lf 1130493676490096662) (lf 15504023721) (lf 15504023721))) (node (node (lf 647199) (lf 105557948629003) (lf 6494001601647080685604) (lf 647199)) (node (lf 58827831877675) (lf 105564659515436) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 9371909865326282195008) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 1130517867491098672) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283269) (lf 136348770959466) (lf 117110136283269) (lf 117110136283269)) (node (lf 97318390276241) (lf 1116991671688036404) (lf 97318390276241) (lf 97318390276241)) (node (lf 103367511432038939215151126) (lf 139651667968076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162407) (lf 6051225685288554807304) (lf 3162407) (lf 3162407))) (node (node (lf 87971467575436) (lf 8855355975473992138780) (lf 87971467575436) (lf 87971467575436)) (node (lf 8120606761) (lf 8265006136212335362102) (lf 8120606761) (lf 8120606761)) (node (lf 140202699579551) (lf 139654620758136) (lf 140202699579551) (lf 140202699579551)) (node (lf 3539301) (lf 7674512144379207122956) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122439) (lf 864790093830291508) (lf 7969741119849947774998) (lf 1122439)) (node (lf 8412526037914533249156) (lf 9150503887250951602216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035941177349128326) (lf 117660227125306) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 199018786078762) (lf 137999044558874) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 7600842271574581133446) (lf 116557561364552) (lf 7674728331454972461094) (lf 7600842271574581133446)) (node (lf 24741897609229) (lf 117659287601196) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 9371981922920320254016) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 1130517868967493702) (lf 7986798647) (lf 7986798647))) (node (node (lf 963870386419851398) (lf 774704902646890524) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3691421747) (lf 9371900851529957670964) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 136353669906516) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309873) (lf 6493992579054663139336) (lf 3309873) (lf 3309873))) (node (node (lf 14966595743) (lf 136349911810076) (lf 14966595743) (lf 14966595743)) (node (lf 69823350956091) (lf 1144014369366540342) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025113761) (lf 1130480481410842632) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506545) (lf 7305604284502109274124) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 286731) (lf 1138695) (lf 6051225691885624573972) (lf 286731)) (node (lf 1008911880453079196) (lf 98967321215016) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13356277955) (lf 8855401025763917086774) (lf 13356277955) (lf 13356277955)) (node (lf 1603336999258325028) (lf 1130488178260787212) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 614411) (lf 100064618414134) (lf 7674755344256643710998) (lf 614411)) (node (lf 8486322024707362447494) (lf 810742495758942252) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 113813212455107) (lf 1008911876090298432) (lf 113813212455107) (lf 113813212455107)) (node (lf 9372026984762097385646) (lf 1130496975964553252) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14027071633) (lf 1080980467862077524) (lf 936856480001851454) (lf 14027071633)) (node (lf 4228259887) (lf 8412535051706494795828) (lf 4228259887) (lf 4228259887)) (node (lf 1080978823360118928) (lf 1117010363385823304) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3350935) (lf 630578718783406088) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 8264961085922410414108) (lf 1269787) (lf 1269787)) (node (lf 134152566636692) (lf 8486529193584326639668) (lf 134152566636692) (lf 134152566636692)) (node (lf 123709622509781) (lf 126458199326806) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227975) (lf 891787497708175368) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 837761898996252712) (lf 130851816325140) (lf 1597579)) (node (lf 15235113123) (lf 819747498272145448) (lf 15235113123) (lf 15235113123)) (node (lf 97926090784102505085681668) (lf 8855464076158700388406) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007367) (lf 1130494775867523092) (lf 15504007367) (lf 15504007367))) (node (node (lf 95118293049477) (lf 1116992772206690358) (lf 1071971070858887194) (lf 95118293049477)) (node (lf 97318121824393) (lf 8412535047308448284716) (lf 97318121824393) (lf 97318121824393)) (node (lf 130305886871693) (lf 8265096213702441074752) (lf 130305886871693) (lf 130305886871693)) (node (lf 1085498367919390896) (lf 138000118300714) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7748434236364146507923) (lf 17046757502) (lf 1071975471858253894) (lf 7748434236364146507923)) (node (lf 62126769446953) (lf 8486367063997741006900) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307415701) (lf 8412670172889455689804) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326223) (lf 5903633718300100444168) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236557) (lf 9150449837458353291292) (lf 18143888236557) (lf 18143888236557)) (node (lf 450613) (lf 102266795671606) (lf 450613) (lf 450613)) (node (lf 1567305452520833052) (lf 15301689444) (lf 1567305452520833052) (lf 1567305452520833052)) (node (lf 3490135) (lf 1071978766232436744) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074084997) (lf 1116985075625295912) (lf 7305631311597431685142) (lf 11074084997)) (node (lf 95119098552453) (lf 954855485617012776) (lf 95119098552453) (lf 95119098552453)) (node (lf 56630151028807) (lf 954865381221662778) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712081637) (lf 137998776123414) (lf 16712081637) (lf 16712081637))) (node (node (lf 1302673) (lf 12886040640) (lf 7674638258362913259556) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 954857684640268332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 12885770304) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 138001863180350) (lf 2040053) (lf 2040053))) (node (node (lf 954862087049461892) (lf 1117024658312331376) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 132503030833297) (lf 8265060178308352278580) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881991) (lf 9371954907919625748556) (lf 122610110881991) (lf 122610110881991)) (node (lf 3309863) (lf 6272613635771236352008) (lf 3309863) (lf 3309863))) (node (node (lf 2214846491) (lf 8265096193911231774748) (lf 2214846491) (lf 2214846491)) (node (lf 991297) (lf 8855301946572114755638) (lf 991297) (lf 991297)) (node (lf 1144037465621381278) (lf 9371972933313251541088) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3457383) (lf 5682272791614206427148) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1122313) (lf 918833289358835764) (lf 7305676347593705472022) (lf 1122313)) (node (lf 56628540153895) (lf 9150539916047970631720) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453701) (lf 12483117114) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177933) (lf 1130517866014703642) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473613) (lf 1138760) (lf 882798990016888874) (lf 3288473613)) (node (lf 1351106279510409228) (lf 131952938975276) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62128917192781) (lf 9150666030031676768320) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712106200) (lf 1130522267282505802) (lf 16712106200) (lf 16712106200))) (node (node (lf 188437) (lf 810733699665920028) (lf 188437) (lf 188437)) (node (lf 12550840499) (lf 8486466143189543338036) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348809) (lf 1008922871877861460) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227961) (lf 7674584199774221926408) (lf 3227961) (lf 3227961))) (node (node (lf 1318945) (lf 8855446047466539712540) (lf 1318945) (lf 1318945)) (node (lf 96111964126363120197550110) (lf 8265060179407863906358) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709957996704) (lf 1130491476527284232) (lf 123709957996704) (lf 123709957996704)) (node (lf 3375481) (lf 7231844329804901122060) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548899) (lf 85770967253020) (lf 7231817312605183361044) (lf 548899)) (node (lf 1335331) (lf 8855247895680004816936) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 126456051843126) (lf 13624729795) (lf 13624729795)) (node (lf 15369789637) (lf 1130496974353940492) (lf 15369789637) (lf 15369789637))) (node (node (lf 1663115) (lf 954863185621057590) (lf 1071975468637028374) (lf 1663115)) (node (lf 2751782949) (lf 8264952087519248678956) (lf 2751782949) (lf 2751782949)) (node (lf 112163810721930) (lf 1080969471201968192) (lf 112163810721930) (lf 112163810721930)) (node (lf 24696987696) (lf 1130517866685792292) (lf 24696987696) (lf 24696987696))) (node (node (lf 1812127763) (lf 14362435670) (lf 130855171833918) (lf 1812127763)) (node (lf 11879702699) (lf 837768491569725492) (lf 11879702699) (lf 11879702699)) (node (lf 5839151123) (lf 868424) (lf 5839151123) (lf 5839151123)) (node (lf 3293449) (lf 7674476113383164837896) (lf 3293449) (lf 3293449))) (node (node (lf 10404098780955983101962) (lf 9150404801462079504412) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4228309015) (lf 8855473082258443518004) (lf 4228309015) (lf 4228309015)) (node (lf 1117015867454570708) (lf 139652339056726) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3408201) (lf 7305793433487435923464) (lf 3408201) (lf 3408201)))) (node (node (node (lf 7158066364012550996100) (lf 92368305455144) (lf 7674737328758622568468) (lf 7158066364012550996100)) (node (lf 55528357437477) (lf 864783492264230952) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840311491) (lf 1144014369366818870) (lf 125907840311491) (lf 125907840311491)) (node (lf 15503777959) (lf 1130511268542185492) (lf 15503777959) (lf 15503777959))) (node (node (lf 6346382602072256233604) (lf 864793392096739386) (lf 7969786161343779700768) (lf 6346382602072256233604)) (node (lf 11879653541) (lf 7084387488397454164012) (lf 11879653541) (lf 11879653541)) (node (lf 130305886822541) (lf 8855392024062220468288) (lf 130305886822541) (lf 130305886822541)) (node (lf 1666396739890462770) (lf 1130517867088445482) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5704687637) (lf 123154631311456) (lf 5704687637) (lf 5704687637)) (node (lf 91882494649641645491191824) (lf 918833285130944564) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1098995421161226388) (lf 117661435084876) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195163) (lf 675614715057192968) (lf 3195163) (lf 3195163))) (node (node (lf 18143888187405) (lf 10469572636) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120705079) (lf 8855274924974350483510) (lf 8120705079) (lf 8120705079)) (node (lf 69825364418639) (lf 15435907174) (lf 69825364418639) (lf 69825364418639)) (node (lf 3318163) (lf 6051198665889813790732) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 11543863340) (lf 8191075027137100775446) (lf 13221601413)) (node (lf 125905424130181) (lf 1026913080728682536) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217785703672605851654) (lf 112162668904506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355549855972) (lf 1130522263792844822) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1433739) (lf 1080969472745799744) (lf 7969930278730879074340) (lf 1433739)) (node (lf 6862972516324592599178) (lf 112161729380396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 8412724209487914467392) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 138003205521470) (lf 8523817079) (lf 8523817079))) (node (node (lf 5838921751) (lf 756690504137375772) (lf 5838921751) (lf 5838921751)) (node (lf 132504104607889) (lf 9150503893848021368884) (lf 132504104607889) (lf 132504104607889)) (node (lf 118211661586583) (lf 117661971955796) (lf 118211661586583) (lf 118211661586583)) (node (lf 3375405) (lf 7305631303900850290696) (lf 3375405) (lf 3375405))) (node (node (lf 2080595991) (lf 9150539909450900865052) (lf 2080595991) (lf 2080595991)) (node (lf 34638576115755) (lf 954863182198407222) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510338129) (lf 1144037459111002208) (lf 6510338129) (lf 6510338129)) (node (lf 3457387) (lf 6493929530858903093260) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79791760605864921497911300) (lf 12080734260) (lf 882787994900611094) (lf 79791760605864921497911300)) (node (lf 88859811120685952419553286) (lf 125355600674856) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120453641) (lf 8412724206189379584058) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906480301) (lf 1130493677161185312) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957257) (lf 126452897726536) (lf 7969876238833885413418) (lf 5435957257)) (node (lf 97318390243469) (lf 8855446056262632734764) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553310987325458780586000) (lf 1008918473160097864) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16779215084) (lf 1130525566220091472) (lf 16779215084) (lf 16779215084))) (node (node (lf 188425) (lf 8264952078723155656732) (lf 188425) (lf 188425)) (node (lf 12282388643) (lf 123157382692916) (lf 12282388643) (lf 12282388643)) (node (lf 5973401673) (lf 1026937270387376212) (lf 5973401673) (lf 5973401673)) (node (lf 3473723) (lf 7231871349203642138632) (lf 3473723) (lf 3473723))) (node (node (lf 6509830161) (lf 6715389554328785485864) (lf 6509830161) (lf 6509830161)) (node (lf 35738356162593) (lf 9150503894947532996662) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 1130500272620437512) (lf 6913040483) (lf 6913040483)) (node (lf 3473785) (lf 7969786150348663422988) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204357) (lf 85771235967004) (lf 720657308400746516) (lf 1204357)) (node (lf 11208532131) (lf 7084369471799921393704) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 139650191573046) (lf 15235375299) (lf 15235375299)) (node (lf 15906676901) (lf 1130512367516958732) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957888517) (lf 1008906381149601846) (lf 6493974574551758274586) (lf 24740957888517)) (node (lf 2751782921) (lf 9371756731943835041836) (lf 2751782921) (lf 2751782921)) (node (lf 5436448843) (lf 7896125303430559924288) (lf 5436448843) (lf 5436448843)) (node (lf 132507192107185) (lf 1130500274633703462) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10403094675) (lf 1117010364392734806) (lf 999917870841004094) (lf 10403094675)) (node (lf 16040452267) (lf 8855274923874838855732) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 1026943867054456904) (lf 14430134467) (lf 14430134467)) (node (lf 3244301) (lf 6124985639985762959368) (lf 3244301) (lf 3244301))) (node (node (lf 102814874558611) (lf 102265050841116) (lf 102814874558611) (lf 102814874558611)) (node (lf 100617327796375) (lf 1144013269855191092) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354476007638) (lf 9371981935014948159574) (lf 136354476007638) (lf 136354476007638)) (node (lf 3244363) (lf 1071964472581062664) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483101701) (lf 11275427880) (lf 5903651740395191353366) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 105564391079976) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840311429) (lf 7822284280641524072506) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 1130525562193559572) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046286980775231620) (lf 102263910383674) (lf 1071964474191675424) (lf 7527046286980775231620)) (node (lf 1400875) (lf 9371783753541599313964) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 8486466149786613104704) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007219) (lf 138000520953904) (lf 2007219) (lf 2007219))) (node (node (lf 117110136283283) (lf 1117018060974129252) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849709) (lf 1008905279020531764) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641470535) (lf 126457528238156) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195173) (lf 7969669054559328321544) (lf 3195173) (lf 3195173))) (node (node (lf 86322065875085) (lf 7822338307344378200092) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362510377) (lf 7527136373262611120182) (lf 4362510377) (lf 4362510377)) (node (lf 123710025162911) (lf 16643981418) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391845) (lf 666609714825691148) (lf 3391845) (lf 3391845)))) (node (node (node (lf 73735) (lf 1116987274916986924) (lf 7674584207470803320854) (lf 73735)) (node (lf 125906229436549) (lf 112161460944936) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007486173379) (lf 8412670162993851039802) (lf 127007486173379) (lf 127007486173379)) (node (lf 136355549855912) (lf 1130493676758532122) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 1695879) (lf 1144019866924613643) (lf 972868784883220518) (lf 1695879)) (node (lf 837765199679471754) (lf 8412670155297269645356) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966972615) (lf 9371972915721065496640) (lf 14966972615) (lf 14966972615)) (node (lf 8523800679) (lf 1130517868833275972) (lf 8523800679) (lf 8523800679))) (node (node (lf 118209782210711) (lf 8264898035527627112476) (lf 118209782210711) (lf 118209782210711)) (node (lf 8855301943827497320592) (lf 8412670159695316156468) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 972895731106496662) (lf 125358553464916) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3178801) (lf 8191075019440519381000) (lf 3178801) (lf 3178801))) (node (node (lf 6375596055) (lf 125354795368476) (lf 6375596055) (lf 6375596055)) (node (lf 137451504287898) (lf 1026920777310076982) (lf 137451504287898) (lf 137451504287898)) (node (lf 53332287299617) (lf 9372063007504822370404) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408241) (lf 6125012663782550487052) (lf 3408241) (lf 3408241)))) (node (node (node (lf 756683911430455428) (lf 1080962875944468532) (lf 999881586957074454) (lf 756683911430455428)) (node (lf 127005338443943) (lf 139649252048936) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166948361) (lf 9371972912422530613306) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203907735759) (lf 137999447212064) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9731940489) (lf 13691314252) (lf 882802288551772208) (lf 9731940489)) (node (lf 792728653582860428) (lf 1144008871808679980) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178595533) (lf 14227767368) (lf 132505178595533) (lf 132505178595533)) (node (lf 1720444884563509310) (lf 5460866824533992112136) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 270357) (lf 9150395794262824747036) (lf 270357) (lf 270357)) (node (lf 6863008549520194945170) (lf 131953475846196) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510288981) (lf 1035944469642133588) (lf 6510288981) (lf 6510288981)) (node (lf 3350935) (lf 6494019600652427411464) (lf 3350935) (lf 3350935))) (node (node (lf 123705863954589) (lf 8264916056523206393896) (lf 123705863954589) (lf 123705863954589)) (node (lf 1581232) (lf 8265096208204882935862) (lf 1581232) (lf 1581232)) (node (lf 15369789635) (lf 1130514566271811592) (lf 15369789635) (lf 15369789635)) (node (lf 3359103) (lf 5682272796012252938260) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 7674521155976508391444) (lf 286725)) (node (lf 123708011454609) (lf 7527082322370501181480) (lf 123708011454609) (lf 123708011454609)) (node (lf 4765294659) (lf 117659958689846) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 1103463281961631756) (lf 1876069) (lf 1876069))) (node (node (lf 106507) (lf 864791193073483830) (lf 7969876227838769135638) (lf 106507)) (node (lf 6715398561535624495238) (lf 9372062974519473537064) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175202411205714526218) (lf 954868679756546112) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1144046262788341934) (lf 1130525562998865952) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 11879456905) (lf 1008922873824018516) (lf 1071971072335282224) (lf 11879456905)) (node (lf 1433647) (lf 7527091336166825705524) (lf 1433647) (lf 1433647)) (node (lf 132506252353681) (lf 1144030862041055304) (lf 132506252353681) (lf 132506252353681)) (node (lf 3187075) (lf 6124949611188743929864) (lf 3187075) (lf 3187075))) (node (node (lf 5972959241) (lf 7822239228152575868956) (lf 5972959241) (lf 5972959241)) (node (lf 134152566751396) (lf 8855446060660679245876) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510288969) (lf 9372026969911710318676) (lf 6510288969) (lf 6510288969)) (node (lf 3342661) (lf 7674638242969750470664) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597575) (lf 810740301231980584) (lf 6272631656766815633428) (lf 1597575)) (node (lf 12013854883) (lf 100066832859176) (lf 12013854883) (lf 12013854883)) (node (lf 55530505183301) (lf 9150593966940080570422) (lf 55530505183301) (lf 55530505183301)) (node (lf 1612353544697692230) (lf 1130488178797658132) (lf 1612353544697692230) (lf 1612353544697692230))) (node (node (lf 81000834017446539126980612) (lf 100064618692662) (lf 999883785980330010) (lf 81000834017446539126980612)) (node (lf 97318121824421) (lf 7896026213243641315372) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323595) (lf 9371864829330008408128) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175177905) (lf 1130525563401519142) (lf 16175177905) (lf 16175177905))) (node (node (lf 14161207443) (lf 1138794) (lf 1071975471724036164) (lf 14161207443)) (node (lf 62125695672361) (lf 105565196386356) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544182333624451366932) (lf 1117024657037197384) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3244303) (lf 7969660047360073564168) (lf 3244303) (lf 3244303))) (node (node (lf 837756402512576650) (lf 105563585773596) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 100617260679318) (lf 837769591081353270) (lf 100617260679318) (lf 100617260679318)) (node (lf 696397) (lf 136354475212896) (lf 696397) (lf 696397)) (node (lf 3473749) (lf 8191291192222633558024) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630814725) (lf 92368305733672) (lf 6272613643467817746454) (lf 4630814725)) (node (lf 125905692565667) (lf 9150449844055423057960) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276495052932) (lf 8486367067296275890234) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712081639) (lf 1130494776001740822) (lf 16712081639) (lf 16712081639))) (node (node (lf 81605370723245044590002182) (lf 105562444988480) (lf 7674593222366639472676) (lf 81605370723245044590002182)) (node (lf 58827831894059) (lf 864785693569187884) (lf 58827831894059) (lf 58827831894059)) (node (lf 6376005711) (lf 123158187999296) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 1130522265537675312) (lf 1859763) (lf 1859763))) (node (node (lf 810733704834072708) (lf 139647037456490) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030833321) (lf 1144013269854912564) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215052822) (lf 8412724216084984234060) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211559) (lf 7674539163777948139528) (lf 3211559) (lf 3211559))) (node (node (lf 86321998758028) (lf 9150503880653881835548) (lf 86321998758028) (lf 86321998758028)) (node (lf 991285) (lf 8412580088802280210486) (lf 991285) (lf 991285)) (node (lf 1144037465621446862) (lf 1026943867457142880) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3359079) (lf 7969660049559096819724) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1237127) (lf 98965106786356) (lf 1071947980845924374) (lf 1237127)) (node (lf 8412526040113556504708) (lf 116559507521576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 9371909862027747311674) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 199018785882154) (lf 1130511268944838682) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 1187857) (lf 117656804573256) (lf 7674737338654227218470) (lf 1187857)) (node (lf 26941055082509) (lf 123156845821996) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434569) (lf 1080969471202246720) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986667575) (lf 1130525565549002822) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551422750854) (lf 94568469331996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959857203) (lf 117659824472116) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603593) (lf 139652204838996) (lf 48934106603593) (lf 48934106603593)) (node (lf 3391797) (lf 7231862342004387381256) (lf 3391797) (lf 3391797))) (node (node (lf 10671579287) (lf 139648446742556) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956087) (lf 7822338321638029361206) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709622460577) (lf 1130484879457419272) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359091) (lf 6272613637970259607564) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548875) (lf 774704907143184412) (lf 6125012668180596998164) (lf 548875)) (node (lf 8265006124671624773776) (lf 8264952085320225423400) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13624713411) (lf 9371909859828724056118) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 1130491476795719692) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155211) (lf 100064886849590) (lf 7969930271034297679894) (lf 1155211)) (node (lf 8486322024707295297670) (lf 7822230229749414133804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 927853687049044106) (lf 1026926274868215872) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1144045712428351662) (lf 137999715647524) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14027202705) (lf 1117009264881107028) (lf 972885277557686334) (lf 14027202705)) (node (lf 3154468903) (lf 819754095341912116) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898670224) (lf 15033172040) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3482023) (lf 7231754255613330292744) (lf 3482023) (lf 3482023))) (node (node (lf 32437673631771) (lf 8412535038512355262492) (lf 32437673631771) (lf 32437673631771)) (node (lf 1499191) (lf 8855464075059188760628) (lf 1499191) (lf 1499191)) (node (lf 136903762043093) (lf 14362165334) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260743) (lf 936823494652968968) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 864783496492089384) (lf 7305793440084505690132) (lf 1335443)) (node (lf 8338730055520019054755) (lf 9150404808059149271080) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 9371972910223507357750) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007335) (lf 1130496974890811412) (lf 15504007335) (lf 15504007335))) (node (node (lf 112710479093893) (lf 1116992772475125814) (lf 7231862355198526914592) (lf 112710479093893)) (node (lf 11879653543) (lf 819749697295401004) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 8412670166292385923136) (lf 130306155323589) (lf 130306155323589)) (node (lf 974947) (lf 1130511270018580522) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 17046790270) (lf 8191327260602071187536) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 8855301945472603127860) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098997070630109380) (lf 8855392030659290234956) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3227927) (lf 6051207670890045292552) (lf 3227927) (lf 3227927))) (node (node (lf 2214830107) (lf 9371810766343270563868) (lf 2214830107) (lf 2214830107)) (node (lf 8120623157) (lf 8412553067204515938358) (lf 8120623157) (lf 8120623157)) (node (lf 1826911) (lf 131956697071716) (lf 1826911) (lf 1826911)) (node (lf 3178845) (lf 5534689831825006821388) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13221568645) (lf 1116985075893731368) (lf 7453205264187376533526) (lf 13221568645)) (node (lf 125905692598437) (lf 963862685005971496) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630687899719) (lf 12482838586) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175112361) (lf 1130512368188047382) (lf 16175112361) (lf 16175112361))) (node (node (lf 1433745) (lf 1026926277217255488) (lf 7969786163542802956324) (lf 1433745)) (node (lf 102816082665643) (lf 11543314476) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 131954281152576) (lf 14027448523) (lf 14027448523)) (node (lf 2007269) (lf 138001997414462) (lf 2007269) (lf 2007269))) (node (node (lf 954862087519248516) (lf 6641584557038233780252) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106114751733905) (lf 8412634130898297126964) (lf 106114751733905) (lf 106114751733905)) (node (lf 122610110881943) (lf 9150611993433217990732) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326247) (lf 6493974564656153624584) (lf 3326247) (lf 3326247))) (node (node (lf 2214846487) (lf 8486457122796149047324) (lf 2214846487) (lf 2214846487)) (node (lf 991273) (lf 9150449851752004452406) (lf 991273) (lf 991273)) (node (lf 9371954918370892693662) (lf 9150621011627589025888) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3359083) (lf 5903633720499123699724) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4899086345) (lf 954862086377865268) (lf 8191120063133374562326) (lf 4899086345)) (node (lf 88858040197222780681601030) (lf 117659019165736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964805) (lf 131953878499386) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177901) (lf 1130522264061280282) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957261) (lf 123154362794056) (lf 972870983906476074) (lf 5435957261)) (node (lf 97318390292645) (lf 136350985551916) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192777) (lf 9372062987713613070400) (lf 62128917192777) (lf 62128917192777)) (node (lf 2089211) (lf 1130525565817438282) (lf 2089211) (lf 2089211))) (node (node (lf 2214780937) (lf 7527082315773431414812) (lf 2214780937) (lf 2214780937)) (node (lf 12148170915) (lf 8855401024664405458996) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 8855446078252865290324) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277113) (lf 8191093033839028895752) (lf 3277113) (lf 3277113))) (node (node (lf 4362346525) (lf 9150593952646429409308) (lf 4362346525) (lf 4362346525)) (node (lf 1581121) (lf 8412634131997808754742) (lf 1581121) (lf 1581121)) (node (lf 1013431976446263456) (lf 1130493675550572552) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3408249) (lf 7305631306099873546252) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848892238331932) (lf 7305604288900155785236) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 9150395800859894513704) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 12214681654) (lf 14161600707) (lf 14161600707)) (node (lf 15369789605) (lf 1130500272888872972) (lf 15369789605) (lf 15369789605))) (node (node (lf 1155085) (lf 963870384875814966) (lf 1071978767171960854) (lf 1155085)) (node (lf 22542605918217) (lf 8486313016404165951532) (lf 22542605918217) (lf 22542605918217)) (node (lf 113263322349706) (lf 1116998268757803072) (lf 113263322349706) (lf 113263322349706)) (node (lf 202317723467824) (lf 1130525563267301412) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 3422773267) (lf 1008923973335646294) (lf 130855440302142) (lf 3422773267)) (node (lf 11879702695) (lf 8412553066105004310580) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 16107044936) (lf 14430150867) (lf 14430150867)) (node (lf 3326217) (lf 5534689829625983565832) (lf 3326217) (lf 3326217))) (node (node (lf 10404224882845128286218) (lf 9371765730346996776988) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 3691307031) (lf 9150620987438333214772) (lf 3691307031) (lf 3691307031)) (node (lf 123159866687700) (lf 1008923971389489238) (lf 123159866687700) (lf 123159866687700)) (node (lf 3490121) (lf 7453367386077380771848) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1089541) (lf 954855489039663144) (lf 7674755343157132083220) (lf 1089541)) (node (lf 55528894308389) (lf 7527136365566029725736) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377182403) (lf 9372026953419035902006) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526599) (lf 1130512368053829652) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7526974222789667537028) (lf 864793387331960843) (lf 1071953479075233824) (lf 7526974222789667537028)) (node (lf 11342749833) (lf 837764093523214380) (lf 11342749833) (lf 11342749833)) (node (lf 1062963875027697860) (lf 9150539929242110165056) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056437) (lf 1130522265135022122) (lf 2056437) (lf 2056437))) (node (node (lf 46732801187861) (lf 1117015861950873696) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494649641645491159056) (lf 954862082686779444) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1098997070629994644) (lf 9150548943038434689100) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3277083) (lf 7231799291609604079624) (lf 3277083) (lf 3277083))) (node (node (lf 2214830093) (lf 1008892084880998428) (lf 2214830093) (lf 2214830093)) (node (lf 450601) (lf 9150422830154240180278) (lf 450601) (lf 450601)) (node (lf 12913153249393488019486) (lf 136354877866086) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3490145) (lf 6124985642184786214924) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074183301) (lf 1026915282369413164) (lf 1071944682310991894) (lf 11074183301)) (node (lf 99517413499013) (lf 1080956277062434856) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768226848774) (lf 9150503897146556252218) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1117024664420122792) (lf 1130525562327777302) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1695883) (lf 1116998269764829248) (lf 765703200279183398) (lf 1695883)) (node (lf 783720904639398026) (lf 9150503889449974857772) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 1008911876761583680) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 138003608223806) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546408279781031942) (lf 7527028272577902870556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7084346957107568115856) (lf 7896161325630509187124) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 122609976533143) (lf 8265105231896812109908) (lf 122609976533143) (lf 122609976533143)) (node (lf 3391789) (lf 7453205256490795139080) (lf 3391789) (lf 3391789))) (node (node (lf 4228112411) (lf 9371900838335818137628) (lf 4228112411) (lf 4228112411)) (node (lf 34638576050203) (lf 963870381587365942) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 9150666047623862812768) (lf 53332690018385) (lf 53332690018385)) (node (lf 3539307) (lf 7231799293808627335180) (lf 3539307) (lf 3539307)))) (node (node (node (lf 92918464454789) (lf 1026919680415924276) (lf 891795194289569814) (lf 92918464454789)) (node (lf 88859811120685952352403462) (lf 11275157544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 8855446063959214129210) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080994217999302828) (lf 1130494776672829472) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3288604689) (lf 136348502523976) (lf 7674737340853250474026) (lf 3288604689)) (node (lf 130304007577765) (lf 9150593961442522431532) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901283135817486237712) (lf 1080976068271767624) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2089087) (lf 138004682899536) (lf 2089087) (lf 2089087))) (node (node (lf 5972877321) (lf 8412526031313100505116) (lf 5972877321) (lf 5972877321)) (node (lf 12282388627) (lf 125356405981236) (lf 12282388627) (lf 12282388627)) (node (lf 8120901719) (lf 8855464092651374805076) (lf 8120901719) (lf 8120901719)) (node (lf 3244351) (lf 7305658325498614562824) (lf 3244351) (lf 3244351))) (node (node (lf 6510092321) (lf 7084324435803647606824) (lf 6510092321) (lf 6510092321)) (node (lf 4362477601) (lf 9371864823832450269238) (lf 4362477601) (lf 4362477601)) (node (lf 7181475939) (lf 137997836599304) (lf 7181475939) (lf 7181475939)) (node (lf 3187075) (lf 882782497342472204) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 1080949681804935196) (lf 7231844334202947633172) (lf 1335429)) (node (lf 11476967587) (lf 819747495990444072) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 8412724203990356328502) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369543845) (lf 1130517865075179532) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143932933) (lf 1026920779659116598) (lf 720660606935629850) (lf 42333143932933)) (node (lf 3288670245) (lf 6863008545114027376684) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921869) (lf 112163071557696) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194321) (lf 137999849865254) (lf 16175194321) (lf 16175194321))) (node (node (lf 12013707411) (lf 15033491552) (lf 130856379940926) (lf 12013707411)) (node (lf 16040452263) (lf 864790089333997620) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 1035951066443415624) (lf 14430134419) (lf 14430134419)) (node (lf 3293453) (lf 666607515802435592) (lf 3293453) (lf 3293453))) (node (node (lf 6862900449933387776138) (lf 9371783744745506291740) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12282380454) (lf 9150666023434607001652) (lf 12282380454) (lf 12282380454)) (node (lf 136354476007636) (lf 125359358771296) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178833) (lf 7674737322161552801800) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630585349) (lf 1008898684568207400) (lf 693636810148102166) (lf 4630585349)) (node (lf 95119098552483) (lf 8265006128515753967656) (lf 95119098552483) (lf 95119098552483)) (node (lf 125908377182341) (lf 7896071256936496496698) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071983720075411622) (lf 138004682407956) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 253969) (lf 1080966174479351866) (lf 7969885240535582031904) (lf 253969)) (node (lf 32438747504683) (lf 864785691287486508) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062963875027648652) (lf 963875880487796800) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056419) (lf 1130511270421233712) (lf 2056419) (lf 2056419))) (node (node (lf 99516339626117) (lf 1117018061242564708) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751783081) (lf 1026919677798449204) (lf 106114751783081) (lf 106114751783081)) (node (lf 65427317907527) (lf 13691076684) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227941) (lf 8191029983444245594120) (lf 3227941) (lf 3227941))) (node (node (lf 88521223348365) (lf 112160655638556) (lf 88521223348365) (lf 88521223348365)) (node (lf 532533) (lf 7822284278442500816950) (lf 532533) (lf 532533)) (node (lf 140202833862863) (lf 17046683754) (lf 140202833862863) (lf 140202833862863)) (node (lf 3424613) (lf 7231790286609372577804) (lf 3424613) (lf 3424613)))) (node (node (node (lf 188423) (lf 819754097288069172) (lf 7231871356900223533078) (lf 188423)) (node (lf 6641602578041397330052) (lf 8265060171711282511912) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044291) (lf 8855392020763685584954) (lf 127008023044291) (lf 127008023044291)) (node (lf 136355549839528) (lf 1130494776270176282) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 1433759) (lf 1144019867797536832) (lf 999890383050096678) (lf 1433759)) (node (lf 1417261) (lf 8855392013067104190508) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 1035933474525855808) (lf 16040714439) (lf 16040714439)) (node (lf 8523800663) (lf 1130522266879852612) (lf 8523800663) (lf 8523800663))) (node (node (lf 819742003734659206) (lf 8412471988117571960860) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8855301943827497287824) (lf 8486457135990288580660) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 999917878962077846) (lf 126458065109076) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3211569) (lf 1071944681371467784) (lf 3211569) (lf 3211569))) (node (node (lf 6375858207) (lf 126454307012636) (lf 6375858207) (lf 6375858207)) (node (lf 137451504222362) (lf 1035927976699035702) (lf 137451504222362) (lf 137451504222362)) (node (lf 12986944728738332016672) (lf 1117019159479009382) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3441009) (lf 6272586616372495335436) (lf 3441009) (lf 3441009)))) (node (node (node (lf 92368171745412) (lf 1116991672695062580) (lf 130851950542870) (lf 92368171745412)) (node (lf 127005875314855) (lf 8412724196293774934056) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852041) (lf 9371981919621785370682) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203907735727) (lf 1130512368859136032) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10805715085) (lf 13691347020) (lf 972874282441359408) (lf 10805715085)) (node (lf 1062946280693907620) (lf 9372062976718496792620) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353743) (lf 1008922871206674504) (lf 132506252353743) (lf 132506252353743)) (node (lf 140204511707358) (lf 5534653800828964536328) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 172041) (lf 9371756723147742019612) (lf 172041) (lf 172041)) (node (lf 1482805) (lf 136351522422836) (lf 1482805) (lf 1482805)) (node (lf 66526426865737) (lf 1080980466318524500) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522881) (lf 7674611221371986198536) (lf 3522881) (lf 3522881))) (node (node (lf 123708011454623) (lf 6715425583125804515368) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581216) (lf 8412670160794827784246) (lf 1581216) (lf 1581216)) (node (lf 15369789603) (lf 1130517864806744072) (lf 15369789603) (lf 15369789603)) (node (lf 3383707) (lf 5903633724897170210836) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 7969669061156398088212) (lf 548869)) (node (lf 864779649745649808) (lf 7822230227550390878248) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5033730115) (lf 8265105215404137693238) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542276) (lf 1130484879725854732) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 221195) (lf 864791188308672523) (lf 7674737329858134196246) (lf 221195)) (node (lf 8486285992611741450374) (lf 6715425585324827770924) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328513094859710474) (lf 963875879145504832) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1080995317645164718) (lf 138004682506272) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14026940553) (lf 1026937272601968724) (lf 891820483057057854) (lf 14026940553)) (node (lf 3288719403) (lf 100067638165556) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898670284) (lf 14362001480) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3195139) (lf 6272523563778688778248) (lf 3195139) (lf 3195139))) (node (node (lf 729121) (lf 7896026204447548293148) (lf 729121) (lf 729121)) (node (lf 134152566751380) (lf 9150593965840568942644) (lf 134152566751380) (lf 134152566751380)) (node (lf 8120967257) (lf 123159664394326) (lf 8120967257) (lf 8120967257)) (node (lf 3162439) (lf 1071953477464621064) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 819747500218302504) (lf 7231862348601457147924) (lf 1204363)) (node (lf 15235080355) (lf 8264961092519480180776) (lf 15235080355) (lf 15235080355)) (node (lf 55531042054213) (lf 9371954895824997842998) (lf 55531042054213) (lf 55531042054213)) (node (lf 1612353544697692198) (lf 1130491477332590612) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 112710479126669) (lf 1080963975187660854) (lf 7674728324857902694426) (lf 112710479126669)) (node (lf 92919941079177) (lf 100067101294636) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082829) (lf 7896161332227578953792) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057660081) (lf 138004682555430) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013756563) (lf 16644104312) (lf 7969930297422576746566) (lf 12013756563)) (node (lf 62126769446957) (lf 8265006135112823734324) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530437) (lf 116561923440716) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260687) (lf 1071938084301602824) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 8265006121918684200988) (lf 1286173) (lf 1286173)) (node (lf 4362526773) (lf 7822257256844736544822) (lf 4362526773) (lf 4362526773)) (node (lf 696349) (lf 139653010145376) (lf 696349) (lf 696349)) (node (lf 3490133) (lf 1071971069650927624) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9463472261) (lf 1080956278606266408) (lf 720658407912374294) (lf 9463472261)) (node (lf 125906229436579) (lf 9371810772940340330536) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276964839556) (lf 864793390150582330) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175128745) (lf 1130496975025029142) (lf 16175128745) (lf 16175128745))) (node (node (lf 1187979) (lf 918839886160166976) (lf 1071947981785448484) (lf 1187979)) (node (lf 58827831861283) (lf 9150449846254446313516) (lf 58827831861283) (lf 58827831861283)) (node (lf 5302214727) (lf 125357211287616) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 1130525564072607792) (lf 1728691) (lf 1728691))) (node (node (lf 954848892909928580) (lf 139647305891946) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106114751766673) (lf 7822338320538517733428) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311441748167) (lf 8855446073854818779212) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227943) (lf 6051252706886319079432) (lf 3227943) (lf 3227943))) (node (node (lf 87971467526284) (lf 9371864809538799108124) (lf 87971467526284) (lf 87971467526284)) (node (lf 532521) (lf 8486367065097252634678) (lf 532521) (lf 532521)) (node (lf 1008928926440472734) (lf 8855464099248444571744) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3408231) (lf 8191020978444014092300) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1368199) (lf 98960878764043) (lf 6494019608349008805910) (lf 1368199)) (node (lf 8412526040113757855876) (lf 8265096200508301541416) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035945575865442438) (lf 123157785346106) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1630361895557480490) (lf 1130512368456482842) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1140957193) (lf 117657073008712) (lf 1071971071664193574) (lf 1140957193)) (node (lf 1351106279510458404) (lf 125355869110316) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 53331750395977) (lf 1116998268758081600) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 138004682817606) (lf 2039929) (lf 2039929))) (node (node (lf 2214780949) (lf 8264916049926136627228) (lf 2214780949) (lf 2214780949)) (node (lf 3959873587) (lf 8265105214304626065460) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 8412724220483030745172) (lf 66526426882133) (lf 66526426882133)) (node (lf 3473717) (lf 7305649318299359805448) (lf 3473717) (lf 3473717))) (node (node (lf 14966579355) (lf 8412724189696705167388) (lf 14966579355) (lf 14966579355)) (node (lf 69823216705591) (lf 7896125297933001785398) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709958062288) (lf 1130485978969063432) (lf 123709958062288) (lf 123709958062288)) (node (lf 3391859) (lf 6493974566855176880140) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286739) (lf 810733704162213916) (lf 6272586620770541846548) (lf 286739)) (node (lf 1008911880453079184) (lf 8412526037910170271784) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161584323) (lf 123157516910646) (lf 14161584323) (lf 14161584323)) (node (lf 195719848296484) (lf 1130493675819008012) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1269899) (lf 918834388602028086) (lf 8191291199919214952470) (lf 1269899)) (node (lf 1384489) (lf 7896017206044386557996) (lf 1384489) (lf 1384489)) (node (lf 927853687049044106) (lf 1035933474257174592) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1974385) (lf 1130512369127571492) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 1117009265149542484) (lf 936857579513495614) (lf 1204243)) (node (lf 4228243499) (lf 9150404814656219037748) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898653840) (lf 15301640264) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3178761) (lf 7305541231908302716936) (lf 3178761) (lf 3178761))) (node (node (lf 32437539397651) (lf 819740901202378780) (lf 32437539397651) (lf 32437539397651)) (node (lf 4228309043) (lf 9150611980239078457396) (lf 4228309043) (lf 4228309043)) (node (lf 136904298930391) (lf 131955757547606) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293511) (lf 972852292208803848) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 92368037019688) (lf 7453367392674450538516) (lf 1597587)) (node (lf 1351717) (lf 837761894499958824) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 9371981917422762115126) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 1130500273425743892) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835717) (lf 1144014369970962486) (lf 1071946882005368864) (lf 112711552835717)) (node (lf 11342766217) (lf 9150404810258172526636) (lf 11342766217) (lf 11342766217)) (node (lf 114912724033677) (lf 8486457142587358347328) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 1130512369530224682) (lf 974899) (lf 974899))) (node (node (lf 3557007381) (lf 1026943869403299936) (lf 1071975472529342544) (lf 3557007381)) (node (lf 91882494649641645491191848) (lf 9150449850652492824628) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1098997070630109332) (lf 9150539935839179931724) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3277079) (lf 6124994647185017716744) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 918820090991411228) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362526761) (lf 8486340043499488362550) (lf 4362526761) (lf 4362526761)) (node (lf 53332690001999) (lf 136354743648356) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211615) (lf 5682263784414951669772) (lf 3211615) (lf 3211615)))) (node (node (node (lf 10000375941) (lf 864785695515344940) (lf 7674566193072293806102) (lf 10000375941)) (node (lf 99517145063557) (lf 11274879016) (lf 99517145063557) (lf 99517145063557)) (node (lf 56630687883331) (lf 1080966172667084858) (lf 56630687883331) (lf 56630687883331)) (node (lf 16711983273) (lf 1130514567211335702) (lf 16711983273) (lf 16711983273))) (node (node (lf 1695889) (lf 1026926277485690944) (lf 130852890066980) (lf 1695889)) (node (lf 102815948431523) (lf 1008900880974020652) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 136352327729216) (lf 14027448519) (lf 14027448519)) (node (lf 2007253) (lf 138002265882686) (lf 2007253) (lf 2007253))) (node (node (lf 3691175955) (lf 6715371533333206204444) (lf 3691175955) (lf 3691175955)) (node (lf 132504104607913) (lf 8486421107193269551156) (lf 132504104607913) (lf 132504104607913)) (node (lf 119311441649815) (lf 1117004865827848268) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195179) (lf 720650711330979848) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 954848890023739420) (lf 4228128799) (lf 4228128799)) (node (lf 11511308769138041061416) (lf 9371810780636921724982) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 1144036915261587614) (lf 1080987063388291168) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3391851) (lf 6051207673089068548108) (lf 3391851) (lf 3391851)))) (node (node (node (lf 40134926016521) (lf 963869285632622644) (lf 7231916392896497319958) (lf 40134926016521)) (node (lf 88859811084653856798556166) (lf 8265105207707556298792) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 136351925076026) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676941) (lf 1130525562596212762) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731785) (lf 123151745351691) (lf 130853292720170) (lf 2214731785)) (node (lf 97318390292621) (lf 139649520484396) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750363153) (lf 954875276826345544) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056379) (lf 138004682850378) (lf 2056379) (lf 2056379))) (node (node (lf 270359) (lf 7822230220953321111580) (lf 270359) (lf 270359)) (node (lf 12148170899) (lf 9150548929844295155764) (lf 12148170899) (lf 12148170899)) (node (lf 6510288983) (lf 9150593983432754987092) (lf 6510288983) (lf 6510288983)) (node (lf 3359035) (lf 1071946880394756104) (lf 3359035) (lf 3359035))) (node (node (lf 6509830173) (lf 9371954881531346681884) (lf 6509830173) (lf 6509830173)) (node (lf 4362592305) (lf 918834386655871030) (lf 4362592305) (lf 4362592305)) (node (lf 123709555343520) (lf 1130494775062216712) (lf 123709555343520) (lf 123709555343520)) (node (lf 3424633) (lf 7969732107153134878732) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1106053) (lf 10470121500) (lf 6272613642368306118676) (lf 1106053)) (node (lf 2885984291) (lf 9371756729744811786280) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 131953610063926) (lf 15235342531) (lf 15235342531)) (node (lf 125909316706469) (lf 137998105034764) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 24740957921293) (lf 12214919222) (lf 6125039693076896153626) (lf 24740957921293)) (node (lf 3288670247) (lf 810742498040643628) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 1144019866924679232) (lf 1679437) (lf 1679437)) (node (lf 202317723467824) (lf 138004682539044) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 5570256915) (lf 1035945571099918422) (lf 972891874627551294) (lf 5570256915)) (node (lf 16040468655) (lf 8486340042399976734772) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 16643981384) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 5682263782215928414216) (lf 3178765) (lf 3178765))) (node (node (lf 10404224882845061103626) (lf 7084387479601361141788) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 7986405415) (lf 9371981916323250487348) (lf 7986405415) (lf 7986405415)) (node (lf 1117015867454570708) (lf 9150593984532266614870) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162443) (lf 7674728314962298044424) (lf 3162443) (lf 3162443)))) (node (node (node (lf 872488965) (lf 954855489308098600) (lf 7969930269934786052116) (lf 872488965)) (node (lf 55528894341157) (lf 7822284270745919422504) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 9372062982216054931510) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526567) (lf 1130514567077117972) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046280383705464964) (lf 12483354682) (lf 972865486348337184) (lf 7527046280383705464964)) (node (lf 11879653513) (lf 102266124582956) (lf 11879653513) (lf 11879653513)) (node (lf 936861435992506508) (lf 9371900858127027437632) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007267) (lf 1130525563669954602) (lf 2007267) (lf 2007267))) (node (node (lf 99516339626131) (lf 1035953267681312868) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318524526761) (lf 963869282075738164) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761367) (lf 123158993305676) (lf 1761367) (lf 1761367)) (node (lf 3293467) (lf 7305586267904576503816) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397525) (lf 1035913683047874588) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120623145) (lf 9371783759039157452854) (lf 8120623145) (lf 8120623145)) (node (lf 123710025162959) (lf 139653412798566) (lf 123710025162959) (lf 123710025162959)) (node (lf 3514795) (lf 6272559594774731063308) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 94567328989228) (lf 6272631657866327261206) (lf 13221666949)) (node (lf 125906229502117) (lf 1116985074618269736) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 9371864826031473524794) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131956832239784) (lf 138004682424342) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1302663) (lf 1116998270033264704) (lf 891803990382592038) (lf 1302663)) (node (lf 837765199746654346) (lf 116559775957036) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14966972619) (lf 9150593972437638709312) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 16846274622) (lf 8121147479) (lf 8121147479))) (node (node (lf 100615985488019) (lf 7822176177757792567324) (lf 100615985488019) (lf 100615985488019)) (node (lf 8855301943827497320616) (lf 116560312827956) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 999917878962176198) (lf 9150548947436481200212) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3440941) (lf 7674566185375712411656) (lf 3440941) (lf 3440941))) (node (node (lf 6375596059) (lf 117658213859356) (lf 6375596059) (lf 6375596059)) (node (lf 1414164371814629418) (lf 12214403126) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332689952801) (lf 1117018059967381604) (lf 53332689952801) (lf 53332689952801)) (node (lf 3285391) (lf 7453160222693544607756) (lf 3285391) (lf 3285391)))) (node (node (node (lf 756683911430455428) (lf 1035926879402246196) (lf 936831191234363414) (lf 756683911430455428)) (node (lf 100616656707747) (lf 131952670539816) (lf 100616656707747) (lf 100616656707747)) (node (lf 48933703852101) (lf 9150593969139103825978) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203907735783) (lf 1130496975696117792) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5436088337) (lf 136348770959432) (lf 1071965574374408234) (lf 5436088337)) (node (lf 130304007577741) (lf 9150611975841031946284) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298454544) (lf 1117004865827602504) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 210015244697694) (lf 138004682965080) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 729111) (lf 8486313007608072929308) (lf 729111) (lf 729111)) (node (lf 12550824099) (lf 126455917625396) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 9150611997831264501844) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277119) (lf 7674593206973476683784) (lf 3277119) (lf 3277119))) (node (node (lf 87046201075363972919820304) (lf 7527046293573482151976) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1441187619047604256) (lf 7896161326730020814902) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181492323) (lf 1130511267736879112) (lf 7181492323) (lf 7181492323)) (node (lf 3219847) (lf 130851279454220) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 1116978478823964700) (lf 7305631310497920057364) (lf 1597573)) (node (lf 12013838499) (lf 7527091329569755938856) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 8486511180285328752694) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 1130525561656688652) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 42334217805837) (lf 1026920779927552054) (lf 7231844337501482516506) (lf 42334217805837)) (node (lf 26940786647049) (lf 7084369473998944649260) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 8265060184905422045248) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194289) (lf 1130512369261789222) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161191059) (lf 15033524320) (lf 7674737355146901635140) (lf 14161191059)) (node (lf 1071953480082866342) (lf 7527136372163099492404) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 963886882651390098) (lf 123152416637000) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3326221) (lf 7231790284410349322248) (lf 3326221) (lf 3326221))) (node (node (lf 711654513434574986) (lf 864776895194464284) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12282380438) (lf 9372026952319524274228) (lf 12282380438) (lf 12282380438)) (node (lf 794709) (lf 126458870415456) (lf 794709) (lf 794709)) (node (lf 3211601) (lf 7969885227341442498568) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409392645) (lf 1008898684836642856) (lf 8191048005539336503318) (lf 1409392645)) (node (lf 99517145063587) (lf 8412580081105698816040) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026937276964839618) (lf 105565599039546) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16175128805) (lf 1130488178931875862) (lf 16175128805) (lf 16175128805))) (node (node (lf 647185) (lf 1116994971498381370) (lf 1071965573703319584) (lf 647185)) (node (lf 58827026571307) (lf 7822284272944942678060) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695823) (lf 8855401031261475225664) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 1130512369932877872) (lf 2056403) (lf 2056403))) (node (node (lf 117108525670533) (lf 1080990363466727526) (lf 117108525670533) (lf 117108525670533)) (node (lf 132504104607919) (lf 1035926877187407924) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641372183) (lf 131955086458956) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260709) (lf 1071939183813246984) (lf 3260709) (lf 3260709))) (node (node (lf 720662262378037388) (lf 8265060165114212745244) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8120705077) (lf 7896071254737473241142) (lf 8120705077) (lf 8120705077)) (node (lf 140202833862815) (lf 136355548954736) (lf 140202833862815) (lf 140202833862815)) (node (lf 3457381) (lf 7305577262904345001996) (lf 3457381) (lf 3457381)))) (node (node (node (lf 319495) (lf 819754097556504628) (lf 7305658333195195957270) (lf 319495)) (node (lf 8412526040113757855906) (lf 8412634124301227360296) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023109831) (lf 9150539925943575281722) (lf 127008023109831) (lf 127008023109831)) (node (lf 58830516477995) (lf 1130496975293464602) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695903) (lf 112159514787912) (lf 130853024284710) (lf 1695903)) (node (lf 26941055131685) (lf 9150539918246993887276) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 8855473088855513284672) (lf 16040845519) (lf 16040845519)) (node (lf 8523800631) (lf 138004682801220) (lf 8523800631) (lf 8523800631))) (node (node (lf 963857191810515078) (lf 9150341751067296202780) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8855301943827363070096) (lf 8855392017465150701620) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 999917328870719638) (lf 14227947604) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244337) (lf 6125057697579801018376) (lf 3244337) (lf 3244337))) (node (node (lf 10805829787) (lf 10469851164) (lf 10805829787) (lf 10805829787)) (node (lf 1126002723126591642) (lf 1080963973643829302) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025179345) (lf 9372063008604333998182) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457393) (lf 693631312589963276) (lf 3457393) (lf 3457393)))) (node (node (node (lf 92368641532038) (lf 1116991672963498036) (lf 7305793441184017317910) (lf 92368641532038)) (node (lf 100617059360931) (lf 8855446054063609479208) (lf 100617059360931) (lf 100617059360931)) (node (lf 12101460473106039095364) (lf 1144016568390074426) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 140203773452495) (lf 1130514567882424352) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879456909) (lf 1026932874555457612) (lf 130853695373360) (lf 11879456909)) (node (lf 1062946280693907596) (lf 6863008549512073887796) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132506252353741) (lf 116555346772040) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114808558) (lf 5682227753418909384712) (lf 17114808558) (lf 17114808558))) (node (node (lf 5972860937) (lf 6863008536317934354460) (lf 5972860937) (lf 5972860937)) (node (lf 3557072917) (lf 139650057355316) (lf 3557072917) (lf 3557072917)) (node (lf 5973385289) (lf 1117009263874359380) (lf 5973385289) (lf 5973385289)) (node (lf 3547567) (lf 1071950178929688584) (lf 3547567) (lf 3547567))) (node (node (lf 106113677893777) (lf 6862999535715749363752) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953452704) (lf 954863183674900534) (lf 12953452704) (lf 12953452704)) (node (lf 15504007363) (lf 1130522262853320712) (lf 15504007363) (lf 15504007363)) (node (lf 3408255) (lf 6124994653782087483412) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p37261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a6e1c98e46a533376416e86c10dde4a641f1929b011e099c1cf8bc907fa0fec0ef833d034a0b5c08d8e4702d638b294ccdd92532099c94d529f84ce023c35a86c10dde0e7c5e48b0d07fa0e1c0ef811b03494a6e16e86ef1cbe024416b831b1ce1376694d8dd9253e0f8c95186c105660fec5e492a585520e72951c2dd0d6a1b0472d82df05c63984705838525422f2458683fd06fe4a34712529f8dda30cc94f8e5b05be398436092a1855a0e7294fc6c10dda0e741528e6107f60fbc6744dd9a5361bb41f383e119d237646f0c3fb054a0e4472e4dd98d821bb472d9185173608dc6ec864f075a378294dc6c10dda4a6c1f383e119d24a748c283ab17354a7615983faa537099c360839f18294a6636086ed073e30ca94bd28d08014a5616f8e5aa527011c07d9166a5231bbc731808f04ce392c9488e7b03be069408d81691c614a46133816d1c95099e0f28266a51f023c377811b0376068a946c0fd241d4a2e0b681691c4e4814703528980961f7a943c2971d414a16376868d0c8e1a22941c4d301c54a0691e828f1d3209b410a82b51d1549fe26f85caa4fb01243ef526d8996132493651cd819603448e6527ba4f649f470381a91c1549f60d981ab1c4949ee7138e59035e3832938c6ed0d0a1a3434784bf0665497e938925f1c25462e025918aa4f305b472652779d62461c75752658922499424b8037014549d63f48746a4e703c40758de2a4e30b941708e8a8e231fa4388526f9bf6461c6fc526d9d42461c74f472d80ba03143968154a4d703e4062476f8ffa1dba934c10b0bca083a933c40d0979499604991870922386c2538ee2a4c703d40788deaa4c34884198525f85be383a92ec7f70e31474e8e98330a4b747943555259a48645aa92bd1410f71495677192311de547a635991e90f71494e080925180a202ca927c08900be086491b82cb0e8a1fdc3a75219a4321d1a926c2030801492e02f9236a463136c91852498e421fd438b524780a602da922c08d008e02ca921c06500f2484e02380490389479626691e48e171e44384c0c50e161caa382c7430e961c14384870f0f1e484a920c7250189484e9098072a47f1fa43c542f185e20b5a91ec05f00c23a7a91dc4d70b9d48e610982daa46f086413752358812115a8f2c08d23c948ce204853f08ad48c6376922aa45f00b416d522da40a39e2915c5550b9d48a676091871d7d099e0478266a44f01248b45225a30e3b92911ce67230e39a28aec04b22b90cce19980c4a4431fdc3ae521f81261334071521d81ea0fd48ea521b80ce01ea396c72d24331fa439243338e520ccc3b1c7090ec5485e1518de8a42b074c0eb8e54a427001c2295211810e022472f520f811a06f48e6520d811a069c0d480b3009e38a239ac7d70e69482e377822305b548268c1832ca40f0d0403d51eda3da1d0a902c1b923e5480e153807aa4031fd43a151ff80c601da8fec7f70e6547ee07e8400a3f31fd43c351f7818a1ccc8fac7f70e45478e8f18728a3e71bbc8f8c08f0341473e8e781ab011a38828f7c11902b91cbe39787d70e9147b63fa870ea3d7125c24251e98ffa1f928f3c0f71de947962538490a2eb024c8ba51e384da4786384874aa3bf080c2f551dd8ffe1f3e3fc87cea3af1d2c06287090e51099e37791d684bf097c00e8266a3b7023c8eb51d9843209b28ebc1210349475619691d3818a47463ad87f50e41473e0d381a9035638f471091cd809e02ca8e5c4cb0992472677391871ddd471e8e1807aa38b086c142450f8a1e1be23efc06300f91c3638687dea3871bc435e86b50096013431051c1809a01ea8dfc6d30df2450e8a186e8a37b03ec03d51bb820601da8dcc251230946de37791b5811e06928d9c40b0b92118c8d8c4db0bcd1bfe33b86fe8dd71b3c2c686ea844b089411386c8a35f1b3c37951ad89da1a5a8d5c6d50dd11d963fc8764a3531b441b48386a34f087c01951a58d9614542c681410a5d468e2269128a3431bb437f519f840617ba3d4c7fd0f51467637783db07ba0ddc16a519b87fe46661a9833f01c5465e016802f0c05465605382010385464e115831b05a9464618c82d4a31f19bc21b84b48ff71bdc287c6910ff61ff43ec45078a0e033c287518d8d9a14b28c5c063056a01f28c4c383023a05128c3c09309aa104c24a51858da20e128c1c7430fea1d6a1efc6ef07bd460637686f2a2ff033c06f82088f1b1e348bec7d70e5d45ee1b58384a2f3035406d8032843f087c11086c8a2ef01a426a8460a2eb135c24a5173820607841035171823e147a8b7c6c30ab145b60f185c6a2d7040c0f08208a2d3040c8b3c06300f1084608c814684170844065820aa2cb1b2c37551638bc64586268850c98ff1bb43778c7ea2bf1bac32e42b180c60414158807aa2bb018c15a807aa2b704241ad51598f0e455e3fa879ca2ab134428680cb0b951236049840d0919172626780690816118a2e2c5c901be17128a9c1e30bc613442e544a380c6041c03c448d894613342465151899e118235cc51b0a3a1b1c35c8385229f096c1238032a29b0c6c16b514b84460b4a8a4c7ed0f771fe43dd51478ce61bca8a2c11f025207028a1c7eb22831ff43fd513f8a2e1464019513d86ce0f841eb513b84460c6414651398ad6139c8995137864e0b9a89ac4e909da3522899c44d08fd) (ReplayFast.packedGroup 6 0x46c0d181a70146125c2488e4f093a4b1e7288a971cad4b161f682dd06a905e613381df1c824a3c0bc8e22a58702240428e4705de3822960c4c90996393c8c38e4ca57b077c1cc92bca57f077c95ec16d1cf54aee75d83991c914ae68e58ef8a3eb005406291f50e0d1d463d98750a56f1a7c34252b1a56239c263fc21d18fd4ad62a7863ca56701940f4854d02bd4ac61ea8eb88e6f075404387368f071fa43c152af8ef61e42956c69f06b90bbe04686ef05de0b5a953c69f0d111cde1f581910ef21ecc39b5249a4920312950c7230189455e06284f722ae1c8294fcea907aa3aea945c091158931fe377809105da0b6243cc16910f12c6663f8b18a4cb032c1aa526187aa0b22928c06714e9493e04482c88343023c377831506aa032c07f81a1242f46dc08d81c682ff05fc0ba8e22a3871bc437783030602389618982da958b1bbc562471d8e521c7406284c50992132c9328e7e8ee31fe43b84de1811e1bbc0d091b70236071c04a82672516388c43cc1791c811d763ae82671bc201da3aec75d2386398490b88791c4a1d74147927ca38721e4712875d051e470c0318049020a01ea8e1cde900ee1b041cf80770d82470c03b86c1073a1d74032828f0542396c10d82870c6239c2905c6c1073947161e38c908e3f1dec38f51c3862a0e72714c7b30e392e6e07f82f306a92c3604680ff05e64942384c7090f452b16111831905b5273e0978133139d21e60968ab90eba0f043ae828f10f205f40bd8de91cb2040c03f4ab98d6a1b041c3494784ce1bb406f89458d12395a452c315050901de03b8ac5128e0f9c55c875d0d6a1b04376838707522e6a03bc94500ee2ae44528e2504ce05cc71148a582fa01de03b8ab91bd23794133816b1bcd01de55c8ac5128e1d7408188a5051e1ad436086bf00ee012c02691c3071214cc6148b0d17fe08d40998e28928b25144a34e838036011c0e381a29573251c3778ab9011e046c0d181b7128931fe63f8e41030a379a63fc17502e237aa58cce531d0605b46ff494598fe0ff458c48a58dda25141f388a49573251c63f8b190eba0a3c55c8e3f02e637a46ecc063009201dc0828d9582060ffa55ccac5128e31fc58c86ed00ca04640ae80dd01be07840f483ff1cb239bc55c8e710d121a8473585d71ba60f9c6104ab9928e31fc58c8ab91ce12b163778c6a95731bb41ff85eb062e134c54bc6a10d1129d618a91c4928f29d44a3875d1cc60f0494f4a75876a1d724a3c3c70eb91fbe3f887ee8ebb1d7453a48bb8e52031242bce6304ce392a3d5c7ab0f6e20123aec6ef1176251c42b8ab904ce376475d8e4b00ba1d7473d81cd152e037406f81e71daa2b1475582db241600c474e849506123b3c04584c924392b1607a86ed01120c1c76b86890d1a1a3c31191d3249e132c74e863b1d992a5e1338dd90eba39ec42b86ef034a00b454b8ac51dae39ec72586bf250a134c26f84dd1da23b542f58ecd0abe175c29f8d94958b3aec7558307011203d437680e11dae0c7474e924f0432188c16586830e9e1a3c9304a978dde2b123aec8571bb21d7413386ef03be0694902802d02362a5c562c2db06363b5a54bc6b50d821bc417f8ac5073e0e1c55683a7152d1d7675d86ef07da0ffc0ef81a503424814016811b034e385c718808501d600fc05087190fee1d741968305060e4a6616d8eaa9bb3099c6ec92991bc31b041cf4dd98d820e7c63fc3ed0dde31fa55cc6ef1cc62ae495083ed18ff37646f08c7ea543398c55c894725330fec58cc6ef25312ae655c86c115f709e41ce4ab9928e22ec55c8b191cb92ae673188570dda1bbc90592a115722bec1f183fb15894a8637882a905f94a666ec8c469633251c13483fb1631215e3788091011a0bfc42b4b19928e398473186ef255a398c360839d1bb1251e45d89470d822c64731929906824a846ec52a384fa0e7294ccb191cc6251c36086ed15f60f9c9508aac9bb31bb46ec83e107ce33a26ecc6ed18660f8c5e44b1984ce023c4a386c10dda1bbc1cf8b1906820ff457d8aad03be0f9c95381a496331b041cf89470dda37645e48ce907ce2c647254dd98d820e7c4a386ed1bb20f8c1f08c329bb31b041cf8e4b16320acc35a86c1070a0ef45864bb197fe167c6104b19872a0ab474e49478d6a1b043778c7f15720d04623894704ce0e7c5d883e51c960e541d38e9d16320a941c24947a562398a45dcdd9128e4abc45d4de187ca2ec245dce630dde22ec16e92b1188e0cf416b8e5f254637841c88e5b25323972951c2dd0dde22ec73192b1188e0cf416b8e5f0d822ec495182a507394ac663f86c10dde0f949508bb0a55f31fc35a86c10dde099c1cf8bb1255e311c1f28e4b074e0e5458c8e9d05520e12957c6ef0d82099c1cf8bb111761ad41fe81df034a046c1c383ab163137664a392af05ba4a6c1338c7f0d821bbc1fd839f188e2ec41f28ebb1d560fd41708dd91cf54abe4a386ef1cc639841fd92ad87de311a955c6f109fe1aaa954c3350d1e1a0a94cc2df055a398237dc6dd0b621bea4a3c9471cc6099c7259299128e398c13392a79c96046c0b58e30a537023c37792a6a53346dc0ef816f1cf537660ef92051c2d251e16e86ed0dde376494c83e707c2251c674929b1cbe0b5c18983faa5371bb44a382dd0dde099c94d92a785b20b5c01680dd236d)) (q (ReplayFast.packedGroup 6 0x1d3c1ea8e2705920b7446d4e2790f24b1c1ea817906664a2c90892390392016c94c80c50e4e1f5c3bb91d10196037406b8213055a4a2c94c8285071a1aa471383ea91b70ccc8e880cb01ba0ab446d4e0f82f20ccc94592112472072402d88792532031439387d70eee1c943f4878b0e461fdc39987210fea1c3c8e880cb01ba035c229862325920a3c1528073000600dc01d81911ce6483470752c985160d541c683ed07d54b1602d80c50e4e1f5c3bb87250fd21e2c39187f70e9e1c843fa870f007a11bc202845300e6188c14782870516084c1c682c9258a0faa936c05b003a00d493652c782f239c294cc30f1d7149b6039828f050d48e643c84cb1df2078c912c1e91d0e05b472b487990f20cca3d1c7a10f461fa43bd878b0e56114c062840308120c3c24a8eb0a2af175c8ab49998356266231dc6ed0c75488e1ea8011032d47468e8833310f23b228e8c33310f23b5c8e8833325161c240c1817906664a2c90881c900b63a1c95881e103c6395c77c91cb018a1c9c3eb877724720faa8e8c3ef1dad39d68c38eec988314fc39648b59dce131c77747298e420312384d2c306163aaa199c1790392037c06e80d100b61bb437788b50e52078491286890d1e4b1c3848e5d1cea3a74752926d010e03bc8e883ff1d360fcc19982dd05ae1a7474c85eb1d460f542eb8c40a3a34aec912470981ba489439481e1116a034402d86ef25321c2474280ef24464aec76383f32306084c10c91d0a4471c2491288b505324aec76351d185b63ada384d2c701be037437692250d1a188c39481e102f20724068805b0dde4b243848e5901de38248e882db0062084c24a91d7011639a28e8d2111cbe08648eb4e098992132c9114709a5924b1c06f80dd0dda489434686230d121ca40f081c900b6021c38491d125be475c26484cb1c114b7e07880f31cf21a8474051d181ba0344377821304324b7a384c0ef010e4b2494c92c701be1bb406e92250d121a3c0e4805b25764ba438480c507e6474419a52e981be0374376868d01a21bbc26484cb25ca0fcc8c1821304320b6c93b52e58c5e3afa964c0df0dda037491286890e52078414c92c9257603bc34e8709098a3b0a384c179244a4b9c043872903c2037c37680dd0d124b2496381c900b61c2497252e7a5763982964d2c91cf14b9606f86ed01ba4894344868f0d1a4aec317869d1d7e3b0c2eb847309ed4b861ea8c66a5334b1c06f80dd0dda489434686230e52078445a81730392016c42b8e7b25323b5404380ef25c6475c14c92e0a5c713242658ecf230e3b32963d225258e0c4418492e1a5763aea963d2251d3a0c2c95d8e9aa5833a9c1888ed6a44b1ca40f081831d0d390e1a783fe928b4894776472982e6395c0b981791c7e22d472a80d101be1bbc06e87291c8e0b6c722821d1c860a549608945010e072402d86ed0d1a1a2431192e123ae0c4472551d7a3ae09ba394c173116a39549608e45128a05e471f80870392037c06e805b0dda0c3472b868d0d12188c963826f0e961ecc39480c525c303c40798e490d423942963c2992576392245ac17303d2391445a8299258e392295dc0df01ba251e37692a6916b05cc0f48e4b03c639041f8817303d239144a28e4b0622037c06e805b0dda22d44a3826e928b037406886ef0426086416d8e46916b016c0b981e91c9605e471f8e4503c6390407788b50622037c06e86ed0e861fd43ad92e125760cd43478944a5c307a40b992c781be037437692a71cad22d604383110392037c06e80d10dda1bbc45a874b0e861d1c3d987f50fd21ca43ad8775018a0fac1ea8e4705b60b5c01882dd092a0cb47278e4909824b1a8c1c30901be0374376868d0d12188c347826f23060cd296fc2db1ced4b763fc87e78fce1aca714c0a11c521d2a96dc21907aa0b7416452d98d520d7295ec6ed0dde4af41f092d787ca31c296ac6ed0dde2f0466883e7187d4b4e1ea83eaa5a3037c06e86ed0d1a1914344529981ba0344377821304324a62967c5370ba21712966c6230d194b2e75c8c7f1d2d05e60b98178a5870c3c1838ebaa57f037c06e86ed098e3b9477c863b8c761a32931c3931d9d48e61c98ed682f3099c0bc8e4510f2395a90cc5d709ed389e1f6835c90f3037c06e86ed0e3b18c4346417983be079c13381c901be037402d86ed02f21c747208e4b1caa03bc18892c110f24b0c06287250fd21d1c45a82951c8631fc723821904ea251e311868d1cad22d606e80d10dde476413692391c8d21e6133871d1c960c440ef8e4101de05e43608269074a016c1ff8e4905320fcc44389468e3b077c03588b50e3a03bc9318e788e3b22d40ef871d053205b473c471d82f2077c0f382670392037c068805b0dde4afc188887902da389c742928f023638340d18085034e48643a587b30e39486606e80d10dde476413692391ced09ce90c8272a5931a7c74352bd8dda1bbc60d83e31755382673f91871cf9236e3548358916b077c06f80dd0dda05b49538e8682f34af40ef826700b61bb43778e411c9603bc188817907fe4aec14c83f3128e22d41f388da928f099c0ef8e411c960fcc0f38e552582072406e80c50e421fd43ad83350d1e251a0bcc26703ce39549608e4b0622077c72080ef0392037c06e80d100b61bb437792c3018a1c843fa871702f2382401b88791c46) (q (ReplayFast.packedGroup 6 0x4b3a97fc067062a038a76dce1d05de3aca627ceb905de388255ac6ed25fe47224ccc09309ae125420686ed00da172c24883d505761bc437792fb1db647948a985df09fe0bfc1ff89991dba313c55a832718713b7623a846f1db926660c581c30dde3af470a8e7908de266276dc30f00b63a8c7618edb053200f423780730e1e1fd43a19314a5ef024c24a840d004a1244378831525ea4bdc071463b863a18ea97dc6ed25f53bae376806d097e172c26384c31dd2454c2ef8e7f030a3baa98fc6ed25fd4c66376806d262e173c77393190a9605d477b531d862a251a98dd2551ca14b9602d862323ae0a6497253199dce48c472b52f983aa021c97c531789b6137c773531587224762989c4751ded4c4626884df1de94b3e02d86ed08e6114496784f2a61f024c26b8495081a1bb40368483031649dc75684c308de3ae475991e5241a454c70981c3062e39dc1ff81ab1d520fcc4cf530d8dda136c2e785cb01c6152c08681090bdd0bc603686ed08120bc423a84731dee3bd426885df0b950bc6048806d00b61bb4377845100e614dc01b803b0b9e388474b80e105e14b2e39287e90e8e3ae40488ac51d4e4b04036805b0dde4b2c1898295042a0b6c1368023005a0e341cc815d1cad3ad637684df1d6a4bfe18e871c9d6b1bb403684df0b9e4bf498392ff261648c42a593051d6a05d4723530ba6123b8475784c11d223b8a984c4c709863ac47488ee8a60f0c2c1888e9aa5ff01b497e84df03aa021c02d86ed018a1c943f4878b0e8e4bfc9838eaf26020c6c96653078dda137c2e7853703aa021c91893051d324be472353058dda0c6c981c62f0d194c0602d86ef1d3e3abc75f809106360b6c14c821304dd4bfe376806d09be173c29b85cb00b60644204845708a2188c23a84730d1a0c6c75985df1d6906467588e9103214bf637684df25f70c5c95352f982260e6439642ef86260bba97ac09325e948e62669238a5ef03fc25e52f5899a0434912d22509294bce02d8ea71dce3b2476f8299007a11bc03952f1806e0292977c3911d41483604984d9092a0094376920d0d11491e260805b0812491a976c05b248f11cc2294e9585ba491a0bcc05b0dde2b1416d8ea5043a0c440bc8e94a5d703c40738e1482af055c06252e98f3a13d296fc2190532475a963c4d30dda0cca8e8c6ef01220b6c01191d0a41b024c9068490a3a31bc4377809105ae0b6c071821d23a14afe29b815ea4f31a3c19a52398126124424a8503244b009407151e3a3c60312906c50301c547460808302a39f1bbc048831b05b600c426c84948323016c3778eb11dd20244562831b01e60642748c4d30dda0c6c199c69d0d11064616d84731d4208741888e9102f3031414a803b02af1c94388807280db1bb406e80df02f2055c07880f300da39847358a97258d01b60c881570dde01b46264191a39e037406f833302ae03c407981910d423bc28e7c0dd01be0ccc0ab80f101e606443508879a5163ae2350c6ed0d1218ec75f86a11dc506460c881e303c20ccc94586ef0d7e11242af88791d723b5c1ea8c631c1f3be429f8e568323055c0778e8702ae03bc06f80dd0dda4b7c3444157866605e406f80dd02ae0644733863b258d06460ab91d102f20ccc94592110392037c06e805b1c1e07840f18e330322031439187f70e66473c31d8eb91dcb395c7728ed6a39f39347578ecd1dcb044c1ea81969c1f383c9128ee49c1f037406f83331dca18ec7074ee582ae0ccc06f80dd1c6621e419991d102ae06440bc928b2422072402d80c50e461fdc3a787332422072477281951d723bc61ea8ed69dcb07240658eb91ceb3a1c76b91cf07aa0b740cb800f05911cae39580c49c1f07a40ab8e0e9ce74a2c757863b1d7138ce719830f1d9a18ec76b4e33a5163aac757863b2531383e93c8e7c91b74a6476b419181be03740c891cb1dca4afc73a41918dda1a2431d86a11dca1314771415782ae21e476b4157a47221e40bc8333251648440e4805b2532031439187f70e6606440ab81e124224ac40cb81131cad064643c92c682af0ccc94588791d72055c46d817906664a2c90892390392016c43c9299018a1c9c3eb87770e461fdc3a7873323a2032c06e80d707aa4b140c88011001e044c16482dd1c1e11d423982ad1de2394476d92c906b207a432285eb1c4e044471c4e278a5616720abc17906664a2c90892390392016c43c9299018a1c8c3fb874f0e66474406580dd01ae03440d3815724f638641ea92c5032e003c08882c91c660b7402980b29c3339dc0d48e2c82af069c46d817906664a2c90892390392016c43c9299018a1c9c3eb87770e4a1fa43c587230fee1d3c39991d10196034473983d502ae065c7138011001e386416482dd0166383c2398e1c9ce7069c46d817906664a2c90892390392016c43c9299018a1c843fa879d019603447598e7708e606ac709804f016a125c0f784f29c4f06ac73b8e73042e0b8c1644e1986664a2c43c9299247247440bc92110392032c06e80d700ae013c70992c51c31055e0d3833325164a640bc81c90196037406b80d100b61b0410d82a5161a0a1c142927b0c460e3402a83eb07da0d74322839f03d2056c0ab85eb0b3600cc201845308ea11cc77848db86664a2c43c8eb910f24b1c0bc83332516484491c81c900b64a6406287230fee) (ReplayFast.packedGroup 6 0x4bb40d883150f4638cc062921925da4c740d847a3a5da06c4945808700b611cc3d1931511b6031476b87250fd21e2c39187f70e66021c036805b0dda3be42e7853726754c5623981b125164c5499e8ed4a62b11cc036805b0dda173c2e585370ba24c5299ec6ef25c34cf475b47a383624a2c043805b0f46236c06292199dae4bb40d883152516019c0c5806d0dde486408480e3256222e290cc5ad25c11e8e23992ed09c606c418a928b00ce021c036805b0dda1bc4344868f0f46486473d810901c602340498e1709723b3c9aac49d11f948662d6931122ad1e8e0d8831525da1bb434686230d121a3c9458067010e01b402d86ef0f4604240718093117224b495c83e901891e8e2d6847309c6021c02d86ef0bd61e8c99e8e768f47175c90c891f0f454cfe6de8da10b62363299bc6ed0dde31c463385b118c54bb6976933703aa4d1c26d8ecca66f4cdc76b81b125164cdc46d808700b6031499f92eda66e4bb49a8c1d51dad4bb699b8ed703624a2c99b88db010e016c06287270fae1ddc39287e90f161c8c3fb874f0e661c843fa870f08e6033c18a806725960f540cb80110006003c97680730592188c14782dd25914d1e0ea81d71da94cde0d892b7862a1bb431892b6a623138c0f585d70bd64c42989c6ed0dde4cd41ea85b118e14c4637686ef18ce369c6d082c507d23aaa95cc7250fd21e2c39187f70e66491c97693331d9d09ce13980c48e2f0c348ec41b18e2e06c476892b91dae2a5e3768317152d4ae638b81b11da2134c76b41b18e2e06c425f92b925f64c6425f86ed00da172c0c586ef089222d477a92f5091a177c1898edd2562313295cd2b9097e4bea0d8c1d50e2e021c02d81b126224bec96080c50e4a1fa43c586ed00da173c29b85cb00b63bd498c85df26264cda0d8d34725f63a9c0ea808700b64d1c97d92c1018a4b0438b87230fee1d3c39981d5010e3bd4965810d07aa08640ca8197059239d408882dd1c7a06c49468e20a68f1c5c9a392c126a14d4e77384cf1de94d460ea808700b6031439187f70f321ccc77a92cb099a3bbc9a7c3d5269b488c9a5c195269316a4242534781c2036c0ea8717010e01b402d86c109b2134c26e8ee91de63a8c77184090622031439287e90f161c7c91984571ca21e4629b87908e3f1bb499c47178e3e1c5c9a384df1dad4c5e3c492db8fee1e6238fc71f097e130c26092fb23911c7e0ea8717010e01b402d86ed0e3e173c29b92fb2582031439287e90f16386c98c4e8f81220c4c07144918126124270dc05b08e64cda38fc71709be4b04753871f08e64c5a38fc08703aa016c06287230fee1e643a787330e421fd438784df09b6135c06d871f1dc24b6c74784848e3f021c0ea805b018a1c943f4878b0e461fdc399806d0e3e0f540cb810f0022044c22892bf1cad1c7e04381d500b64b2c06247178e3e1c5c4a28e1b268f4bec76b4945898a13044a24e1b8e2e1c7c97d92c11dce3a9c04381d500b6031470d847d2596075404387230fee1ccc1ea8197021e01a40368ee51dee153c0af4e1b8e461fdc39987210fea1c3c0ea808700b64b2c1ea81970006386a9a2c05b018a1c843fa870f00e600148eb53438dde024416b834b8696038a9a0c10904111c5e38f87171d9a137476b4717897e1c7c043805b03aa1c5c96080c5267f1c8c3fb873303aa021c96592230e461fdc3cc873303aa12fc06780d5010e4724965848507aa125c24c849d032a3b7c71081a700a602d270dc29b00e51c5e0ea84bf01c2035404386ef09b213747708e9f0622031439087230fea1fdc38b87330e9e1e6496d8485000e488c75782ef05ae386c16e80a4a5b70c4406780d5010e125c24c849d1db2386c17780531d5e4b6c05b4e8f83aa021c02d8007244601cc757829518fe3a3a38fc71f25f63b5c38f92fb2582130c043805b03aa031423986ef25964cf61ea8c4ca5c3138c2f586ef1df23a1c96585d725c14cde228840308124c84777471f8e3e3b5474e81d71dae0384261808700b61bb426c8ecf08124cdc99c9246a66f1e243c587f70fd21e643928485018a127418692cfa59e385a38fc4c3010e01b402d81d50e3e4b04062933d0a6e4cdc707533d8e4a1fa43c587230fee1ccc0ea84730986021c02d933b88a200440cb83d525951c7e0ea80e101b60354261808700da016c377871f0a6e4cec062830f06223a9474c853f05b63914016815ea677136407084c30dda1c8c39287f70fd21ccc3c5933325da4ce631192b6a66f036c978c6c10f230e740b1471f89b2075407080d508e6130c043805b0dde4cd4062830f0622064474c840905de0b5c2288e1105ba1e4424e871f25e14cd602d87230e4a1fdc3f487330f164ccc2284e1981b61b0470c839d02c938660ea80e101aa021c377802d021e046416d819703260f5470c533383aa021c0088409032e0f540c853318c763b32997c6ed060a1a2434e8ea306123b0a996ced10bbe3b4a98ac31d26294cae23984c300b64c54182831b1d563a7475d821905321e1c228840308124c8476747878dda1e1c3c787f50f661e743a584f704de1a3c3118682a653072c73d53278b16110298ac4c30dda1a24346868f0c464c52992ce7b26471bb48a98ed0a643024c24a531588aa456427b52cf85de3aaa3cfc03708121274051871b0e321fa43fb878b0f3e)))) (q (q (ReplayFast.packedGroup 6 0xc0028037090a064c6358e21092e069c16e80ba98d304549608c688fcf06c408a8c6d2516236c76b81d5010e016c06287230fee1e643a787330e421fd4387928b09c6063437881150d5605e427bc18b0dde472475c92b124461f9c27b4c6d822a05e477384db268e04540d892c11dae045407080d50dde31a416d82d704260b747538c6b810e016c06287250fd21d1c14c91d504da0e3495e4c69810e016c06287230fee1e6439984e3031a1bc408a86ab02f2062c37791c91d724ac49118e730fcf31b4274848483630634764811582f20634043805b03620454945931f0e12137c26c84dd268e3b847668eaf018a1c8c3fb87330f32488c243c49b090904560bc81b100da1bb43f3811503aa074c9a38ecd022f48ac725411582f206c43f3818d010e016c37681151d9a3a748c3930505320c247678eab018a086439192e50fee1a3434187330f32034c066868f23a60b7417082df1c2e3a3402880b70166125c0d384870586065208ac17903620634043805b0dda1bbc18580c50e461fdc3998e1b07aa31ac6388197001e045c08a8e9518d217dc36d8e9f8c4a3a6e96e87c69d2b18bc9728e9e9c370634043805b02f206c418580c50e4a1fa43a387e71c1e3abc3cf80690c5e11e4231840b1d59383e376831b260a1a3431193008fcf0634043805b0dda1bbc06a80e109be13749a38e9f1d9a0c4414c80c50e421c943fa87e90eb61d1c3f386230d0a1a3c8e9833505ba4af416b838d23b23aba3f3ce9f00b648dc98041b1831a021c02d86ed0dde3aec75f81d5230e13749828ec10c763aa494f8e9b260e08646358c7125ca031432f8c690e461b6c3fb86250e661f1c0cb87f9022e04543f3417983624d440d88ed7036205e494588db010e016c06287230fee1d3c39987210fea1c3c0c684e30de21aac76484731d720f5427b4179831a06c40bc808700b64b0470793510189383e960847300da1bb439087250fea1fa4387878b0e8e386c29b85cf1d92383c032853700da016c7538e0f053201cc002826d071a058a0d8c18d02f24c7c03686ed036207549a385cf0b9614dc2e8932a836305e4239818d010e01b402d86ed03624b0c06287210e4a1fd43f4870f0f161d1c0088e7307aa3a7414c934523b201cc311838d000e1a3422880d90a6e054c0b18e4a9ce71bbc6264011810e016c0c692c3018a1c943f4878b0e461fdc39982bb00da1bbc94f88b7032e043c008811308a24afc72441b1831a06c4739930706123a72739c1b102f211cc043805b0dda03143cf91cf06364b3495c479f810e016c06287250fd21d1c39187f70e661c843fa875b0e1e1bb474c8eab05324d14039862300060014341819704da1a3c1f083348363063475d8ea9239e0c6c75a920f1d8d05e60d89351031a05e494581b109c61bc43558ec911b611cc043805b018a1c8439187f50fee1c3c399874f1d723bc427bc08700b61bbc0cb8c6d0006003c0398325059106c626f934703610bc6763853f1c9106c626c84df02f2033c07080db01aa11cc0c6808700b61bb40d892c3018a1c8439192b90fea1fdc311870f0f3a1ccc342926d0d1e13dc27a849705e23bb476a849d07aa387c0ca81a701690bc639287e90f1611cc02d86ed26263b3c2048e7308a106c626c84df02f24a2c0708473031a021c02d86ed1d563adc754830b1d2905e60bc9351031a05e496081b1057611cc7648ea7010e016c06287230fee1ccc39087f50e1e062c14c807300063b5c958819683631bc40c680e101aa1bbc27181791d720b5c16d821d060600c4224808700b6031439087250fea1fa4387878b1d9206c42708ea71dde0a6417841b18892124c25492f282f3137c9a384df01c2035423980870dde06c476a817925c106c626c80e101aa11cc0c6808700b61bbc3cf81b105b608749078e9d1d763a3418482990076055a907c473031a021c02d86ed260e3a56062872125724cd43fa86230f3a1a1434784f71ce716c468c479f89b2033c07080d508e60634043805b0dda4b0c062872125721fd4311879d0d0a1a3c27b84f52626125c74e8ecf1d76127424c829923a6385c74a8eca8363136406780e1031a021c036805b0dda3aa47558e9906160a6406293450e421c8c99a86230fea1fdc29b853f0d0a1c3c3ad87331c8e1a3c03983311c3200dc01c82dd1c26483c716418d80da0c840d88067062a063425f879f259639cc3508ed7239601b43778ef907aa3b9c45c930ca5971e7c25f83150892131c96592f5152e22d2965d2f71dd11e7e25f84c30982472431d92f71dc106360c6879f1c6707549949323268d1e7e3cf818d03620c549458067064201b490c86a11dae3ae43778e32a58b3b442678ecca4334d4c4a3c4d309ba3b8a3cfc1b1062a1e7c4a38ed7010e016c0d8928b062a06343cf894711b60314033806d0dde4b2c719c3d51172038c0868ef48f47137c2698ef28f3f06340d8928b00b61e7c46d8ed7010e016c06287230fee1e6439980cf031a06c418a806725960f549628197032a3b7c0088ef5091a4d24777479f810e13642698ee91da23acc204830f07aa031439187f70e661e649a5418d83620c54033808700da1bb437792ed0f4607540e9932902124d1c72580e30b9e1554046809311723b3470b8ecf031a1e7a3d1d2ed03621e8c719931f26323be2719c08700b6) (q (ReplayFast.packedGroup 6 0x1b043778ea300d70e741c88baa8007000c0c686ed0dde05e403591cb1d92064408a83d51df2454c1ff8e870b930fcc61f41159dae01ae2e4806b063a4b1a035c5c9000612fc036806b0dda045435092e31daa3b342e791530aaa152c58c46a1831a123690581b187f60b2208ac5c9036205e400184bf022a062c03686ed098e132c3508ed51d9e172c992915323ca12342ef81c31c2e3b740d589b28d43000c26584c7022a06341ea86a113323baa350c2bb0de21bbc77691e505fe387c1708ab68b9305e400184bf022a01b436086ef1da24c7c1ea8ea30b923b8c8c38ee909924c6c92a8399074a2eaa2e4c003097e4c7c08a84c709963ba44cc8ef28363000c25f8115031a01b476181b1063a1a8490684c71d8106c60c68ebb022a3b0c0bc800300da1b0437681b11d7e48a42648ec722a648c41ff83a505934af496a41b1800604540c684c709963b044cc8ec682f3000c0c6817923963b240d8819084e70fcc96a41b18d821bb476b8eb91df20244562915307fe3a1c1f9839d25a9064608a8ef482f3000c08b8eab02f249dc24184c91d6a3ada0bcc4cb26124c3c75b4117897e473c982930a80233b0c754831b23a1000e08b8ed702f2045c08a8e33010e016c008818d00064a2c38480c50e461fdc3a787330dde0f5445c8197032a003c08881a705920b7417082df1dea38f47108e9700aa06c20bcc11710f2000a08bc1151c66021c02d8011031a000c9458709018a1c8c3fb874f0e661bb418e81790322045c7684191863a045404386ef07aa22e40cb8195001e04440d382c905ba0b8416f92c71c723874749931f00aa033c0594179863a4a2c3768eb3022f134c38e4003822a38cc008808700b605e496080c50e461c943fb87e90e661d1c0018ed725823a9c08a8e33010e0f540cb810f0dde22dc036805b053247641c6815d1dc9000e0c881151c66021c02d81792582031439387d70f621c8c3fb87990e421fd43878011031a01b40018ed11d9a4b1474e8eab00d2461c8e882991d9e033408b85c91d9600f42038073090a11ec24b84671da6142429b854b0ba216d476a41178122031439187f70f321bbc31191d70426004c16c848505ba125c8e9868f0a15000e0bc8ea703220454719808700b605e4960801105323bd43f38091022e09cc06c80e10c46004414c808700b6031439087f50e1e472477380030b9201cc76f847b08ce31b477b47e782f23ae2139c091018a1c843fa875b0dde09cc8eb838d04264af416c82dd0659045e04880110dde045a0c8c1151c66021c02d81792582031439187f70e9e1ccc39087f50e1e00442248ef503223bc40c680870dde22e40cb8195001e04440d382c91c7a4bcc16e82e100ae38840d8c101016506460bc8ed702f23a9c0c6811502f23bd4719808700b64b0406287250fd21d1c39087f50eb6004403686ef0532064475c809123a203340d8868f23a60cd416e92bd05b20e34109826c8363063408a8ef50892021c02d80c50e461fdc3cc87210fea1c3c979848d1dde10240d84191822a05e471992c100221bbc06a80e11d72045e16d811705ad05e608a8e33031a021c3768191128e05e496187e7156a3a7410c92e50f3d2ad6043805b018a1c8c3fb874f0e6604544a38011031a1bb437783d518e222e40cb8195001e069c16482dd05c20b7c55a8c6980b6031439287e90e8e1c843fa875b0dda0a648ec92e507ca4aa23f3c1151c66021c02d818d02f24b0c06287250fd21d1c39087f50eb606444a380110dda3a8c768829904324764972838d0d064af493c4179822a38cc0c8894702f23b3427bd3051d5505e60bc81151c6606444a38011031a021c02d86c10616031439087250fea1fa43ad87471c1e49dc74c829909ee1a3c19a839d257913de043805b018a1c8c3fb8799022a251c0c686ed0d121a0c06692e50a16004c8f54191832213dc0c692c30022021c02d86ef018a1c8c3fb87330e9e1f9c74e83d51172065c0ca800f034e0b2416e82e105be2ad670892531d111f9e39287e90e8e134c02d86ed053248dc311879f8d3a1a0a27bc18d022a1b043778ed107aa0e741fd92bd187d06460088115031a021c02d86ed02f2134c748932f1d560754062879f0e4611bc3fb8ead0e661e6434e848d26661a240c880cd0363121424b850a82f3004408a86ef1d463acc768831101220c6c16d82d703aa045e10982dd18d500460c68ec9031a045476186ed09a6004418e8332802304540c68ec309a63aec0ea808700b64c1c06287230fee1ccc3cc80111d7e48a49828ea9253e4d32008c18d1d76075408a8ec3010e3a44754929f0022065c0ca847508de043c08881a71d8a3af471780570a56051a08ac06d0d821bbc08a84bf098613044a291c9156a05e48c392311d9e3a8408b8eb482f3130c26091c9128a12fc3778ecd1dc2024c24a91cf261e10341ea8ed908f2313208bc3a51c9e0f541cc8baa822b045408b928b11b6021c02d817909c6063437886ab03623b5c0ea80c50e461fdc3cc874f0e661c843fa870f09ed045e3f3811502f201b43768ee718d207540e98117268d31a608a8ed718d2024408a92c1010e016c06287210fea1c3c0bc81b11dce01a43f391c91d4e0a64001807308fa11e477b8edf08161184636c5370a9e4be472b4003810e016c06287230fee1e643998035000e) (ReplayFast.packedGroup 6 0xe001806b252101b625f84c7266101ae035806d0186024c63640c389b24c7a036c06b230e0454001806d00b61bb407380bd018601bc26b85cf2642266429b8403081a099c2a68e651cc2399c72e8edd007a0a640c8807281cf0454035930701ce024c03686ef01de06940178c4f092903be983894701cf461c001806d00b61bb426c91cf264200bc20691b71cca39847338e5d2422397c01e846f01e20a64039870f0fea1c843a180c5246e130c311879f1cd501ae58c806b263e1c1c0358115000601b437686ef0e12023c13381a50236039c0ec806f1332173c2a5817f1ca5039e08a806b0e0e1c24047826700da1bbc0d2811b144601ac03681150e0e1c2404782670dde0694010811b005e039c23188b681cf01ac376806d0f0e173c29b81150e0e1c24047826701de1bbc0d2811b0eba0c6c087930700b6188c0b482990d4248dc04482190e964b943d9873101ce393c1cc815481cf1b041d281150dda130407382c922a60ffa0b4c1151c9205a47174787822a01ac3838709011e099c03686ef034a046c511811500d61c1c384808f04ce01b407786ef034a008408d875d063600bc98386a1116e118c3f3821901124b942648a308ebb1bb4346862f116d1c26983800300da1bb47348e671cba1c242e785550a9638fc0ba8e6c8e13000c73393051cbe08643ae808b1cc20a64078805b0dda1bbc0378e6f1c124b9463486830d1e474c1618c708e0f01ac98f806b08921c241338999022a03bc377808f00da069408d86c1074a1e1c18d87070fcd2666001806d0dda1afc0ec81cf00de39042e785cb0e1717842ad40ef80da03bc078922d25d51c1e20484c701164c1c377808f00da069408d826700b6031439187250fee1fa438387470e162664511ce4502d238aa4ccc6ef011e01b40d2811b021e099c02d8219002a00e47178e2305320e648ec47878dde023c03681a5004200b48f982670dda1a34344928501c60b6c31180e50d3a1e1c2e582011bc11e1e983844900061afc037855f0f0e3b047508e4f1dda0a6429f839914451e1e02d808b098e00447598ea325be3b0a384c06b000639a498f8409098e04540018e61061603c403686c10dda397414c87090636397c10c89990b9e172c3c38e6d0a9a177c2f08e3f074a39ac1ff8e59073211cc1f98bb88f0f1bb403685cb0ba2173c29b800300b611d422887871cd6454c0c28e589333000c72e82990e120c6c72f8219098e022c18580f10eba016c37686ef00de03148eb87210e4a188c3fa87e90d061d6c3a3868f06620cd413682c325ad1c2600186ed0d124a1434e8e6b08e6293a035c11500da1bbc06a84dd1c1e099c0d2811b116e045437780e101aa01b470781a5005a099c06d806b0c622ad2178d2c30e123aa2035c6ef01aa01b408a8e0f034a046c13384d301ce01ac3f340e793323942035c409097e0454983800309be01bc26980e700b61bbc07080d500da383c0d2802d05b6099c08d86a10112031439287e90f161b041d286bf09ba157c8f9875d08e62a5c03584510c464af4164849d05e249c41ff82c3240a080c99b8e1e9c1f000c26f806f09a6039c26e84bf019e038406a805b1cc239a47358e670616022c0358011092e126424e86231cca382c02980b705ba0fbc9384115822a2c6603686ef128e023c58c4c6d80da1bbc58c8946916f22dc7264c6b873e2292627c6ef01aa01b458cc1a50236099c72b81691c792a5e07984bf00221f9e3f38e4e946339540b48e3a928f000c738411594621bb418b8115254d1c76378808f011a024c70584b926aa39a208ac17901ce000c03686ed0dde1afc06a84bf09b2137c26e806f0e3a045473587a31dd2099c0d2808b1ca2157c087853f1b26318c1f48a968e3b000c26e80d5128d045600184df00de137426c84bf01aa05e4073831700da1bb437786bf0e3a04547348eed01120c3c13381a51c9e157c087853f1b26318c54bc3e70e591c7638e928b0006137c03784bf01b603540bc80e7062e01b43778a9704ce0694016811b156a188c008830f0d431a847234ab58d820e7c1464a978e3a4a2c00184df00de12fc0bc80e7062e1bb472f830f152d1c7600184df00de136425f80d502f2039c18b806d0dde2ad475081151cd23bb418880890e392ad600184df00de12fc06a831700da1bbc55a81a5005a0b6c58c830f18830c4474c4b1982f2039c18b86ed152d2ad600184df00de12fc0bc80e7062e1bb472e8311152f4ce40084a3180064a42073c00300da03bc07380f31d0238749028e6a933305a471c494780da1bbc7338267034a393408d88b782d238d23f3c1691c6d1c7613381a51c9e043c1cc8c408e17099c72386ef011e01b40d2811b0d4305a4716419188a206368fc870e82f3134c54b4115800601b43778e691d6248bc0d2406f83b2077472a82671cdd01ae045847300b61bb400880c50c461c8434287f50d1e4ba2008c05b01161c2c9234003800603c40088ec900223b5c08a83d500d61bbc037406b80223b5c08a83d500221bbc360806b1d4d045600180f100223b2400180e7189e004608a84d3152e000c0788ebb036201b408a84d3152e000c07980f100223aec1ea86ef01ca4bac04688b701c60c749054115800603cc07380f10dde3b0c7688edb07aa0454037c06f055a28c2037c0030dde01bc62641159da2))) (q (ReplayFast.packedGroup 6 0x18420480c50e461fdc3cc84850932065203cc06b251601e41fe8eb907aa1d0c1f88e8680f301ac18a928b02f201e408282ab07fa4ab20fbc4dd0c7501e60018df107aa0b22035c07900d6123473141f38122453203cc06b0e0e01e40018df502061ad4360839d07f645749138e8d070a38c41bf8b0707622c9203cc70700d63b3c76b8ebb1cf603d40e583ff1d3a0c2402f808707ea0a5c39c8ed509be01e40f980c5098e3b340fb821909ed07de26f80f500be460c0fb41f389be03d418486ed0e421fd43ad83350d1e07cc344831b1d5501e675d8e7b01ea01e439087250fea1fa43ad878b0eba0cd239cc0870dde13248ea88cb187e332c16e82c3229a3aaa0fbc6ed0b964cb491881711c9507ce39287e90e8e1c843fa873909be03d40e580031bea1bb4347874b0d1203742e585d1252607cc0fb475d8982137c376868f0d121a0c06e86230c5e173c766853724691d2e184805f0dda1a3c19586830c4648da3a1c6ef187d1cce323807a8e63012c251471d8e4e0312384c6f105fe070c38483d50e3a1bbc61f8ab707e60b84706471d8dde39e470a81ab13351c267548e131cee06ac1f989a48b93000c3778df11be637ac1ea85c88e0f01ac24646a1898249aa03cc4c1018a03e407b8e7880d701ac03c8e7106424b9a03cc0790e0e3b5a177c01d00f506568e08eca80f31b0403c83a50e0e01ac06e80d10dde0bbc75c83d5032a1a82383d2bb00d50b262f580030dde38046fe8deb0bae319a03cc06b0d8207841ce83fd059101ae03c86ef00d6024418982ef85b603bc0828023003a030a0c8c10d099e038a073c10d09a2038a03cc6ef00d6024418982db05de1b0437886bf02f212e407384df09ba01e47378e671cc639a472e8e6b1c16064424e83a51c7e157c1cc853f17cd01e603580e709ba137c37882ef02f212e4377809106260b6c15d86bf00f23b3c76892cf1daa3b340c8849d1c96157c29f8d3281cf1bbc048831305b6008c37693430d1101e6043807902f201ac04883130dde0b5c16e82db05de31fc15d923d2616039c0c886c1074a4bec06786ef01220c4c16d8023003a0b5c90382c881cf000c0738dfa832300b401186c1073a0572073c0031bde37f46f68de30622010424e80ed24920292035c06b00f24d44738407980f2398c97e806e80f34bf49a3406b80d601e473880e71dae1b041d2870707220642383c3d50d431bbc5d544ef92fe0f944cb419187263912073c0791d71030e15b807a80f31b0403583a500060c5c0bc80c31cc637a47358063020a01e426e871d01c501e672e8e3f07321afc97e8e670abe01e473740c3862e01ac37680c301ce137498140e78d820e9435f92fd0abe039c74e8ecd1daa392c29f83951809039e35f92fd0abe0f543778bab18c6054c1c88e4481870c5c36083a5000637c47558e991c8e018c08283990186137444c80e28187391c35f92fd1d5e157c75b80798a7e3012035c06b1ce203bc0618105032201e40358e71018603bc0738ed683e706ac70b40e79ce20f5408280650dde3a1c45c80e32486039c4cd81ab1c4106460c8810500ca1b041ce815d004e006c071833d2375030e067806b01de030c0f984ef09b6133c2a785e724b113be07781f300ca13bc2db916b242605a20cac3911d4d030e035921100ca01e407786a1246213440618ed7247a12fc06783d51dea3a1c07b80c50e461fdc399874f1cea0652350c4ef0892133c2f58ef924323b5c37783d518ce175c74344ef819e1af431e84e1056e1aa48e3865681df000c701406ba5f601ac03280030d8203bc6f4839d02ba006c0b4c2b7237503be26e84df00d6042403c80650186000c35a86c10dde05a40778ed51d4a38041ea819107da0e740ae8391021e046439b8e3b070e04bc57f4169a47a042403280030d8237ec7678ea1032205a41ce92ef0eea05743f4801b0e8e46ec14791d88323490c8b9416987da4bbc96940ef89ba48f425f806b021201e4061921102d21fdc39187890f5e03140c881f30a6e03bc2da41f380ca4bc20c8c4dd247a12fc0bc806500061b0437686ef1bea37f46fc83d5081231c40c887910b6906462d8819082d3137425f81790f3207cc0b48ed11d9a1024242849d1c2e1256023916882d312fc0b441f38f321ccc001934f1be901ae0bc80c303e639ac72c80f700d64bea0f9d2fb02f201e40619211097e137c26e806b02fe12540f98e8501ee1e8a24acee901ee39fa0f9c3d5247a17ac37686ef02d231c463387f70b621e240f98e7d1d0210240c8c4ef08a105fe76880f71cf505a63cc8733269d04560018deb01ee37f203cc0791d7103be2e8925881cf011c0828065248601ec19b92448103013415b808080f3000c6f8810500ca0c5c07380e3003201e2073ceb102f23acc2608e9900be3aac0018df10186484406a84dd01ce03140768e13008e0adc8de40e79d623abc20484c1000637c408292110e461c943fb87e90f321d1c2428497093212747568e13009a02dc8de834101de4a02061c0c3061e0c3474e40c398823aaa035c4dd247a137c25f81792422031403583fd01ce000c06180ef056e37d2077c38d0591039e25f84dd247a031439287e90e8e1b041ce80c3051e47641648e9c8187033c18b92ac80d71c9c3eb87b10e461fdc39984bf1d56397c7598eb71cee175c2da85371c31) (q (ReplayFast.packedGroup 6 0x14c2296c6cf0a5914ce3678532870f1b441c3438b8da20e2a1eec6ef07b90f6637783d8833f023c0cf419d811e06720d1c08f03451196034846488cf01a4233446180d21182391c483007d0a2e048828a8e43130c4a2406f83aa01ba38fc00324dd1c66368917a8e13104c8bb4707809a45a235ac06722751a860018e008c77000c6ff45c9800637f227bc0031bf512560018df8891b000c6fb4487800637ca234c0031be10e160018dee8667000c6f642f1800637aa177c0031bcd0b260018de48563000c6f14273800637a20fbc0031be9062e0de818a836319bc37941a583c2068603291ee832b12c4379418b81fa023405a9147016505fe03281e102b905a633982fc822f0e4403640eba4421d3a062c04b22d102862f2850c80f7078c2f0820880f301a423440778f661de2036c31100be075496991d90e8e1fa43ba406b8b622b8a01fc0030d821bc4377806b0316099c03c83fb073e01dc01f8dfb1d9e3b04727926300c60fbc5d1806d25163ac416180c505fe0bf402380fb240501b60358267007e393c0368e7f03be47cc0db816b1c6d01b601f80791d824a1c75083fb0d8201ac133839f1c9e498c76783ef0dde2e8c44381d900ba0c2c0c5807701ea01b4758929b05ba487408b8eee80db47641619208807f01ac0c586c104ce0e7c03c808f00061bbc045807b03be48148f981a5034e06dc016802102d2215c6fa8ebb1c2e38c402e810301d600fc0bf928b1d560b8476b80a1063a07dc036871b01c60a3476687e909be188c3c592331da905fe035807b03be48140b48e1723e606dc718803f0316215c02e80791d76000c6fa86ef011e069401681a701163a741ca829702fe0654755929b056a470a0cac30901d647641708e2882ff05a403c8ebb052e01ac0c58857072a1b04133839f1449031637686ef153e2a741f18ab080f7022c035818b0d82099c1cf807907f6031403d828f02d2215c73d8ebb00ba07340bf8e9d25160a9c1788eab1d1a0b7c76b806d243905fe1fa818b10ae0e545e0416980d601e43608267073e06c203dc06b00f20314035817f00c605a4065807a82d301ac0bf8063011e1bbc8f981a5023646f40e340c584ce023c00186c11bea37cc06283ff1bd605a456283a504e5031604581df23e606dc0d3920504ce000c3768df31bce49cc6f18de5061601740ec803f032a028438c87f70e461a840628dfd0992454c700419580060b74170929b1be105a613380031be6379c6f583f302d2059c6f24169800637c46f986f1251e378c17f82e1158501e603c8195055605a20cac07900ce01ac133808f0d821bbc0ca81df034a00b4635419580f24a2c033806b04ce1b0437883fd073e068453a88a5060205a400e80ff00f505a603c8003256e380a03cc06b00f2099c0ef808f0dde06948f981b7032a006c010816885171bbc71241958006379c0b58de480f301ac00180791bea0adc00181951be901e60358079020a05fc8b3419582fe04148ff417f8092023c3778e8282f3012c158411580ba017c722407984ce023c0018def1bf637ac6f38311039e0e64701808b00be000c377831702f237f408a84c1018a1c943f4874700f209d4109821905b637c203cc3170e3d01ae001806b00f239a46f48e71063a07dc73384c702fe06541578e61000637a473180670d820fec24383ef1c7e0e7c1c982851436086c14e8e5a832b39840fb8e6700c2398c9458e5f061e000c6f492111cb2073c07a83f3032a0a3c153929523a906569458e631cb2073c72f830f1cc203d41f980031bd24a2473081f71cce018418e928b1cbe484472d82df0c6249c20bfc07900d64adc738407980d6000c0bf8df5055e05fc0358079032a000c6fa80670d820fec243839f1dae000c6fa810300ce0c741778284832b000c0ca8df482ff01ac0bf82af066505fe16483d502fe01e403580670d820ccc1c28487073e0a2c76486ef1cae0fbc1c98ba2890f45cc90991ba85170c7403386c1073e18c4145438582fe0fea199c2c907aa05fc00186ef1be60fec1f78c3e859301ac945817f00f2000c3788df11d520b2415383fb05fa0fbc24a925f15850b26035928b1d7205fc0358067251601e41fd80031be21b0418e82c9003a484c1429173073d0b26001928b1be2040c90d417f80d601e40bf80ef032b0aac084806700fd05fe95b806a80fb0784071407980d64a2c908807900fa3b3c76b86ed063a0b240368e7b03963aec07a928b05e207dc7668061018a1c8c3fb87990812121c76840c38436098203ec06b00f20ffc06182af00d601e41ff80c3251605fc75c83d5032a019c03e42c989a60cca0cac6ef0092011c909927b133505fe035807907fe030c9458067263e033c3848047055e01ea061d28b0b9101e603c817f1dad01e60bf806b01de01e406191e71d0d030e354819480f301ac945921100f205fc077810503aa236c0338879032a0b241c284db018618cc00f8462870b22d406280611dcd0b2608282ab062a019c39187270fee1f5c3a7877705920d5416e92610426085c143873300963a5a164c3d5020a0aac0ea831500ce0fb41a492d325920e34399801d1149065608282ab062a0ff41ae417f80f201ac18a86ed09be4a9a03cc06b251648449a380791d9e3b5c76a84c9000637d408282ab1cf64a2c033817903ee3b440bf8ecd2622) (ReplayFast.packedGroup 6 0x3a9e049808d09fe12e2752c5f50c1122c604888b11d4a06ac0d790169d4b22c404680911f6e06a47f24ea3812600fa750c203038521b61618662901f203c098812f10d9203e407813310293a7674e83991ff640ec0d98fca8c5318a43644e9d811a023c84b900d03663f6a74dc70d0d21237633682fe8ee71de43b948b1811a02440478fdd213206cc807488991ba22c41f1888891bb0f841f388dc9d3324b41f388989d2302340478e8d9d1a3a4242fc02701a20572414ce9910be0f0c4144e99875a0edc4124e8d9d1a406c0d78fe89d233a4484e4e9782f2100274ac50d09713a4e046808f03853a4680881b31fbd3a360d481ab1f753a2618c8223050d3a1e08482a504360c5413083591d0b19a43794e83862a086c15282869497014c05b422b94d229642128a4a845308a411586c89d03022418388ba9cff086c15482868913131c2048457262e122200ac05f042a005273ec08b09921ca273dc31103ba490273cc6db0df139de08481e301c539d626e84669ce70c4c176821d05a539be0178e51227e051a736c10300951576032855c9cd7162c6f4c5151bd1399e2fa860c9ccb127424c8fbc9cc71a4c730c70d0fe505d67e281751f591576034855c9cbb042c07e8fc29cb7130c239818d08a9396623e84792109395e02a814a9cab049c8da4e5380b200ca728c5ff0d91393e05482fe81d70c1c19680eb249d3936310866f0ce202ea165c307042e0b7c1654e4b850e00748ff4e4983ca04840b24e478a96391626d84669c5f13547174e418cc638fe15d83d885ef0bdc1afc0ff016d0d5e1af80cd06ad38ee16190ee9c730dc41ec4e378162071a71ac39320c538ce2f986089c63189c0a6c75d0f7105260a6801b029138be20984629c5b181c715c78b0fa138a6085820e888f08bc8c2443f887e007c22347d58faa1d6489b4e25820202da711c053095210342204e218d8a188270fc6d30dd10f7e1b583de9c3b095c1c44e1b86d60e2270cc36b070d385e21b85329c2b09441c54e138a2a14ba3a9c76d0ea5384621b86209c1f1b443794e0d8ac2179a705c20307f9382612489989c071b340d84e01827e14ca6ffc5fd0bf600ca1a5c33b069537f633e80e29bf708040fd80e29bf305041c44df786920ffa6fac6cd0de537ce1b583d89be30d243554def843a0b526f6c14107151fbe3f787d09bd70d041fd4de9828214ba6f3c08d01fa038a6f2ce9b0c4d378e02980b49bc31244933932098ff37840e98c7e9bc3378481e81db214937860ec81d503ba40fa106c10b041931fe0eb81d520f531c692e878898db114c0c6c18d00e531ae02e853f0f2e1e340aa4c698da21b34131417f824205fa631c673097502060828080833b046c0ef81b70339313e12f826106da0e1a620c0ed008612840524bab86b203842854b19810e017c18881d523c518d631a86c895ff180c3644ac5a51a06f402782f705e646bc45244178b72179a20ac417082a1b2255bd2af08a12ad6082879e952f133c2314a758a2a14b2518c67b0df9288e26e846293330da48c24997821a4b624bfc6a50de5251e2dc8700928b07a40ae48db862e1a7c1ac48cb872203ea03ec06500f922de084850b0d4e1bca2f1c2f50de508362f1820c916b0bdc37948a5828e053408e918490f3101422848578a6e057a3fec66b0de51fe620884448fef006c8b347f5881611823f8c73b0e911fa625080a28fcf111433784b88fcb133c28447a781fa1e9a3f0c6a30de51f4e2a584608e571ca4395870f255e1f4a3ebc21f04c11f4e039800708a11f3636586f28f9714fc0aa47c98a6e171a3e2c71100e51efe20284528f7b00b4091838704c91ede30e84448f6b102c222404b809647fa208c411081e1b2217cc05105f212cc05b47b385f21bca3d8c5b90df91ebe30d86f28f5b49d407d47a7832a142a0c5c04f03151e8e02f91d68f3f01248b34011898e0042382c0610e091e6618892f88f2f1324919479580d246ca0c8c069032101ce02d807284db017c13640a5810a0292165c0890595064e0438192832f021c0cb445380c2114a228c06108a1115e030845688ab018422a427180be09c213ac05f04e909be02f826e82ab01740aa448581161212051c0850145122604584888f231fc43e4478b8fe21ef23aac7f90ea91dae3f4876a8e7b1fa439e47298fea1ca200ac7f500291dfe3fa87968efb1dfc3be47698efe1da23acc77f0eb11e1e3db87b48f0b1edc3d3477b8f6e1e523bcc7e10fa51dde3f087ca8eeb1f843df46b38ffa1aca3b6c7fd0f991d763fe87c48eb71dec3c2474f8fae1ec239dc7d70ed91c0e3fb873a8d671f9435945ab8f5a16aa00ac70300291c5e1ea81d5061e0faa07dc05f0e2d011e07d804723fd1d2e03388a48dff1bb437f47478122464a3a1c09123211ce602a91888e6701a48a847278216458a05dc08d017502de04680b687131b441c4428580ce0a12247c093091d124e0498492851b019c146428980ce0a22143c067050d0b6e04882da85a7024416942d581220b5216bc09105ad1c96048914a85b3024416c43db8dde0f6a37ec6ed0df91c0637687008a5f1b3c297446380d2118a0aec06502b9058e032816282cb01940b2407f80c601fa05ac08d016902ce04680b28173023405c416180ca05820afc06502bd188636686208a6b1b3c29a45318d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x5c43b826b088a23cc41a888b108301940318391072a3cca41ac06500c613b44858651104e20d449b884092170194031890b114e24e449bc427072a3cd2423c6490c8a211a479c26b0d9623cc32283b51116242627688a691e70a3c0128017088a195c4798937076a018c44584e7084e223c24687fc91e7242441a482390ee3e944118ee082a3167c470414f82a2053c8fa482388f2208a135c64f04d623cc41e48238006009400b8fd5088a3f3432788229fab05cc034806520fe11cc445839120e53f360128017088a3bdc2204fa590ee1b2c033806500c60e1475a85371f4a3f340b9905d1e521bca7e6c479111600f423c80f300d2019c0328173076a417c03984c3080a1c3c8fc84509f4b019c031838500d2019401080171eea3cbc261816b02de3c6c7a4814b028e06f40d38f051c1e03b47948f7308d6101402184a108a231c40514f29804a005c30c8444905f222c1da882e9dcb222c1d58864927f203413148f38c96211e41784ed108d09ae320864b11e63b9427688a704d624fa479c64111e524de44e826b126d3bce03480650a2a156a484c90904d6224a772c89b04d624c248bc839112a09ac48b4edf82ee3caa43bc8771dca3b7a776c72f1dda05ec778c16f1e293bb6032872f00c63bae795816b1e311cbe0c1817d02e63ff20aac2750e5e0552772c0db01ae172a76fc0630d421b2c76f86f30d47036c06486a29dbf0194031908f02e63e9243bc6ed0d96036c0648eed10ee3b9436586ed1de23ba406b80c9004a005c10481410de60e2c1c3861b0d8e313c2998673088521de37586490ca2036c064850d01ae01a403280631dd2082476e8edf10ee421c0b98f9c9dbf3b7c44a487780ca018c775844d1142054c1d58f3910ee05f40a0900491e7222c13588f29ddb3bcc06d80d701923bb4325850d1e523f2e1078ee89e533bc4064864b0dda036401280171dee110477c835907f53be633882571c4338848c24ef78cde383a778cedd10453bb637686cb1de21f847764ef59c1e208e77a83ab076a208a77ac82707822172777c06700ca0da41d04eed80ce01941d18025002e11147768025002e1114033806500c63bba778c025002e111406d80c900ce0194031850d1de13bce06d80c900ce01940318025002e1944327850d088a3bc676e8eed1ddf3ce47bb8f97072a222c449842711393bb6034806502e6421c841846f1dd73b7c4454ee980ca018c7748f3902de3d5a774c18302e6413a772c7e10a193b8e0338ee305460a848614ee380ce018c7b8829d1ebd3b86470859f11d93b7e0338edf07260e5486c4edf80ce0194830839120ed3b76033806507453b6e15b807e9db30c243d147058e0a09ba76bc2db1dab0dc41ed4ed38a9e057a768c4f30f8b1f143d04ecf809a1f7a3c1c4c10932121421587830f353b368bc84629d97037c067820e9d9308941424ec783a6044c0aa4ec58a363b0e20d86c89d83047400e836d02893af61e383bd14293aee36891469d2308147484eb98386071c08d91b49b1f251c36b8d8e9d5f0a041ce4e9982be0e92748c5010bd538b6032815f004e038a492c067050e00a407149038d324682456c6ef0de522a633b86fc91471454364489f884e22662fa860691231094303488d8bea38b4330487b86de04ec1c448538bea1ee43b6866090a317dc33048158ce602c417f47e784660c8c17546558caa1f9c04b86cb11ba3a8c40a880d1085205630286568fcf025c32a83b51146205444f87e70be602340488e330c0e08bc1808673111a22423f3c0970fce20a63dd88198fb6205e1fd83210d25205604b86cb1d46203633886f28fcf237445488490fce237432b47e78c220ea443d4655812e237432a8611105222b43f3884c90171e2c3ee47e7875221fa308c08d012219c412b83008b9b02340488341057b092417d4097812e22e20c7d07d0722419204bc899012e3a840c782bd22ca20342c885a710a116be049808d005600643f384b6857b16bc15e82c3124916be74c83fd22ca0dee2f08700857b3ae442f809121aa0e54834418f9d5e24a204bceaf1252247c44c8097031e0af42cf8902857b023404786eb038a05041d5886e831f025c0c786eb1225063e0c788151031063e75c889910be03440638027003208240a38e9081371a941fd40978a6e025c0c785ad01361bf48b282bd0b290b061608fd909323f52160c49d093e420a0c7c0970a6e226406a80d1031e45942e386fd057a14dc2ca42bd8d963a8c049808d004e00a404781c50de63aec294852b02821a6425b837b0d92184433a418f8a6e3ae442f80d501a21734048808f1d7a063c1ea815320d9063e83d839521b9026e48f85b11259025e29b80d501a2171c44c885f018e00ac00c808f08c2459c1048ebf02a63b0440b81d7012602340418091031e214c405891f0b5e07bc8228fcd209a412c15e82c1012e026c20491f49d8340ec0c18f289d7f054c82981831e793af681f839521453aee06a80c70d3a143275cc0d300520a14324828c8d471a8c2864eb786b2100275ac59522c93ace0b98f969d6316448b2458f8b1e4592757c3b911312236212888c9d5b450437c4ea787ce38ea40ac59f10293a763358ea69d2322c474883d51d393aae3ba876691bb0234048834911b93a86046808f1d413aa62c58e129d3b02340478e9d1d21) (ReplayFast.packedGroup 6 0x2fea948c34f07f54a3e2d18b58a50f160c59a528584f20e8a940c0dd040d49ee2cf89eca4f3167c4b95271a4e238e293bc4ff0bd549ce27f85e6a4e31d0c8344b478b522d1a761c0510175272e20c8ec28e7b00c400f89ca84731cf411c526f8d9622b24e5c41b081a1884326825c937f110431049bb937e49bc4dd85a1139549be2d185a91a5126fe2d2859f0b4e26fa936c051016949ae4e985a91a5d499e7558380a4c70f0c51e5249877e4922930c24d05f9497e3039259a292387a92ac6d71985494e20d860294c70eec5315251878628d28a6c4cd2299493e266848ea4971bbc1b88e50a4930eec5405245874e3062921cbf907ca359291ec10d07fd48de266850ca46b1b3c8c052338d9e22b2918c093227e14b4297840d027200ca86cd0d910a148be66583b3182948b699084cd097941b60498033028a41b2915c1ef135148a61de8ce6a44716c46c44e0188723802910c7d10f16226290dc0df02b9486618982daa42700b401782db01c24c82908c2031d71474606e80df23a1483e017801f029548361e48a06a4170efc1e18a46a413395c8da81c4a40f0efc6685205875a2f02901c3bd19d947ce1d58c18a3cb00948f251f186820c0a8b5c51b0065458e8b1834922d645440129320a3df1db43ec51eb8dbe0f9437c51e787662c1a8b1c6ef012613649908025081a242428180e30de606648b151e581b64c826fac6ef1be9478e286810b038545ae04983491be24544281916b0332038a8ecc2930c4d475e3c287c0a3a70c6c37e51d185b600c499051cb877e332a8e4c39f238f0794090819ea387042c28651c189b21a228dec7cf23771f6c34851b789da1a428d9c341049a0c0a8c9c6db0ded41962fa9064a323106401786cb0dde157c762837102b946268b886c8a307147436446678bea199c44f517b80b211128bbc4ff1bc1454e1a49151264200bc8a9916b8dde1bcc8b1c6bb07b5454e0cf81df07fd454627d914d89b21aaa333ce2b0ccd452e2268624a2870874310513d9c3e1ba436b8b70a27715848b250f58ef2200c37c50f18876437612c8620a1b31fbc8d550d586920fea80cc22306320b6a0f8d01907de406a09ac13503e240822b1c5770af2158c68550a586361a22851c5770af22d0a768c0f31da11ef608c87bc922f1b6c31247839272245a203c4070f0539ee02f8e7a9cb703cc72d4c6b83b631aa850c1070f3d00460798010a01f075c0cb4ebd87963af2451c6cf11451fa607687e88f2f01843cb4e7180b2403a718c1e71c6139a60f0815e841b078c1064e5f810e022c73480891cbe473c738509d8dde068c01791f12133037c84bd321007d3fb60f38fec8d6f18b435b508f8b1a3bca392c3190e4941ee87a90f108de3df2839c64708c541b62068532a0d30dc41ce5065846a182282ec32107f5413e1198e32a09b1b1c1d0504586d60f6a821c2a524a1211e26c831b0d0d1c164238704a07f0854149826c9e2b169c2d289bc9bbf1b8436b86dd1bbd06060c08f14a07b0f2c1e28b1ca07710a42138a48a05b183c80bc80b0d25404610a831104d9403e15982ed0c3a403610e8260a00f1b242088fff8c0200ca7fec6d322861bda7fdc62f14451d0e11187429fdb04a48da4fe9820601fa718c4d70b951a16049806507360894364841b00651a0e34180e10d091d162f98e311c651ade35b86bd0d860ab41128315050d1c0e10a826d04761c0c3a24fe380a602ca792cf2502e6401a7efc5690ade3f6e2ba8d6e9fab01348b34fcd820a3b6a78fc0651e3e11bc23990829dcb08547724e81a49e1d447404fa58a3e1b227d0c6c30a653d5e2cd8f418a2a14ca790cf511eae11ac7a94f1f80ca018c79a8f1b88d63ce278cce610d213c5e161913c9dff1b1c2af47a384321e8a77ac30d249523ce06d80c9095a23cc2854eed8cda1bca772c2911db13b8629589170a563ca2636c021002e1b44367814a9273036c0318025126f4c8427bc72309ed24c67d0849f1e2524be361855a922f008400b8e0f0295245632e865b0bf218823dbc0d901921a9432e867106b11ac601280170f6d1abe35790a1035e3fb2357c1b303523f8a2a0c6b10d5e1502485c5151c2d242633980b1097923ce01280170cd619a422148ed91da3c6477d81ab1e2d23b64768f01035e3d02476c1b303523bfa44dc2370c1d223e06b80c9041e208a43bc909113521961e38826908f004c0028c6c84d7019c03283a304d520d60348835107b11cc23c902c906b01a4031882f9e4211ac78f482380ca018c776426ba2ca21dc034806504d6208c417847308f205f40b990030a5641fa417c82322ca09ac2c68877111623940a9883d111623b406d80d901ae0324032829b02fa060c41783ab108e1944432868720aa20d4804483d81ae0324033806502fa060c1d58fff2086219441ac1410411208e8b2826b10ee035c064806900ce019403188231eea3cbc0b5816f1e363d2429582091ee605042358ee490474594135858d1046222c41a88e490474594135858d10ee01a4031882309ce13b441e8835114e223c32886450cd6228422684951de920d60a98834907b24643288645122d20d6032806307223cca411c06900ca018c44d891502a60ed479b883d089a1924498426b90ee01940318025002e3e941358823088a20d444d88ed120a24dc4974835804a)) (q (ReplayFast.packedGroup 6 0xffa96ec5b119714b4e36686ef0fc2463a958c6690f9948ce93792d4a40f49c48f2c3ab181d468e21e84350d9a1bbc28a92ad0b1a384c09c914300660ddc36451438bfa17e47664e9b89a61432718c3790d9115b628a858d0a590996049826509ae38c42e5841b81ba4672132c37d04c90b461d38bf884cb450c8c392ed0906099495692330c824b542d08d3325a634ea132c26522860b4420d8dc3075a306a20dc5a12346106c90392e8883719bc21b841b0c4208bc2b68f41025a47941b183ad0702345c74d8766a3cb0f1460c456d8ada1b7c1d68d910b621fec2768d168adb306460285b10ada3ff28d1cc17075a36fa8a1c265230e1bbc6d191430f9a4ab43378491099a13643208d871a6e367c68684e92345450e13282d1258e3692168ce3905a21244958849288371b0c20d42d1886e19bc8f28ed51c72066c8a180cd01c20b4499084190a1a4b723abc7571c7e44da979d2f525e549be366926ea5eb167c6af52f3a2c635aa803c6ef00660ddc80352f1889a245a977c4ed0db616c43fd4e9b89da3a6a976d271182b0eac60a52cb881a124a956c51525d9496692c8ccaa4df19bc456441b886e14cc33791e50d8a17f420d83db2642046c06f84cd25ba067a919c66f246541b602780b284cb024c13286cf23ca4ab478a926f1c5617ac248849301c200c4017801f083210348368533036e4672956d2ad0fa247766d085a11a7936a62d189de993f1bbc96547d184ca327c3e885911e2a179a3e8c265193e49bc24884930832192c8c3864525da28c42418da925aa4bbc6cf8d870fa234326d4cdb11b3a488c8ee8da8a5df16846998cf10fa234ea4fdc237046a27ea976c58d0aad4b4e2d891dc993f099436786ef0126479464f8f150bd649bc248849301c200c4017801f08321034969906c993f327c95692e8a5d70ef466752e99b4a16846a052e7836e0ff2972cc19199e0f946e152e38c021b2296bc04f248b03fc05951cba48a333a8bbcda51ab3168c4f14c9fa55a124c20d8419003e00bc018849109b2133407083c523ca461c1328483193e356496b82d51c724b64918856121b245dc5bb4c9fa55a124c20684190922133407082650d9e1bbc0498c9f078a4ab4249841b0832007c018849109b203848f2918704ca1b3c24192d92462158486c91cb25c30f2c59552df8e860f6296ec0931c0200cc20684bd037614ca96ccb730b4625c296bd1df20d94b566d385a11a85327e2f58c9f25a714cc0db86f30cda4672967c5a119394b368a486e893f308dc4fc52cb86e2228a64fc0df193d4ab6132926f8d9e490e33588ac8fa31b742fa8851089a1f443c88624a323335c2d189aaa2a70f2c5944b0187722c0264fc0cf099a081c2f549c5993e27142d089ec993f16a42d18d489383454c2d085a3138126864d08c9f0b52269a4d0c5a10b4626828a9cd450b52279a39ec73d1a9616a44f7473d8b42168c4e342cd8cd21cf2132c2650cd649bc1664265859a09948a9926f092213642668d590d4a124c24880e1005e037c049919d07fe067c1018d26a2a712441668a3101be124c20c841b22a613648c3864504ca46446548d5d2486354c67d844d2225454e36586ef06e21b228a1d14305a937c633484910926133426c8df10e790b369658265259e4ab46b182cd04ca49c496642cd8cd6454c1a4866b05994b3e96582650922124c07084cd09b200c46ac82d51ac638e45ab92cd875a2fe26acc66d1be127266ac85a313914b2e13292ad25960f1465a52cb877a4ab2693cd270b423562956c26516ad477642891dd232549661d38c1484cb1c0413250278cd61f32715c66d115937d63348df493eb08dc11a89f493b3169c4ec42659c5649643358493003e00bc33680310cd2099420692ad02964b242d2823719e2109c81352c98b4a34e2956ce2b0cda19ac2d28ad2a04f04cc81352598cd64b02903c3ad17d1472e92591778c7a191c1424e2ba4de169c71591771e2a2de46dd89df23be472a8a1c5fd228545de71591638b3e36824ecc59f13b138ae9378df522c63c542d392591c564b2a78ac4cd255938ae2418f150bd6179c2b0920722ee2bb47158daea2ef387c3f687bb077e45dc10192c8a2ef45dc4d252c99912227c66352079b86481c4f24f158b4a3c542f58d4104064b22965d1630b4e4b0427f85eb16fa25c410183cb16494b0e1e58b30a4b3458c2d384832596496496684ff0bce4b0c26c8de10162276c2fa86610fa21e2c44f89b2a58715846f886ab068a4b0c70f87ed0f760efc6639065147545ee206917aa59b124426684d91be2169496492bea4b34b2c8b185a70b4a2dd45be8971169202c427f84bd0bce107c2b0925911314b2e8b185a716fe16946e189e51a8613fc2f592078406481a964c3bf1939458e8b192bd258a167c93892c7875a303a834c27d20d14b062d28b48a2c7169c9608349229a12442cf89d9059b20541669162a5834af496092c58b3e3692961cccf077629e2960c59f077e331295fc5a51a814af62cf8b72a57716942cf8d36a573167c6d352b78792285a958c0e100620b52956c4ff092145de0499177115a038406f86bb233a0f640cf802d05a94aa607e80b2a2ef4c8400f91771d2202ca953c53f1f8d4a7e2d289c4a5373b947da52958b621bda715c5f5046e19847158ea4a29717dc8a54bfb875a) (q (ReplayFast.packedGroup 6 0x49c4203837916ea0eac6084407a4e22b9c60a8ae7083649c46c485b124e20eac55382370bb2101a6c4c3ab180927e611a89f888372b9c938841b0756306a575c59f1b012b9e20d86ef15ce2bac9898d89204e4c226c4cb7b080e200c38691b716712bae402806a95cf106c5bf841b26e5201e3bd87c0900b0dac82292e7070d0de60359271083609941b5904506f246141c381b70b8a10040bc8db1182236249118ebe86f339240b0837907b5176692b8ea4880f4d0c203406b900a176403592cf0b422d2469f86510776296a402c36b00d64c54693478780aa030a2ecc06b0bb24b3c1de93088bb301ac96785d9234a349a2ecc06b08364b542ec85dd8b422b4a2ecc5a1272634cc36e939680d709942ec806b198e09942ee477d877a2d6a035c5d904ca01ac8d293828bb31bbc813806b0efa33342ec91a527091df6402877d0f0e0ef454847878efa2014035859f26ea201c2b6841f0f0e4d12403c3bd16ad20163be806b234a4e2c2cf8805236e33ea402d3950fb51df60358ccb0efa15b4644841f236e1e1e40588988efb167c654406b8dde409c132806b1b5a01ac132841b1b62331c9118ae71b121b7437b87ff0eaa44dc2eec3bd16e9101e9c8877c87ef025420f84831b7101ae3779027271e0fdc5618aeb00d6167c5718ae903ea15bc36e85f50dee1ffc40287bb0f9e1e1c33085dd09da22643048045080d0fde9c786ef204e4b741fb9385262e17661de8b7a87ef106c19393930bb20fdc36f877da4e230122ecc41b27260c9c36e83f78dee200c403870d0efa1a5427685d907ee0f949ccd27117ad4e5e37b87ff272b1d5489b5393864e174c34a87db0eaa44dc1de9312a5bb4b742cf8ca919964e4c3ff87bb262e2c9411b8ea4a72732e49c8c6dd0ded4e3e20d938926e70dac2cf93151ac944de9ad9373226d4e362cf8bf8a717167c56b538996fe0ef466850f5a1ea4e1e2fa8662a7030ef466349038eb21f0a20dc6cb04ca240c456866b08364d84375937f27024e162cf8d60a7034e049c1c59f1ab54e069c084ed0d221f6c2cf8ad70f7608dc75292f4a703167c67d537f8b3e2d5a6dcc4e3096d36ae6d58ae91b72183c3c58756a6fb46849bdc4df0e014de6018851ea6ef468418d8df29207099437786cb0de6240c33a5375877a2de29b9c22f0e314dc665683c714d14dbe2088442a6db1b2c377936b8ca24d9a9b4cc8d078e294a168c2d116ad4d9e33a86f28e8f1bbc3a34cf98b0a15bc67c4d098afe15a468453658b0a340a9b1c51b229d4d866f9923305aa087438c535f981e0ec4662535d878e32c29adc2bb1be54d661e68a7aa6af135c24853558a361b229a9c4cd09214d46241841f09694d3e09e825b07114d362d89192a69735841938ad6a6934cec02981c485a30b4465453478b3e35929a2c3270d254cf63ae87d89a9735c42d28d4aa4df16946a3426584ca49bc6934e418fb61f643e791410dee1ab472046658fb61f3c71f86649a934cf46a453438dbe1bda99ec59f0b4234ba6a4cd6f0b4a3522730c6911cc246aa95dc7f30eee189a693d2bb1a4d4cee0e081c501fa02da220c01d0062110299cc6cd0bf21b2299bc5fd0482188299ad1870aad4a1e2bd857f1a413f7e0d2855899573f7c65550a3a1462d0c5c3857716c1428e99a90a3250d4cd659d857d16b13f7e2c18c849fb740f45a183bd19293a562cf8cc49aaf0efc1e18a368acb023404980c701aa3a522b1c5650ac6161c7ef8d568acb3f6c99885649fb73f6c6aa53338ae233f2998c5670afa3422997c08f07b5159669085651b2d4c3e98784bca65b1b4c36c86d5185d4cae0af83a2a653162459d441b8e02468426f85c701a2106a992c1390a654c8e1dc8b06a63b0ee4584531b8bee198a98ccb0f07622cba132c265262f0dac98ac141070d4c4e9898b7e84cb49bc132930ca62716c45b2531189d23c62987c48b0a194c369848b72a56f4adc598530b8b3614b2984c5a116910f76047809107b94c1e26f916c84cb099436686ef0c321bca982c0c701a2083c749530383360f6a903ced50336481a980c5750b123422903ced5240e06640af437786ee0de4019519d811e02340e251558bfa08b2742c20f038509968aa926f04ca3a14299930125ce0f74048919ca5f30ef497c521ba30e124490d855ea6030ef496752f9878a0eac5e652f78382071407e820ea45b48b425d52df87560ef45e14e859d0a4554296853302724acc90391e4a5a70c4c16a441b83ce106a8aace8504ca14548aa519da33a0f74919c31b2341481e1b891a3a5be0e928aac6c707b6079c898c5c709be46823a3c3d90e8e1b22742c70104c938c63668e84915f0eb445748fb875622aa2b5c3ab18490996132856b11f64b54132856b11f638c489883c525d144c621e84350b8a14542d6826b0b1a14bc09c9131006645e406885caa2631b3437783770bfa1b22718c2650ad623ec2e28537240e37d498092f891f7463c96991548ad748cc97b8437240e0f146fa85070b4210f421a84370d9a1bbc6a08d3f11f623f467891a309da34cc2d8856b226244b434185270bf238c480353018b4234fc2c38cf109da3c6470f52fb8bee390297bc3c5240e37d493792f725f216c436e86f710061c342d092faa5fb06dc1ed52fb8d2213b467852f9a5d215b42d08d32a5ef168469f52ed83fe) (ReplayFast.packedGroup 6 0x22a449386d10d1e16941d99044924f1cdc6d648a98e6e488c36892430b4a327244dc89b014e22a41df927123cd22a6053889b164a0eb49388bc09137029c37786d126ce226c1e588a892074ae48c248a999a2332c70f87ed259e0f6244dc737245e1cdc035932f113648941d98897240a1b5495e8c130b723ffc2b58d7091374c745e047e78a2232e23eac3cb19611f467318e1e8e6f01ac4a392068ccb10a491042d18b7222a2053c0a705a216cc1b8836b25a910869608b56883700640a5919c85a301ac2c782d085d7227c92b91ea85a301ac70582d106e249641b58b7885a301ac70582d106e20dac1b085f508362b8c55382eb1599106e210823708360e9c5eb842702661cda210c5f516ca2c1c59c82eb8a221b948f4889e85a30dc41b582d0814f029c175874715a50bae05387471b761f4421082eb00d6358c3ea84ff0cca345c71c842705763afa3eac06b04064c0c8ef85ef2566468c8f98b7c8fa336ec21086d1248649c4175806b1ac619966e18dbf183219942718d17113e1a563dd91ba8ccb477c2d693431a2e1ffc3dd889e884336ec6b1806b0dde10843358e0f0cca02546678aed16fa08dc68b84271cce1ee43e1876d0eb24bec3f38db50c8e29e2210caed1ac610846678d6316fa36fc11b83271a2e109c816442195da10842718ccf1b7e345c193889f10161a52210cccf0da24c0c99786ef124e36fc2108a79070e46141ed92b903763b1420884b687ef333c6e192e5183236fc36f83f68f4b1b7c1f283f68eaf0ef45b047478b1e01aa210c23310090bae4a3806a814f029c2d992710e8e16945f483b11939029e053842105d6370c6b18d910a2201ac10192711832054c2a185ad0b3217a22a1c6dd0a861bda175cdbb00d61bbc3ab866b1c1e1994377866b1c1e13fc04a8aed16fa08dc1ed8199037217ac2e784df0d560c84752890305d51d5e6e18ccf15da36fc3ab8b7d046e0f6415d87d5270d1d5e6c886dd15da333c98183f718424b921fbc3270df2111c1fb46658cd613fc25c87d109ae3782210c4210b67382c03544218dde409c2108d8d15d2332c6af85111a26109c2d9812d0a4a1e943ba860f113608bc8c28b788b672ba46d5822f046e0e245bc44218eae01ac21085b3084e38fc75f45b399120ec49cc44218dde409c24b85d1034e16ac6a98ca91ac21dfc9a58cfb0d261f6c72086650f7616cc44c842109091d5e37790271b2636f45778d6519a237042888d19084e227c3e0878b0f0a14940968757046e0e1c5bf43ff819e173a053c0a707fe2b4e95f8d6287ff489403593030dde1f34938867502ca2b4c10183ff0d364682569c6ef0f9a19d421f9271239616948e98c9d17d234cc569936d14b6054c19186a520dd472e9388747a43632a2053c06b0e8e382c0359303265e49c48e58b7d0da2029a3a3c06b26064cbc36580a787b6029c3a3522583320f6a910c42719ed474e21491d2a4370ec45fc441b9782106c65c51d3884e33c27ffd1d307b135c637e85eb0cfe37ea3a3c7472341029e0cc86ef0a3e00942088419014e2c2e91983d8814f15ac25b81b9014e17ac2de80e28ad7140427c80e284cb0f145c0406b8ad635c47ff837106d601ac2b5826516153ffe2b582651ffe49c46084fff80d615ac1328fff075a2dd27ffd3151ffd2c2e1dc83c516153ffe2b5826527053a662cf8cac80d715ac03582651b5d24163698e488ad724141e2856a8e6f08dc9338e668223044439b4b59a6ae486a2b5c56b06d60dc49918905920a15ac1b8806b23e524162b5836b00d62df22b5cb59244201ac48292710ad536e63648d698bfe3ffa610c3d907b61d0c0cc8e9896b30f14482d22116b24c546dc9221120a49c41dc8c2096b34c646dc4905920a48845b949059b724884981932f0dde2d649989185045e0f349128ea50f721db497d85810da224146b48bfb25714cc699893331aa948962c08a6696b336e49128b58a63b1b649024b599b7248845ac9315263349c498e4c15886214ca5acd22116b230526dcd22100d636e45c352e780b2110c3d5c03104c1150e3d585429b734c546dc52cf85761f3c9c34b0187962c02910d221078a4b3a910d27124424c8c96752dd9c3e1fb43dd889f16714b5697c9318a59f01ac9108b7d075649c460c52c7a5d62df2910d3150b3e488295ec6d70db2301295cc23f049e00ca910cdb924e248841dc8bfea44336e49108587244b1b4c90241b787b606dc1c3522387722ef2910cb59268d48162238e48a3cb0efc5bf4ead99d20ecc6194db99b723ab280bc66b09792fee28d8e5096b3405c8f28b5926c249c496392bc96b3479480b936116b249c45fd51e5a02e01ac9628d6ea02f167c80b5131a2620efc8f35131a40a2c92822cc1724862fa2673c3b119cd405e756936124e24dfc1d6938c9d7f48849c34e81860e3a02756c06b1ac5392637491491d4936e603592c49b5b0ecc5fc4d8987962ef267ac429084e33d220dc3630bea1444372841a9ae309946ce4ae79d5a1f62402c32b202e3a92035d27100d620148f28b72900b20145734c15a57235c21fbc5f50ffe200c3dd87550f9e1c3473382eb0cc20fdc34a4ae7a4e201ac9af46b3981e0f946d3441b8d661ee47524407a2621c021bcc093244901ae1bc927100d61bac2cf83ab17f101ae0358379100a1bac9bf437984ca)))) (q (q (ReplayFast.packedGroup 6 0xfc55cc40d0065220624985fb081a18822bcc3490605059e33486cd011a059c4408df11572080c3798cff1272014412b857923be17bc2cc85bb0b6e466a6f8c6690d9a050437986bf0d8214cc30e83889573220402386690d9a37c40de8ab90de537c633486cd0de60bc42ce81870c7533fe33486cd0de61b048c24c4b8a223012440c16711021b3433486f30d7e0ff401f81bd1c2e37c2440c66911021b3437986bd0c42388c01f488180a2059c02386690d9a1bcc44082031bee09742bc803123be45d427b488182ce1b3433486f311022b2e6f8803e9103059c36686690de6014402380b104ba00b4018821b0b3a18ec2b186c10d7e0ff41ce803f03f205748ba855884cf00c401690992369059e440816704ce15de0a085238a6613c6363838684cf37d40b388810cd21b341dd86f30d7e14b42b0920c84031b348f986cd23064d8a0b3cdf51102011c334868f0d9a479c2bb91030de61af43608621269e091c2bc82d908d2059c09b81bd0bde17ac17892b302de0bba0b3c5c9091a0b240b3863b08ee148c6258cff05862b2a0b3c5c9091a17440b382010bc2166405b87210a6e125c25a84830e3e1014235845122b213c20b3c2c905e20704133816705dd440e90d8cab9fb629142be8d5687ff032c1ff4aef9bbe2bba088c30f022115e627f8e248aef220404686692206488465585771c42474c2bc5221a206220404686690d9a486c7108051226224e43794935921a167c49a51d3a3523b748e9521b8776483652289ff24170f141e68a00a40f167c6d6411187aa0442640c4db08c530de64083e1186d481651b859f1479480e1b4839ca3e70da43645103a3ce19a444085fb0c42440c8f98caa8af328b41e483b3144215f42bc51f387963902881c031003e0974023859d220318ec7074f859f0a44042379102a3cf19a436680b123ce1bcc8f5c493007d479e05888810cd21b342fd862105e61bcc8f2803e97a719a43668bd2a3cb45342484bd38d821bca2bccbd317b215e45f051d3826e453a898d14f216644c25e6d06f0d912b465688bcc974b0f8c5d251bba37632d24ffc9ff07c646fa8e5c40b216546ee2cf8cd6a347161c980513b8b3e355e6ab920d164144ce09286c8a26304dc1c34fff826e00ca440cfff110210342548a4b019e4c82859c36d06de00ca3d2c4350f4941be1b9906ea14715243645083819a033c34644f989f23902837c3750065411618e8286a00f16042c38cfc9fff02c496588808f4b05043d24c498c761bca457c8af25ed2f3662483e71799220633486cd11013bce2d88d909c834a1c9b28d6e9c7f13dc37949ff877e0f244ff47a590f60e241b680328e8f1e943a34a858b3e16846984881807e1bca1ddc88124162a141dd8cec9b8314741ba86c895f344fc01981390a5d15de65590a3077e428c6558af90f4a0eec2bb8a569b5b2be465a4dab816212e26cdc6c707392b8e6d58d9b15c536ae67683c51661366e1df92c297530f8c1f28ba8995732ac64a8cb50aee335a655ccab0afa15e46454d53a65a1ba2682c3e318b133e6274913299cf0fbc1f890b2942f0ef450b457b8af633e2574c5b114d929165748ebd07822912516cce707620f1c5164ce7979a0ed45224ba198760f9c5de4afd87962f3a57cca6b07762d82568c3e507c62ed208ec11d023e1b22561c375073922be0f181c091034adc5d047a5a492498c66b4747970e28341e48b268abb139c2ae45b38b76056c2af45718daa366a2aec4230aee448a0fdc8af110106e62d99271014e158403581fb0cd613fc92185ef0bce1aec1ed81b9082f12e46f0848b22e907ee0fd8417262e44c220bc41703f6157405345678ffe1eec44c455d8b020f142c48b3489f316042c48aca882f105c0fd80a70b022afc1d88aa2882f07ec053841709f216042c48cfe89f316041b585890f49105e0358417128e15742c484f88abb15c481e441b804e106a27ccbd5075a2cda20bc36b262a01ac2b0836b265e48941fb85b9082e3ffc2ae856a87ef0fdc2be85671a0d0fde6a9857119f507ee0fd8dab25a90bae25286f283f7029c98b8ac303f61d1c6b183f715f22b1c57e8aaf05d62b421fbcac3014e07ec3a38ce715860dac05381fb0e8e0fda0fdc561036e01ac0fd84f906d60f6c2f481990b9d1e966428d0117a61e946824ac386d64cbc053856100d648946d685b91ffe15745614dada62e029c6c68daba276029a673cce7186106de1b581b683f701ac2f7836b00d607ec97e83891b3203842e785e69b3337bc6f94d8d9ac615a46c84d71a1063cd4239907e814f16cc053489b8ab625142ab40a7814e0f14053889b24e22c02610ce1f0dd20efc92a40a79842029c367806b0dde35c41b8932f260636347548515114604fc2968ef30822401c301822907b12e669148b989b1b481c6b8c89b25aa4594610c89b014e01ac2c892c695df1b6c6cc4ae99d7a2cba571d20317412b0e2b58aa78bce17bc2de8dfa924f102c23249058bea1982454c4d906f1226e98b80a68e6f4b4c1ec40a78b66029a214c5a517d1029e214837106d644c40534429814e10a41e58cca88532414053889b0e6e22a421491e5077e4b72482cac3014e226c39b88a908522c946688237120910a61e586d1248617d46688c9d0852497a454c0a7079649c491147379136029c93891310e6e) (q (ReplayFast.packedGroup 6 0x4e4e12482fc92db25b42d2896ea7234a4c0e34d6f8b4635ba8a4d1490c154e3e31e8652a71b18f432c4271842a0a54138537b941a2e041198a9293f727ec578823114f94dd62538101099a142a8f4c2030bd127be8f4860692cf259c4f75373a3f21e029b6c28d05714d964e9813312f517662ec86f8a6c70d0c18151bd864246f29b0c36925454d7e21b852c9fdf3fbc019534f8e0246841fe83fb2277137c89d534b8b861c029a3c1e707b54d0e02d805d00c23cda99ad0972667103401f5331913e15f4966532d9d52162c991c0570a594c761f3836707ad4c6636d87faa13f13fc25a4c4581220c6c8e84bc799c631141f38bc69fd71a0c9bd86869fc30c6c16d41b3899e119a0d4c1b3035e06a47f541b39fc206cc84f5015a02a3efa98ac2ab07f1405680f81ab20290a16071802905094c0e0b78183030e3cea980c02b08850b4e11482d2a5f718c414352f9a13a09ca970c0cb01be142a801c47320054b7600d92d2a5ab07a40b14ef182f607ac3978ef09fbb02240438fdc81d7085c16f80eaa5a700bc22151d581120c1c16f91d4a1af0e5486b52cf820e01fa965d2f703c207021bcc12106f11fde0b1816101961fda961c4d5082601e2960c25f01864afe1b48055070d4af694982b8a56f04640b044f5898213d2950c14123514a661178998a50f1b1c2ac4e518da23942933c6951d494996274842510171a4440586068fe30e4490487f1079d498e6f58674a4bb109c2be9259a59a183a92bc27d0745269e4148e3292cf259c4d3929d12b5495689f852c92cf269c4ad896713da49544b989990772262a92ac967078a27b2928c777100527a682e87d092cf259c32789e692cf259c32889ea92cf19244f485f30db60fec19083410d26259c3ed87dd0fb21eec3c891411c66189c73c8237072225cc4cc898aa49309444cc52439cf2495c719521381f213148ea51bd8bea1dd43bc92130c1119868de8660a47345d499a415780b6055a410c091011a0bec410431981220c640714897898e102422847cb83b61f2a438c8711dba0eac44b523387560ef4442522981e201ca911c4ed1dd148861d1885ca1af0e4c86b521b91f621f290bc7bb0f9e38cc909d387045e0aec17e4f158ce23e843104ed7892219ac78a8de098c70c6c1148ed68e8b1b6c3a249d98162318a4e4c9d9139143c633990f09c2319bc708520d823239a2133c6ef04cd3b9e773920ba30e00fa737c0311cdd053e02e814ea4130e448085207868e0ce407152058ce222b28f9c2492309479e34091a097ff263c2d38bfea3a70dbc1c351d182164a0a6fec3cb179119ee33d8dfca2b3092438c514da3421c041fe83fb22770c5c73b513186060c0419c82daa2070f141e68a06a1fb03340678688a1d3037406f8688a19b023404984ba952f38bc54b84b4a19305642ad8c810ab1426613e8ff382b20e827f8c3c525c13fbe837918280df19340374f2591ae0ef443f4ef38406390a673cce721fa0fd485b4ebd993a16946544b018b4a23f2577d2d525f22c02478c5870b1223c2473c6c5073d0cee2ba858911cd0b363698aee82cf080c0e3406f82ce19a4166806f04ae1c648c2836d06751e9621e87a49ce719e416d4ddf83be46d26d6c1c70386046c72b4da580ae052a676c375236932ae7798da4986f30dc67645098192036c2844a458a3610722b8cddf0ae10cee180830306760b6a166c2cd00de27fe0a0838b070e1b1c30e853280df01bc1ddca451d7a482a166c06f02ce0eec16689ff1c8236b42ce8a2d195646a26d6c9ff02ce01bc1dd82cd1a91355e12d913093ff0f2c0b3806f077627fc166c6690d9a1bcc3608939269e0e1c8c28137048e00fc78a82cd157212f2655d27d0c7632ac2198f2499573b744cc824706d24d3c8e98cff018e034410749ff80de27fa531c3cd14370ee450d49ff879a48121ddc06f195601bc0b38fef077619a427f84b9097a10cc739932087771b3433488ad00de0eec6d68a631fe50eee1dd8d5713fe16947f84a638b4a298c5a94ff38b4a328a7f8d251163d3fbe0378747240e01bc89d874699ff071c0e1813719fd39461b48e5085cf0b0c1734f258cd21b343f084bc859b124416691e49ce70b348a64e23886a145c2994d4b98ce16846294cff811e00ca542ca851a952ae60498ab8953b2a748748ff305c6433254eca9d05be0b947f84a9d9fde0b8486448a987ca0f8c54e47e98b3e28da2bcc31305ad13e6379921703850b3607082cc86f307940af435587722ee21a9c0dd24c90b36067835480df382c0b386690d9a0d4c379806f069215e417f8259007e473c3ef80ee80df1b3433486f30d7e22b40d383fd03fe07e403f82b109f201bc01f91e5229a10dc990853302820b32037c085067e39cc01f81f7090622a41bc923925321c7c25f84d70b92018403780ed0c3a4a84246925d00861fa227cc6bd1c22220401f435382ce19a43668cff115a1bcc1a9825706920bfc01f91d1242648221a9c3fd03f216741a98e6d0c76121c15884f905c211a470bc21d05b10d4e35f817906a60cfc01f863b230e0de42b184d70aad2c3e1da83c1161d37d6792817d02d63cea6f8c1e50242057267fc1670cd21b342bc88ad0de61af43108cff03fe167403f863b05620ccc27c82e505c6121c234833f05ad33fe49c81c3038e023c133811b00ae) (ReplayFast.packedGroup 6 0x130c0f28faf010e07247dd8311248249d491f80cb00fe459c1c6804d0fee3ef429b81df88d621e203fc74f1f6a032c8ae807f1f660a3c80840bd83be02f205fc0bf1df5077e07a8fc309861d3c7da800b03be078c77d8faf1f8e3eec079853f0f3103d63968efb00163ec43a78fb51c0e38148be8fb9061203d48b6517d8196037415b86a906b2451c970516d8e5a3bec3988fb300163ec43a78fb502de3eb40f281e922da3eec7d78fc724ea021c73d9133899644cc7df516d8e9e3ed47dd8391207d44ce2648ffb9f923f042098ffaa0a30c447dd4ed984520b6a3a7c74f1f62002c0f08ec79dbe3bea3a7c74f03060abc77d4e4b81be032c2864c4581ea03c43facfb100163bea3a7c74f0e5a3bea3a7c0cb00fd1cb60c18fb103c23b7a393c2ed06b116d63fa8fbc80f3137403c432f817e3eb213ac2a11f65040e084807c81f30abc15682a90c623bec7d980f91f7e040c0b1c7c502ab060c7d84103863a1a1a07cc631063a137434340bf801602f60b78fb0801702f47df800b1f7502f60818fc91ff6017600f91668017392c7da800b1fd1003e7fd8fc88017040c8ae8fb3051e482493a875f0e921d3c8be82b71f720fbc1c883111f92002c7db80910636003c06f81df03c241447638fae801f0c6c048810300c631147e1817f01c5002e7e4810322ba3ecc16f832f065a1a3c05e80bf01f2058c7e184d30a1a1c9c2e885b51f8d00260ec805d07320024920872d24ea003c13a40098012002c0aa404b811208647728ed91f660a3c14c804b1df50a56091913284df085c186829504dd45a68f68072a2af0c3c7dd509b8a6e14fc84d4ec79d8e3eb2891c5551f8d405626291569ca7022418792408f93104472944a38312448a0f5c6490b35073603084c1011603dc0f5846b08e2075c7de8fc51f8e02047dc8291039a4904394923f24ea1f220e6c1c9039a072c7d68faf0a9a04840af41eb81ee07ac03084c101163f347dc8291094649040e681cb1f5a40547d75123a5663f1280ac1c7238d3f560f4815e839f073c7dd44a38946462c7d944a3864249d40f584a307ea0a741fc8a328f931304045918b1f6640547df8fd509461744767807f1f7a032c067846b0f92225a80ace470c4618cc94d4fd5a3163ecc260879d09463b3c7de8e6508d613ca251c28f055e40520ebc08b08d63ef40408fb90522401c7d880f7098601840e888bb23c2075a148c305060e0c247db8fb51f92088c15792fa83af11ac7de804d0fbe462c14782af202a3eca0bfc291042a0c24261806101f2033c26f84d91f8e3f04045817f1f6207442eb87290f3a075c2358fd51f79075e26184f31faa39920bfc08b0986018480384a30f1e48fc8f0924104da076c0eb838d1f5a05fc7d747c5a00e3ee407c829f007601cc38791f9097e3f2426f84d91f8e3f0404588970a6e14fc7d683791f5e3eec0ea87c4a13705947d6505983b23eea725cfc902060c7431882af1c9514e67e68fb88947131c44b8fc902c714dc82c84a31f5a07840b144a38a6e14e429f8fc51f8e17848b641638206057c1bc81631c5a006c7d7838d062e0c6c18e84a323fe3ee47dd8fb71f6a3f0c14780f904322c6282cc53701be137c7e3853f1f5a057c00d9168a0a3040c031807d01c63eb40f192a6a09303cc039503586163eea80acfb524123eea803c47308d63bec3838fbc908f211c80c8e2b0e851e8e04487a29eb30e447dd4edf82e63eb2720ce071c0a1bca63ecfaf03aa3eea385c70b0abd31ee63d8f9908e6448a63dc46b08de3e8a621ce41185f16248034bc7a30a46a45d7c055028d2d4e5a983c5077a328a5a9cb1f07962d4a5d6c66d068a4e4a564cbc718fa0f846174abb985a336c1f08c7a87cb0f945e283e718850f961f283e317592ace5e383e507c62eba2a3c5470d9122a64548a9f15660f9c56448a991522ac41f08aba986f30dc7ac817320a130de0c48ede95a32b4461b4fd3876630b27e7cfcf05c60b7c7e94fcf9f9e0b8482c4fe7a0de0e7a7bdc15b0ab13c260c1817320913c1e7329030893f3c1c81a849f1f853c1e25084991f811f16185815689eb03cc3e284f4946316f451844f5893213d2778c6bb07413bae02691fe98d73a247418300939b2734099897692fb04cc098897c98cb2c245548237183931862cf85a312ad2e961f28ba49283300c63083e1196d23f66328c0d07c2330a458ca0113ea28fa397c72f1de23baa434c141233921661df8868903b19bc47e41bf811a023c0df881d10b222c247ec437219922f633891b290c723f42d0891e908b03e4075479787960f14431478981261abe01f8e0e8913057c1cf42c787be173404b41af9fce06bc84d42c581aa03442c8858d0b8d074e337856483271abc80a414f9e0e053c78182df1e11053e17082e31ec5027629584448133074c0898409098e14fc635879709121e248fe92db201e064c24282c5058e026404e814e90571b141ce43df8122023c1ef4821908a2084161882a90b321644a082c311793c1e7838f6105ca3dea9d0c16f1ea54b3633687cc9f4310dc7d08e10a4f71b5c966889893a749ec4e9499b9336169c62c539f98ce168c4cd4da793ca168c6d3539d897a12e4446c41f090622329cdc9a50b46331286ec671087a43729ccc301272f03fc05a53958bfa09147084da99b523682902c6cd2409))) (q (ReplayFast.packedGroup 6 0x3cc72d847321360e340eb42719da63eb207ac0f50d3e3f2207ac62301ea3f243808682844701a4071802b08c5075e138803b22d1073e1128286839b448c7d6419785be0cc2005c32f0016061e7e1804d80963f22005c00b1f62073c026853882ff01dc004815e809b002c0268fbf1f6201dc004815f0a9e061c7e2404d80163ec40e68fc100ee05fc7de8063009a2ae4261806101e600247038e0507ea065c2388fc523163b3c0af8fb3051e15248ea82291f6d065e0058fb1039a3f040bf8fbd081a130c0308197052203cc0eb800d0e523f243ce84d909e6125c247419780163ec403b85d70bb6065a0ebc00b1f6207347e0807702fe3ef4026840d09860184148800903ae48fc42b845083af03cc03b80090f42490427988ef030e125c0af93271f8905fe26180610522002c7d880f300ee002423584052316057c0ae8fb30a6e0e34228878f247e478492083f5053a40fc4618831262a3ed2073c4c308d61efa039cfbf1f6a01cc7d9817f1f9101ce184806101e612fc067807700123f2426c84df1f823f1c045840903ae039c45d872924824784387923f08a2426c1c6807322ba3bea073c077001207440ed8fb11f5a002c0738efb112e1e3c95791e10e2a0554039417f86120c8426c8fc109be3f1c0eb808b01e612fc0bf8efb00761f140ab821383a23ec20eacfc909b23f0426f8fc703ae1024045821300c203cc25f82690436088c7d98fb7060e0b7c07b88bb24823a043a8923f05961144229865f0a7a14ec6f283d31f75043e08781c989ba3f22087c68b0012043a0cbcfc525663f1a0b8c30900ee00243889275017a05d40aac38d02b9003e205800e824b18bc3434123863a18c4492404b8246138c0258e5d020e055477d404b9f721a74269800900963f140cb81c901c602447db8171024a3ed20e4c06300ca05d477d4171852e3f140e4817107ea3ec4005805e83933d6407d4171852e0c246228170832f3114182831b063a3eec7db8fb507220fbc14b80fb02e349d43af832d05be3ecc398805f83123bea025c69d09a614347dc8c450bbe17947e38fb1226607440b88fb500be0a5c02586230d0e0c6c7dd8fb707221eb47294171863a0496318868680973114004804b03063edc77d80910636018c07141238d3a134c08681c91df6048628681891f8a17940aa410f855a2492073c0770012215a05fc15f1f59021e086817080ef01dc7d680bf00ee3b7a039c08700e502f614c81e9010f0014136407986ee118a03bc0bd021e00bc0908faf010e01dc0cb8fc9062e0c6c18e8fb91f763edc7da8c4507aa017c09180e71f7e01e47e387051f82403c26491f681cf01dc7e483171f720c747da82971f760c6c7db88cb00ee3f2418e8fb500be04847d783171f7231140cb80e1010e02f4017927501ce4902091cfc9024a048c7038e050c51065e0908c7c80ef01dc7dd40e7898e4c847e0407782423ebc0ea812300ee1cd4087802d05563edc1ea819680f3155403c40779f920fac0908faf03aa01dc7da805f010e049409180bd005e381c702871d0a7e3f1c07384c309823efc7e085550c6a4b0a073c02f024604947e481211f5e075404380bd00ee3ed402f83eb0e3a009c0108009097e038c29f8fc70ec21d240168fc31cba039c0838fb11f723bec1f98299066a1a3c34386231dea0c3a29fce071c0a132c7df863514450fae01080270012039407980e309a63f0a187cfb705570f6c16d4077824a048c7038e0500ee18dc7e440778042009c004807701ca03cc0718fc309a63f2203bc02d050e0a3c29f8fbf00c204847d7830f1f7607541c68087017a3f243968fc3098622ec03b83eb07de0fc47dc8fb11d060aac8038fb31df600ec0ab43eb83aa02f4016871707d63edc1e88fe08e5b3f240108027001247442698fb101c6041c0c18efa8a7f0c3c09181251c0e38143648159005e18e403c8fc886ef18e4364430f824a048c016828d1c0a381c31686c8817b3f2405e8305021e00b41bb84d309ba137c26c8fc31f7e3f1c7e0872d051a0e340eb830f1f5a14fc3e5878d112d0c3e01680bd060a1cb41468e071c0a04840928fbb18c60c3a0ebc47303ae3bea396c63101790dde182802d06ee0b6c8ab8fb686ef009c18280210012038c05e802f003600b47038e0506ee1cb431b8687050e0d4481a8fb88c6f18dc364472d805e009c010801b06ee04a41ed470589b24c82345c10902a90c3e1878fb68623017c10c808901e60a6c1c88b1901f63ebc93a8e7b1ca63f1c0ec8fad0242128a0f4c299245107260868eda82e30c5c94140f783ba3eea07ac6231f92137c18b86868183019476f407f862e3f22004c0091f8e07a47d6872d1df6002c7d8807f1f7e037c065817122ce3f1400f87d280131cb477d80f51f8603cc03f8fbf0e9e3ed40e480df019613148ae91671f66007c231862300123b9429c400981ea3f0c079807f1f7e1d3c7da80df0116021c0608fc11f5e104c0f28fad1f76002429b846081e703cc07b87f4817b41447da407f8e9e3ed405e8fad1f760c4407a8fc303c23ec407b807f1df611cc26187050d163f22382c29b0e091a2e07a8fc3017a3eb40f08fb101ee07947d7808703921d3c7da805f1f760c440f48fc700fe3bec23990150d1e037c06e86230e021a2a03fc74f1f6a017c07a8fc3017a3eb40f08fb101ee) (q (ReplayFast.packedGroup 6 0x4d2c0c081750d261f6c3e78663057637cc63382c315ca383c33886731b3a499469b417582ea2b940bf8327198905d64cc824914e20cac0ba8cc48303048c0b28180830b19cc1814181878a2dca0bfc6d106d226648d483fb07fa0e7402a8e8682eb247c48e80e3068e0fea0b8c40d264105b612a8e1a82cb251c0b286d719721a0436b8913122219fc38085bf01c608141fe41658e0216e436c86d7180a0efc1e48b6526c229b2091c6d70daa048a0b1c5bf0e01055e2d28cfa82ab169c4d941239b3e251c6c541218b4a34ea087cd8f1b45042e017801f028903ee07d8131026625e207dc9d1025e2d7a07cc0f9200a05f479c40f982d605cc79140f786e233b207ac0f520a605cc7ad40f5830605bc79e40f38d8e0e7a072c6cd1019030606e8286817f31ec23c8f9e817b1b2c8b2839d073e0fec35b90a306f1028615683fa811319b4339850a80ff17cc405400580ce001203cd303186d01de28a935e80e70dbc09b8e1c80bf19c4310405b85864c72026c25502860e2201ec1ed064e42d201dc9d30b4e35ba009c033227e3052008c67300d5003e9628d62801b19cc6d5400b9bea05dc0c481808013129c712801f249d001e33984bc80030004039400584361f22000c00500163bec345817f00023efc2a78fc500163bec004847d000e3f0a004c17f00023efc2aa8fc70a9e3f140058efb1f7200347da800501ca05c43d080071f8613142ea84f3001e39947fd400782fe00047df854f1f8a002c77d8005021606147d84001809a05fc29b80010e1e47e40038fb9001a3ed4184800b1df60a64900807700123f0c261845100260554136400780163bec2398186800301dc004815d1f7200347da817f0a6e0e340008fc70a9a0282000c30900163bec14c8005099600040e88fb11cba401c07980bd000e2adc3a64001800a03940058efb00b601347e18473000100367dc817f0a6e0014072800b1df6016c03b8fbb06160a8c0088fbf001a1c3c25181831f8e3ec426580f71cba401c000c72b000203ca006c0111f7e3ee4004807702ba3eec185839b02fe14dc7038e050076188c316800d0d9215447e3403b80163bec03b82a31f760fbc185800501ca033402d8e051cfe3ecc02f8fc525663f1c26580f723aa39f47db8fc1108e3f22008c00900ee05741cd817f000a033c7038e050aa6105403c400d899647e400280e500163bec02d845508ae11cc0068e5d04261ca2002c077001200147df807f0022136c7e381db1f5a02240af401180fe004482c8fac802302240028fbf00d2004401d8fb500163bec14c8077001205941c6803d0e1e480407d8fb7012202fa01ec089009a3f0c0028fbf00163bec008803b1f6a0a6401e85b481133eec03f80051f7e07640ee81cc80ff01fc7db8091000a3efc0348009011202fe071831b1f91022600281c91f7d01fe0268fc300fe00147df801100763ed4184800b1df60a64622805b01121e8c92086230e2200f47de840b14463f2201ec03d08f24122050cfc500bf002c02f407f80163bec03f817500fe3eb425f80051f7e01a40058efb00123f2405f8fc7098a13247e18fc1243e38bc0b6867901423ec205fcfc9000a3efc2a5862f1ce901fe0028fbf00ee00240af855522663f1a002c005030d01ce0058ec6800b1124008803b1f6a0c240058efb05323114004807308e6130c7e4807f1f6e024418d80e300ca3eb482c880900b649040ab872b24ea00140a9826c80ff3eec01d8fb504320224261800b1df611cc00883090532311402d8077001201fc920872b24ea14dc1368399017d01fe261800b1df611cc008803b1f6a0c2414c8077001207647d6807f04da1d34900870f03d2001c0af8537156d01fe01d83911f6900ee01d831d1f9100ee0c3803b0c623f2201dc07f1f7e0044004803b050e0754492403b80fe3efc0088e7f1f66002c77d829f007603cc38987631f92311407c868f01ea03047db40f5860e065a060c06700220c840058efb0012058c18c407f9f9218cc00484dd044500460058efb1f72004403f8fb5062a18cc087407f80163bec14d8fb9002201a400480f51f6604847db81d701823f04049807f01c5030607a8fb302423edc0608fc300163bec260812283af03047e1800b1df612fc091c3111f75048609180c11f863ee4008806900163bec0048e8f03ae39c426a868f1f7a3f0401e847909e903d60608fc31f72004403480f500163bec0048120824703047e18fb9002201a407a800b1df6002414782b3055a3ecc7da812182421c3c900826f1f6e3f2426e8e8e8243002c77d803b00ee0024824847d02e609c47e240c19f7200440058efb0d52133c0904011809a0042025d1470a1500460258fbf01ea00247e180c11f82048c7db80911d1e4bfc7da80651f5a002c77d905920a20042091c0c11f823efc7e1804b001209d47da82ad02463f2213ac0f500163bec923878f23c20a6c77a40c180960024049800b1df63f2418b80c101c5075e1898726809703d47df804b01c2002c77d8e0703ae09d41ac86a51c1e0a8414d8fb31f6a097c148c63f1d0509d60058efb1c820bd413a41d781ea3efc025800b1df6381c702804d1f863f2446d84d91f82491c957871501e600ec2f18fb280970a3c15982ad1f663ed40258fc881e711cc824404b80163bec01d80770012012c26f8fc31f8e) (ReplayFast.packedGroup 6 0x204676e8810909f144437085f3084e27ba3c1c06900ce01943c1482d8be61134303814d122d20468b288110ca2193c324882d11162284430858f0b222254226884e90c3222c06d80d70192143443b8fca909f222c44e806900ca018c0128017088a224c2138f9302e641fa416c3b1036920460da83b110c91e0e86b9074836b06d44308edd246506d60da882d1dde0ed4442466780c63b8c149857f852e3d8a0dac8c101ae032403280630f060944466888f036a01e4103814111921ac42bf8427210a05cc7cc41b58f06223c128887901920364124835b109e23344608063004a005c04e86671166109c4648141102202cc0da88c302e63d3478082e11bde3d2a461c06900ca018c795846f209506d60328063030605bc0da8efc916701940318f091e6a225e0b78f508ccf00943c18251111e02742b088c311822334124884f01ae03249348207251a050425b88c90906234405388970ccd223e3c18251119a08bc032806300163864411888f116617848d488850e02234446c86df07ce17623c1c87901b203240338063057226641ad888503e20ee446a864f10f2032406c835b118619cc3c148c3919a230443c88d301b60324034806500c6009400b88c70a16110c21284e91d6635c23c1c939235e1e0a45dc66d1c1d225e16188b29123166c03c487980ce01941d188790772221243cc8d50ca220b41da8edd1109215e2f9860687bb0f749a748478dae1b6444a48318d8e14ba406c2a9271d202e212925886330c643804809a67a1a4a3fbc9fb26f51d669898b7285cf1d6417347f58b3e3572216c1791cda1002153c2a72511039e250804308d61014073937308591fbe0b790b48fa7156c49786bf0d8e1f122edc6d70bb51f2e89f85328f8b4d547f7441986d20e7a160c4191ca10a6616082991fae128484547bfa342173a0f1c5ef03c6179a3decb87065e31da3d6c5a10b52259a3d1c7990f430f2c1e28b2c8a0b1414355479999d60ef45ce470582e605ac78e43f1a00205f479941f184920e2a0d7c3f107de06bc0f846fb8e0a270c2d18d4683bf077c6388c4089df13bc37d899c8f2f46ac3f7931a8f1f08cc11a8a9a8f1b16a42d289b08ee749ac2d3929e86a707841fe83528ec7468489d87008ec30434286475f8a6e468c2b78d208ea31b1c28b8519257237e23a7d1a31a1616146cb474d805e4c823a4c4b91fc612d239ac0b10ce648b2398c5f311211cb69af86c31c211cae5d28c508e4f0064980471d878a2c9238bc5bb1ef51c5604682fa8e2725f44ea812f16c504ae0ac812a8e23034c7f344ef89de1bee37d89ad07ce2602098d365026204bc5b0470f877a2e1a382c5a10b5227aa074c0e901491bee1f183e113291a2e345897b079625a2345c3c5077a26aa33cc68b0cf11ade35b8a4307822cb235bc3c7077a284a356c2ad20320bea34dd2dd0a651a2e1e383bd141d19e659483c1147d197e32f8677878a454a1f2c3e51575197e66c83bd171d18d635d86c10d8e3b62093c127034518a61f386fa8bb71b643698c0c8bab32ac6e145b989da13a469b43d78db60f5a2dac6dd252906e630281b8814f181405344c392723b820efc4c303bd15ee2e8810e8ae319ac84f456d89b24292166c6f5059914e6373853883af06f40eb4085810a3f722aac515265907960f291da8aa700ac737453f8cd226fa29ec01b0f7914ee3cb8f248a731b4c2b843f787ee363223ec5fb228511ee1b992e288ef19ac8a844759a0e34642d88d0c88e303f46f1446d80aa469a05fc0bf18f611d4238846d1f2d02fe05f847d08f611dc7ce447da23e11f47c940bf817e448227ac5910bcd136e09f81391ad11356376817e8997201c89c44c98cda46ba263c48f00d508b6140822c898b164429744c19daa0dc48e444a78ce646ba251c5f91c2108e611c871a891f19cc45644579e321ba222ac6cf0ff9114e28b810b182911460548416817f02fc89343f58ce20d0493043f38d6a0f621f5c6091d560cba1ebc5f70c4d0f4e2f9919324a2245a1e4c69511310e662bd8d0919fa15cc6aa43098a560c2204ec05701390b961728fcf1fa10cd67ef85e88663156c08c889a865f0d941c040bd8dde0dc405e8ed4865b107c2b6420186d20802195ccf51a021094696431b8d361bca18cc54d25a90c462de867f0df905c626b8170861f01a48e5430b9f2e12747ca429985824202115c2990456297a184c057241e1112172c0951f9e415c1729066860f0f1c1da8bb8806f00dc02080431ec90b2e00e802d028d0aae0669280845708ac14c842314a50a7e09e81371ad10a6681d822a84eb2734098812f16b909c61f083e7192d09be264848484db015402881c4831b063444b422385864c6a109c11f22d507a6331877307ad076e6ff825700bd076608d819e83af03f40eac04f016907461e08b7e839b2ea45df41c980620b620cbc02d003609820c3c4eb0d2105b609e816c830310e42994175a57e2662091c369230a0e7c12a81590065043e091810f2341048e08786d302ca1b4c36c8c1b13321b4c49586d71b261b6460d86d51b6e24b41b4812302ea09f47f992b882eb1b4c9ac41238bfe117431e82a926b1043e08786d3024605961e28b7e82471b4c36c8c1b0daa36dc1b483cd254629ea087c1230cee043c0b28d0d1b421b6460786d71b0e19fc34086ed0d5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aac228867a82af1e0c0ab86b10dda409a3c1c1570d621e0c681866b0dda383c1e28b348f0705540ab86b10f06209c41ac59f1a19209e74e801709fe28c410191df0b7e466a411cfe123411e0e35881571fb61d3e37688d28d631d3c358801711c64d3a358c7830d6231344118d0f16722b341b28133046e0e043b387751c6634443248a4f20ca344a411c74f0f06005c26a8097269d1e0e358878302ad204e1de8b348e9f055c626874f0f6f32241de8b388f071bb43afc6cb228d1d3e3a78d0f1a2a3224566875f07622f5a3afc32706d246141178d1305cf0b9c75246b199f61ac42cf85a71a1a382c4d9474f8dda3aea358c6b11a060f2c64246b19a1e345c6448d1307662f5c2cf810f077e2ce42c092991c911a8e33980b10601199638691bd0d2514261e68a328647413c119832305cf0b9c3e144c3802e4d3a1aac02d26f10c2e00b914c82af055c67842958b5233c2135cd030cca348a0dac0171205062e3af874e81b7377c0e340d98cde12f206bc4310a59032600b813d1ffd019e084831306b9019698886e880c7018c1aa8c9480c70f2c1d88be080972a0c1e28a0e804b04640af4023852a057a010c30b1e19005e00b81b500ce00840118871071645942c88e0b1149008e0da83fd00ce21c4010918504d616b446591650716035c06484c30b2a15dc104402180ce008476e80230b1e22541da87b71071008e4388edd0042247406c806311f206d443880211dba0364031801700ce09ac2d686b10096232c1c3806510261b2c49c80db004a008c8a3826126420acc25b818b08010196033893901b6032428690270a11018e48e806701ae03240328063211e1a8c44a83b5104620e41048651028224640a8c4ed01f10366033891d0042239484781508043019c8b281b510e2008403380d70192164406c8e1902820ede10483fc81b30084033859110e21a8c49c80d7019203640a08577070e383c17c8e550389036606b80c90412208c4744021836a036401083fd11c21e0c0da40d98a6e012e75a80668043019c01088c71185008643880670d621edc365893901b6032400b80231026098402580d9111e06d401080170406051c0b583b69027019c49c861b0f991ede94e81b48f07080c40943a988de438a06cc1b508020acc06c41fb82de3cfa033c1fb00ce382c0da406985ee071a033c8ef01b606d41d4834f0ec201a43c181fb00ce019403187b7078a0ee41d1885d10ee050407c482380ca018c03c88230a5621023dbc8350f0501a63c188ef036a0ea41a7893901b601a4033806500c6209c3b0859d001631b41d186f31e5202fc3db482783f61e0c0da820311de0ea41a789390042005c4118c6d02961bcc7778f291166036c06483b91116224c42084270a16244444e478383f606d403280630f06209c4258141126a1664101807890971e0c0fd81b500ca018c00588230406166a420c8b300d2018c774888f08d611e49d0478380ce01943c183a324351e0e47a81fb036a24e43c1890d126a080c7078f291166108c2138901122224ea3c1c8f503f623bc0da83a9069e036c73581410ec223620fdc8ef036a0ea41a780db00ca018c010801703f61e0c43e89491082212c47a814700f2162c48e8761244521f61d481b50f0607ec77788ef069e036c03280630042005c4208147109601e42c587610f6e0ee4464484b83f6008400b87831082051c28a80d7019201a4032870b04112106064806500c60e1c005882300f6232a3c1c827078a019c03283b9244107ee0fd884100ca019c0da88ef07460ea41a788a083f7005c0108783028a208c03280630016032403d870110820194033801700421e0c0a283a300c6002c2b081fb11de0c843e84847878a2de2420c783104f21f40338065074623ea3c1c8ef07521e0c159838a8f07019c03283a30f060ee444a857511de06d41d4834f114e211c1908e630dd11e0e0108017028e24e4034806700ca246c455815311ea23342b98e0f104e1e0c1c89063110a417a3c1c82700ca1e0c4429078904f019c032806310823cba215c40508550ea61d4884b00ce01941dc83a3104d204e2d3881291f316842cf88f88d4724e435191ae922324e477b48f38be6497a447c06900ca018c78f8d71111e421a477c3fb036920c6418838691b3247449c806500c603e427684e71292115448048cd81ae0324032806310e205041048890919321dc77448359dba1ede1dc888a8ccf082420043b780d2018c41a9033206211bc79143a9851e24e400b80230752199c63486f30c36232432e43a9851e24e41d487b71c1d0ea61db828f127221f41d488ab0f6e23321dbc06700ca0e8c1db487990f20e2246ac14110f237e2468c141106237e2464c939002e008c46888bb04c103660da893901b2032400b80231c1e100417a88c906b1232e03480651dfd0ede1db88ca91a3005c01188d104b9234e3358e0e919b233437948d19272005c0118c69127d233603380651de1232e1e688aa8ccf199c14d8ee2919338c413048c792724ac2461c9390ca2005c01192cd04c123061618ebe91430ee4453488580ca11bc239817d110a14ac4799004911f11e479b488580d2019403188b30bca35c2303d1d70c0d21e6363853290cb19c48d74861828214d20c2c0b10309204633887cc836b019c03283a3102206d41e583b11155) (ReplayFast.packedGroup 6 0xe1a636cdef07b127f61e289fc98d316a45f54c678b4630724adc5a70b3e256a631c0dd1b3131467e98cda92bb169c4ae4c4d87962f12624cd750b3e371a622c5a712e931065fe85a7131930de59385a1163d301610d828697c7033c1ad4bd9a7162b925bfce8916fd26be08e814692df26bc947896e937310d44dc4bd78d9a19bc8c042418a3209025e6c3412499094e1298d6d0b4234b2129c59f24dd0906129824100652ee62d28d3e92af29642d4895692ab16944aa4ba58bf617f44ce4b9d81ba032c1ac4b0b8d8a0e7c08c815f01ba2c2a5bfc287062a0bf24dcc5f9087a26e259cc3c516711c5e28a858b0e2d2ce61e58b20963305641cf4b0b8bfa0a1c4154af9a4da0bfa567cc4318912aee1e68950957320e42fd8200956f1b346244aa79d060fea281c50309f6038a54dd197023929b637788d294bf475c3064a43877e2daa4bcc3cd12f128fe018801f04c10de61bc83a2945f0f145cb41cf81e6073a507c5150abd27ee1b4899925820e724f5c1f907f9274e35d86c893a30f143ac49cd8b3e169452e49c393f2282a4dfc3c51405012e37383cd009526e636786bb118d0e6e363839b0abd154e00f8552933b050c4ce483586e220d24dbc59f18cd26d636186390abd26ce991852e9363031472149af8b4e49e24d6c0c307391f4e5e382cb02b21f4a4cec13b006525f62d389da92f30f2c51f4967878a2e32340c6810cfe038a4b1c59f14d1254e2d0859f1a55252637c8cda927f13fc0c2800d22f62422109ce1906d6461411f824f0da21bbc109893f11920a7c09d892c927f084c364493b966a167c59d49398a36232249ac20512630d34200492f8fda1f3c9ad9386925b0dac8c2824f07b638643c6c11b028d0a5614a89b28f071e0c3c6492b908a1a4248fc7510a5d23e659d85a312d50cd628a833491c3162c53a43359d52162c19a45bd828216f2457c0b103851cae16193868b7b238429744f58fa20b7c9c3432386824af48f8431b9a2e0ee45eb415582aa33ea138c31b17720c6c1388c3886371cac1f08ba517c5055e0ab831b115e0c8a114c22905b10c8e18d8157064624b43808eb109ea1bac20344f586e24d1a191c31b02ae13d449688f91256247c2de8323123b247458e83c114650c8e9508645191224c449a892f0b46258c4dc8323136d24d652885a312a524c61e38a2e925f2b3c68e83231a3d24b648f8307149d24ae9b4891f89ea194418d491d877a0f1c50145c78b8e1c0247cc1571d620c6e47c84f52342055c36786ed06360fea264c6ed0991246e2d1899e8b7b1bb40ab84c909e90d2e2de834a8cfb19f48d04919812e130a457d165115e1c0227ac4f511d6130a489c3b9079a2872488c3b517c124367f591a092071ee43b6938689eb13d464448f78a2a232227ac4f522ca23da47dcd230b0e346a27ac15711f2164427a89b30b46343247ccc8911ef0f2c68b402380460e8a477c8ef0b52168c67948ef936a16844d74343866e0d0c07148d9819e037c10348c58a5e146406d45bf8756287227ac5bf22ca1c0427a85bf02ae22be16284c289330a640b98021804224c424c84a11e2117061e083b5160516fe27a83fd09ea07e40ff85bf0e02170447580e323ce194a2dfc4f51c1616fa42cc1632369036e06d81c48b7f1c0498391a089eb055c27a88af0b7e1bac42c88c517724c5c1d58b1c918b0dc4912840690b3055c36784f50b7e131c42c84f5262e055a2dfc5bf115d21062b58840915f13d40ab93171fb513d664483bd09ea2ce242cc3bd11f116fe758815689eb16fc0ab86cf0dda050495086f309ea1c044578fed11b223ec42c85a107622f4242cc3b117b113d60a08591098a234429a851700b2110c25684b309ea3fb40e245bf82ae16fc46288f710d221622dfcfdb02ae050447785bf070e22bc480c1e71ca923ee64185a1191523e659d85a1166523be4778fda91eb0bf418080ff06b923be2df8157028215dc8d4838707160164363830f0a5e238c2af859a91d30de496548e580b2313a471cdf1259523860a084f08b7f16fc7ed47078e0e4e422dfc1570d9e1bb40a086f30e0216fc278852f0a6617840e381c10966014c96991b491b305042998869182a10e44478386919b0b2c1c447cb878a2cf20abc15719f51e363c68cee802f005c3e547d3802e1f4a1eec01707b91f1600b87c488db005c2364751802e1d423b1c0170ec51c4600b871089b7005c26d41db802e076a091c0170245084e00b82129197005c6b448c9802e36e214fc017053d1f2600b87c8810f005c0434013802e004a463c0171799230e00b8dfe9167005c92a4285802e0a12455c017240d19ee00b867a914f005c89d48a1802e2ae244ec01719fd225600b8d568403005c1004893802e2be2447c01721651e9600b87a48ad7005c2b5488b802e41ba442c017257121f600b92308aa7005c2a94877802e39da438c0171bcd217600b8dfa9097005c8cc4839802e453a35cc0170d71038e00b80e28067005c01946bb802e44fa053ceed014d055e0aa86bb02ae343c36581b9107120d676a8379073d1aee41a8947106a055400b8d0f02ae20e40dc86bb265e4894585856b0b32210600b8aa68373123c0dc48398b4a33c2413c7090c791e0e2d385a5135d1ac611b83ea8d5719cc8c044518cd646021a5c0171d3a13fc33585bf0696)) (q (ReplayFast.packedGroup 6 0x76c02f86c500991fae3f581ed2456334a0c0c6c7030117362e6886919d9268638b8c8a931f13fc80b475190d21d424c1c51718290a2e378830305160c02092c4dd024902661b48bc68117022c04c47f185261fc20edc61103b525ce370914a912b225467f47eb935207d44f347a583ea25ca36cc057114905a695b91d302c102d60f8814322b20d040b480b48c0316042c48c848b9b21a43d2427b84f60cdc15c40eb81d6092438c85cc815319cc05493628b9b03ac70482490dce0c6c30081f106820af40b4824903e20d0415e85cd0c8602d421f88a5249a167436c42bd809e012435682b8816b0d040f882491bda050c15e86ad23f602d2300c0eb0c021fac4a443278d8a0c9c44749498ce609240f891f306da24bc45280af12030c0c4808300925f1a8c0c28901866e0b6a0b4c24902d2406415e47eb81d6180433991f30e4f1b048d746d9a3e61b1436381f10492341c09e86d90579180630080eb1c12342a36cc6470d5a18cc157841d26ea02fa300c0eb23e607c43218e09049237b40a186010db20dbc36086c70a5a34043938aa88c0303ac70482491bda190c373831b0b12180215ed1f304920ae49499167057a033431a47718d8a1b1c3aac41d0e7b470431e46d98b1626821d9c6ed076519fe368804d26dd198e33f830a81d7190c0754629884e2f92300c3b9159218042d483cb177518064c3898f1306109493d40eb8c8e03aa27ac60118e103ae9b080ea80b7016c60040eb81d60ee460b419f833e0f6a1d9c8cb13a50ca61ef836b1c3204ec47b40eba6c203aa193c45d0c79084e1b4827d07421b440ac8bfb110903ae10986e7063634b419380eb06d616241d98e0b230a0e1c49683db18c60ca21d9c5db0dd20ee43f6875507662f2489b8aac87671fcc386892f178a4d1455543298276067a075c6e706361624147832913d203ac91743298772306a193c2130dce0c6c69691a30b360c9c035892d1a5a1b9c18d82132346166c193806b06d60f7c2ed86e90fda1eec68a9185070e14b4117823f083e2674307843113810c9e2ed86e90fda1f3c3dd832706520ee45d88c590fa24e1c44f8e4905be2a8a194c5db0dd21fb43dd83290766227c1dc8c0287672bac6e943299af2167c6e54327851e0c9c19483ed058e345429781410cc50ca62ed86e90fd645040758dfd0766335465e8629188d0c9e19382c71a2a14b44d9852f028204ec39e843119e90c9e2ed8c511d5a392411788d11a3503ae70f87ed0f9e1b4c8df87d107ca22a49c383291c920c9c16180ea84272404373831b1a5a26dc10985890ee21b6470f8e0b0fda1eec3e783b917fe346462084f51d491b6660d86d90dd21fb43dd8db11b7a227c6b2477195fa387c3f687bb0ee231346fe889f1b111dc657e8e1f0fda25243b88cca9293387c3f591410da60ecc4a44afd98a22bf436c86e90fda1dc41d98ce88ee31dc43dd889f168d26de735858b0a2a3aa42aa852d02760cc422e845f136e4cd455480c701a2217c103916700f12aa6368830f119126de163830f0369240637389010b3a2aa44db82c71a0526de554806b12021b9c62189b706352aa64e489019202084e1ef8212920314545548869028215dc6838387182a11749a48df11202157a554cd2d0dce0c6c2c4828f1a360fb4331cda9273e30446d38e1f0cc61fb455487cf0e5505c68c381710abd34b69b08d2c9a7f4c146834d2d9a5a34c24edc5a313b534f65fc85a7131134e63638c15030134c61dc83cb178132961938aa298b32ff42cf8c1c936f303c5ec86d90dd21fb43dd8771194a4bcc44f8c59136d247e4348141123d34b616384c29a572674442838a9a07341c017845d1a05347e22e8d00955325842d18aa89a3b251c68d418186da26740c0888e9a370f2c9cd4b4787662d1a665c3b11995316678b8ca8936f0ecc61d492b97b224ac8b182c3136d24ae49582c318b1303e5fc859f181d24ae97a8d6a8cc71b6437487f30e1a1fb43e78e490bea46fc3e8866307ce24aa4d1cca70b4e268a68ccaa30b4e25824a4c3e5129130461dc8c109a2b1b1c28c8d138a2e06d2533c9df0b5234f252cc517133927364e68a670b4229625a7cb4f0b4a2d72688c3cb19b9016e6be8d8515ba016c62e4ced82822354299825b19d90d7e179835e9a1f058495b85190a5d33d644781b49767276c2d48d38968f33d465b496d92da169c5a34ac997da16a44c6436386c62eca559cab3159134369648d5a994b0ecc630ce9919a5315e36193251185268663089a0918b14d452588c487c325042d28bf5194a0f8462b4d0b87720f2c684cbbd0b4a2eea683ccff049e08fc6344d038a36226a680c6c706de226a67fd185071604f44474c69911e03241c34c618766275663085a318d1271e67f89d50b4a271a67fc5a70b5234c267ec9810b4e2ef267dc3b90796260267acabf1876016c6584cf386d631b438c4bafa30a0e1c0cb8bae919b0db44664c61930616844c5495792ae2f942d4898492af169c2d2898292ab255c2d3895492b7256c6308a6699df16846cf4af995f20bf217fc6cd0cd2460403740fd81fa0bfa676c2470d7527864f085a91a7d0ffe1ff85ea99d746e466dc43506da2672655c8bb175a473c01f4c8b8b760cd247bc6cf11ed31f608d83da94370f2c50d4be98b522fa24fec3b913f931ee4478c71933a) (q (ReplayFast.packedGroup 6 0x48340848c4d0b2a22941ac82291dee179400f805701c2119499084bf1ede3e9c7bc80211f361fc41498a4908d63e2a25fc71b149e12fc24c817320f613cc4fb82e31fb112c62f28400833b3d9c7b5846b1ec9022e15f916507da46141b6838b0e32266400186230c8216540b488a500ae013c3b586310c5e3f841fe83fb00f617942f0819d062e47040aa84b70962008404583a90526361c50f43a987523dda258c0e9045612c23b5c38b114a013c02b899922ca16548c2836d0d8a000c1fe83fb0bca1d2c31e87090ed612dc7bc8f9b04560a4c7b7476b8716229402b804f096e26648c2836d07f61d2c38d895481173cb47a18f671ed23c0c7b0808b1ed91ca625b89ba8e370a8414d90c689e705cc82d42bf857e0fea25fc479096305cc6b842bf857e459400184b1062e0ff403d81092382236c27b82f51c1d12c658691650b2a19041fe81090bca12c470782f506b22ebc33a83150d8a0e0c4728827096d12c635e86c1007e332c3848419208618f2202c8531d490ea67b9846b1ee90afe00186d10cae095c30d83fb161a0ff4084835901ba038410491650bca1bcc137cde1007d03a614d80a5814a11e423990e0814b0ea487240859e1a3c4c2358f0e806b3ddc7a28d851ef9000e00182b50716012445240038c92193c05281570d0602146238035030605cc001817f02d245942ca85e520a900d61f68085188e24b432481b30c9e02940ab8683051e1b441be929d230a45944cc838b119a1b042ca85df0de605a445283fb05b2179433a84ad094a12c401a82ad092e03a2042c6490c9e02940ab8683051e02140018c4702fe060c0b982c702d24a748b2838b0b2a22941fd8935006a0cf415690550ba2000c1f686d106fa07f437980e30cea12fc24b8ed120c2416c3f89076810b4594324864f014a055c3418595188e24d4496929d13320e2c4668169058e2b346bc83fb05b2007c027833d055a11941fe9343230a1b041c585d107da1b441be81fd0bc2067407186f318fe362404284bf0cea125c13780ed09e61e7415f872884df3dac1718f7c814b459475a80a501eb17941fe40e99f3603a43b583cf1e7e05bc1ca8f4881d31c6c3cd80f51af609bc0b780e91e5a0b8c798426f9ea63d54202826e814b3ad449a8d6f0f3e0fb4623892d1ade0b2c16c8d750c920a3c1be8d79003e05d4232816907f60ab4052876b079e0ff40ce8d871b1b05cc6c08d709b0f361c6c6846b21ae3cda6c6cd7107263e226c5c6751c1d225e44b8d70814b0fb43248eb51ade0b2c32789351af205d402a83fb055a0cf40b4801f08ca4d0c00d8019036a1b040278035188e24b416c8d75051e0df41fe8feb03fa17840ce80e31c1e31fc25f8675092e02940b98d7108f24242052c0850e36361c0528d899e063c143f88f0a9b0f41ec7a28f771b0b045c7c64d8188f211bc84340a581da029492082bf857e3dfa6bdcefd02de3c026bcd29d114935d63278d6b088a00bc0a38d6fa53a0e2a6b6c17d02e6400a6b5c05700b20e2a6b4c6c10f992eae0868baa9ac319d492284b69ab71724246846b0929355e8ae916702860e2a6aad28d126202ca6a3c52b174b10c45d245858b0a15cc6cb4d159a2a14b42978431027606060c081b49a77141c89a912e9a7349f4944838a9a6719bc8d74d2d81c234b21dbd0fd21d20eda696c0cf22fe3ada68dd0430e964614760838a80f70ff438083fb021201ea68cc6c5083913d636285ff09e9340e7228e750df904768d4811d013133d696a870099e3316c1618ada95bf0b0c56f4cef8b4e278a676c4e71aa133a63b091c3080133562268e9e999746141c38055042118e631c83a0995735ec9218d8093df109c28889ee991711bc8544c718c3a336c8c2409d80ae0274017814698c702d4628865c98b345fc8e14c579c8e1072628cef90a56076a626cef904ae1b6636c838a988f0d040f8915904920af445249df8b4e277a5dccbb91ac12fa6461888b1145275e40e843718ad15ee14a857b13ae2fa4699410182023e821a5c4ff069617aa4eeccef1a75275e2d489d7229627725f4ccf1229634ea080c81d086e19bc711922d00a2005c9ca80b3019e0404990918e969349cc27f857103c648ea4b8c9710b522d224becbe9193924164b885a716ad1dfe3dd87cf11324d4448245ab92fa356a20bc4ff082e49ca242c5ab0efe1212620c1850d460c4c76c4c3b8daa1b5c65d4c1b82ae2d12305c22f0c152fe61f78692885310a45fc4501a51a02cc28085ee982b0c748d04c119e2a096400b47978afa1e5a4d2c5a713492ffe2768f1897d316a44d24be5a7063672549c0cf03a90206546859f1525011e02380810605111e1b084468fcf1f9c6544bc98bea27ba0edc61104ae076c70e8e23087a223a5e3c66f12292ec62cf8b20974b06041c34b4ba2ea12da5a3cd39070d2bf62fc88a295d71174570c59d1135019e0c280670d452b2659d84e916950c06180921906051e361b587191c320f6c12d878c955b10d444749f5827e04e446148a19212228400648b193ea22c41198a8895372a6c0a34aaba68a2b82554cabf195e088c61d485198760b0c55f449b90a2126c34849e78cda0d1435a498997d226223d2c1ed0f49173612885cc8d6b0bf418186b52579274e708881d174a3e824dbc66d04920d1418191af007e32ac92d41db90f6) (ReplayFast.packedGroup 6 0x68c30d865d0cea0b1c68a41a38a5a1afc0bf4115822a244c52b411592262442089c6f10d91039e96092028087000c01a8591016a148c144813b02861b4407a80e702d20ecc123861b0af622b47078e17012e068c1fe8e5f04e612342e482b105de04541c2846918f6178490a804301da1c84089830d0432100c8fa43b38b224a7432e40e784761814128861b0cb6383c3119203091a172415880e70c661252144cb0d252d08ee32e82158552480a01ac3b3230a1b0401a819d8136383a03dc499143d00d600183b3230a0db41c58143016a266438c809718f61b0401a8cdb0862362a01ac3b3230a1b1c001852d00060ecc8c2836d0716050c05a89990e32025c63d82d90d8a1b04363816907da1b441be859b0dce1bcc30a807b051e19243278d5507f60ab433a84b7024e1c24245830b0b8a16140528d8d033a1fc401a8f8b08d63e22042cf21188e225a03dc3b3230a1b1c362800306da0e2c0a180b513321c6404b8c7b0b361b4436086f30c2a1b9c20181690a420fb41be8d2d00f619d405d86050c82119c14488ef006f02946c6819d010a0a4c10a803704761cfc3a0873b0eb60f3c1ca8d711e721284217407b8766461436386c500060db41c58143016a266438c809718f61b4436086f30c2a274c03d8709096e358494b407b8766000c4e98657230a0db44cc86c50c5201ec1db4c4782de2fbe78d8f368c2b141c67484a5099e1072278c15f00f10ece27883b30b36062c4ef44f187664a448b283b30c8a02d43258a3f08ca0ecc05a864b09e2000c17a86d117de055c2e284750d42311c325861497df192c17a86d11ab62fbc623c01d043e14a46274bef8c960bd430ac2610286148a278c6a907f50ece1d984f10c2a187e12886528c2b13c41d9865a8bcf0e740698c0489e3459494e84f08b0b1a0c23a8fab02e64252278c003016a1b44278824704b61614295861f086a22b48d4809718f5161627883b3000602d4696846719d2096c1238d2d0c3618541fd8b0d13ee31ec35d85e7083913c632b83b389e2000c07583b322ca0aa490182c71a2a27120c5c585031513c61fd83b322ca02d400189f709e2016432e8bed848e2f1e21a8c7a89e3000c05a89f70766459427881430cba091c35d918c93ef031c069835887670ecc1fd4297814a0a5c0748f831f0a11ac7c043b3816a166c324876a85eb01642958c4e816b000c05a90d505ea0ecc3a5d1650cb50ece628865685eb000c17a91850d82435405a874b01ca0ecc5e3474b80060bd486a80b513ee19c45e3874b07f52f1e8b2865c8e970bd48c2836d1332000c05a874b06720e2c0a186c521aa14ac5e380930e1231ec31e87718cc61dc25e3c2f521aa000c1c5852b13ee050c3399397230a0db44cc80b50e96141c0b4807b076e2f1c24c8a5a978f2f1c14982a11ef12f1e38d8f6e93ef46141b686c10d8e1c64368913113ee0bf476c88a707f127de8c2838b02861b1436090d5016a4e5c708875f0cb90bd617a8257000602d44d8d0d50cad0bd600189b105ea435412a8243012631ec20686bb0a5a0ece2c88c6285eb26c4001824304aa024c63d840d07f60d24586824304aa024c35d8533068e0bd412182550126095c05a86d102760e0c4ce83b3261e141c8af84830b361f3438f848d0b924d5c23584750d4126c64d883fa8b0b468c2c244f189e214c24d8c00306920bd412b80b50cba13dc3e6455da26a35446c1855d1ba918a631e874b07f504763148bec8007000c4d8811d13ee390c527d227071527de69c811c93bf0fec31d87aa80af015c22249b1800604744d89288925b11848d8917e823b0fec001834f06921a944969165023924b62cc864b1ad22eba353c4ff0d4e1bcc9a984f68bf7015410f86c908da17ec130418fa1be0e4c0c748cd919a0e541c89078919b38d486d47ab8d4a383a3cec6c125990ea66bf84231a9d029605283a88007000c4ef8d5e8f3712645f7478d8f5611122f3c4bd092115ee82183fa80071b44001857b056a46141c586c10d8a01244d7457b9a72000a279c02f003e051a045c8a50715000e00186e707ee1efc04580eb04a2385492482c7114a015c710866f07f626ec1fe87631aa60afe3f987770af5022e00187bf0dce196c2fc859907ee18ec626808b0f1a025c15f838b114a13cc00f80570f3a078c2f782050bce1e6c1fd479d8ed610043ce89128ed71dac1fe48a7819a229a15fc0030f7e186c37382be914f037410448538cde10cc71048278c76186c70747bf8dce194c075865c8f3f29ac2d3895e897f031474b4087899e1d82001c003097e1e7c4cc838b114a16641fb81690092021c32183fb067a3fac399d09302e63ea2043c79f07162294027804900ae007c4cc81690006166425f82c7230a1b1418d80790f3a07f41fd8653055a021c05f8709096e1dca043c0870e6618f23ced17f18b21e723cfd29d097d1e7623080be897f12fc3ce8dd907151e7621684be8f37229c1ac80e10f7d1dae084820901ba0d6225fc4bf000619748c286c11dee1dca279c38b114a313402b8bc717560fea25fc0030cba186c15fc599023b0fdc880408b8da20472010c59907ee18ea001c0031a72000c15f89990e32022c32b86550042130c34142a385460a8414d90c280430fb48c2836d1332000c14491650d821b1c1c587190da20df41fe83fb158a)))) (q (q (ReplayFast.packedGroup 6 0x134400182c708ba134c19e85070c86049421f831b0b3a310c075855d225d134e27a88a306de0db469544d1812e0fec268800305664614363836f15c1134604b83fb0566025c163800309ea228c1b7836d1a56007c68083fb067a06741c5852b055a1dc423c4097812e26ea0edcf6b05263dda04bc19d0cb60fec68d819d012e0e1c1c580030cba076c12d89f706530c9c46d810907f9025e1fd8003033a050c19480970706133e57e865c812f19748c2836d0006133c22e899d0c22025a267d1850d8a04ec0018d1b0a2a226c31e8c51062e27dc0d584c30d1112fe06380d10ccd12c61b4849f99960e7a249c3690da216743e94479919618f222ac877250d10be6b5830e86a70d4c1fe88770abd105e0d291d302b9100e6f48c430c750c56268850a85f3461c44d802f24710bde5ac802f0925074e18a8ec8835703840678358835318ac2a34035835200d42378479221d06a68858f8908e6441a0c9c2470bf20bd2000c19311da11bc0d4800103a606ac80942f5a30624e401942ef907a40c42379032857f20bc791423b893e3c1c81741d3a03a11bc80f40c588f2322a034c06909ce13b4530406994fe13a452e4053818a293a001c00300a612fc1c5400380a6000c09e922724fa24c48b340538006014c03482bf02d321a46a3857680d3000c705800300a616540a085771bda27fc98b838725ba1b04707806903fe0be406d406982820e1c3608e0f0aee35ac034840080a745940294115a11a396479d40f590d205045d2405381ea014c0018e0b022a05a430e843303a633fa0b4c0530cba000c08a865326c219741638d151c161efc007411580a6000c07a81150c32382c0c59100822b197448f843e81eb000c43083f701ea04544138998822b000c430823b233e158c31d80f51dee03d40018ef9043205a4430823b233e158c02982ef022a190c1fd82f50ec601e217ac6830e650bbe07a80031df2086444a801f02d2218411d919f0ac6014c05f870905de09443218e2107f6391473a82f706420ab437e88cd09320edc5f887d117e90bbe07a80031df2086444a823b017e21848cf8563003e05a4029865b0c5e02fc384919f07fa07fc05b849905de34ec6a842ef87720f3450f423b8006382c00188610ac618ec02985071dee03d20b3ce4b0a0e00bc9ba848b236a478a07ac0031c16000c07a886107ee18ec7078ebb00a61974329936102d2086418d8d0702ce02fc38484b7001606f403c41678ca617fc32e8ce90c2a133c26986c7101a461207ac00300a603d410191e9233e134491e850a81eb014c28386d1000621841fb863b0de619743299361253a014c329865d063602fc31982b9068219d202ccd2519ee13ac690405381ea0164029864b01ea000c02c8053057e21a40a08ded1a8e0e1c328879d25cd014e00185990b36014c4348d4680a7080c17f8ef300a637dc97340538282059c02982031bf21b046fb91af0476292a02cd16501ea000c17f82ef0282234402c852e85df000c17f80f507ee10fc31d88d281eb03d40018577057f382c2ca423b85ee4bb207ac0030aee382c1cc89de80b31afc28b805908aa110a01acf8b08d63e32001c003006a355c69c834d1b29039e6b58093081a31ea05ac1fd07f9010e8bf83fc806f07f42004035800602d40218999230a0e2c10c86c106da050c7078c7b006a10c466d86752522010c4cc838b000602d410c9185006a336c29591650d82383c0a1836d18f610c433a840b0d8a0bbc34c938c806b010c8c286c11c1e02d44cc821905ea03d415c86a5067a08ec01a84d90616470201ac035016a010c4cc821900060e2c0a1918506da31ec07a82f50572039c11d87090d82383c3528d550d8e14b42c8856108061b140b4852106fa18f4329860513a61c241f693570dfa00dc15f8a66806f00dc14a423b81ce03d417a804305720cf401a8003230a1b0470786a5016a0e2c0a18d550d8e14b42c88561133208641b68c7b0d8a05a420e8d61024a190c72286fd096e105c3cd83b90475105e25b83cf057f14e415f86e8879f12dc0c7c1a3076e0e540c743b7896e12645f940f587f6010c8c286c11c1e1a9405a8035008626641fe820506b2038400191850d8e14b41c585910cba274c2488605062e0c143608ac505ea03d40b4829986fa0a647b78f9b1e7e3de40228293072a1c0a14cc71b00f60ee414c42f58086266405082ef9a360fea073c003006a010c8c286c701ea14b2021c0432522039a14cc17303470a646a040e7816a039c10c8043000600d40d1805905ea2fb402c92e7189e140417742f58a560bd45e98386834700d4073857b0086000c36881a30a5a1afc361851722ca46bc71886990cb21f8431e892d0bdd068e0218035016a000c29180e70da2164408a828903460fea1d9c395070b35c46c08bee8347068c1c28a3f1c6212342e4872308d61c7a1c2c98f092613dc35291ae85df19ac20b40e786d2010c073863f04e72a9c1ce40e780864a44073423b8932353a0d1c6a70961010e05a80030086016411d821917da02d411d82190006010c02c81a304e608fc68a8c7b0cea1034357427380b2068c368915e8477010c30e8003008602d402c81a322ca08ea073c0b501cd068e29591a9070e0864360888f1a8e383c21a86748087000c05a8043034508661ef8096834714b48b286bf1c1e) (q (ReplayFast.packedGroup 6 0x1cc3608387028201ec09e91850de21afc04a86510f1a28fc1fe81bd007e48b417b40958006010c03986c1070e461437886bf07fa07e420b81bd007e0fec0b882f70566049425e407b8b3a100a039c0430006025445d807b13fe095c03986711df2184435c8cff08161f34570407b812a010c00186d1042246948b291470a0e10fc12d8091011a024c06380d101a6035416383df0caa217c1428289023a0bec03d919d070606a208ec0030422010c04a86d1228e141c8d2843f04b6217c14482c7018e034406a80d3050a02341f6837d0bc60472144c093011a126446f411d887e047212dc043000608448d280950da2451c21f82131bd600c4017801f0cae232c22e8629148a13641fe81f9043322ac1fd421399fe090c12a8c68842302546f5865c838f13b45f84095812a010c77b89ff1a4d064e0178aea83233b1425b867482a31b4432e86531272341a04ac3fb0f56086404a90430086000c3688151070e04dc09e82b304c2088432e91650a8e195c23c88db03fe0ff20a8c0952086000c362836d07060acc130812511ca01440e3825b096e054418d91650a9e1264109415183220acc092838311ca0db41308051096e410c36281c7089208bc19080030cba45942b0854f02a2064c3c9877b0f761f8c3078211235a312212dc09520861b141c182b306da09840289187038d084e52483b517a1074e60e8c731b8a2bc47538dca832711fc240807100d105460a889531ace108c6a24151865605440c941c78086195c31e88db03fe071a0c8c043028215dc98b83871ad603d41b7835f01b50256368897f00864614363838b027a086400186d1012a074c1948656812b010c8c282191bda1c6467f83210322021c2178413042602545f2892b17b24bcc1748753270d084e25b8d26842312dc24c8d44832710942138d288323010c8c28003043237b438c8cff07160d3419e86c50d8e0ff40fc81a501c6157c26b841d083e063e5f2892b1d7e4bca04bcdc718ea2bcc4608dce8087000c021858f012e1b048c28191031e38240c9418f8322025c3609185070e015402180030b1e0a241fd82132492091c4fb818f24161afc1fe82110e15084e159865c8327095c86a865c8323025c36083870d7e010c001803f230e0ff4084c1a50e15025e1fd8003012e0da44cc804307fa07f4084817f11c23aec12b867e82130da40ba91a913321b4404c89af1996009c1d082a51d0617e44da82130b6e22aa04bc3fb0086025c001834f069208641fe81fd109616dc19a8e31082e163c5d786c70e16117c32c40859b1a021204bc0430006163c04b835302120fea0c7cbc711c1042610c818f03220e1c04b80430006410c2c783fd02120d6418b865d04b60c9c32d41918006010c1c38935067a025c1b788850d8e0ff40fe80e3082e1164385418f831e025c02a83830432010c00181910326163c32d418f8566025e0c780e50086000c04b81918b1e19720c7c3fb07164b5c8c286d1012e1b1c0e980430006163c1fe810906b20c1418b865d1dee2eac30291850086000c1c583fd0d8e06943859187043210bc2c78298812f0fec1a0833d07164b5c8c2836d008624d4163836f0d8e000c2c7894707fa06940fe870b01c6117c0c88e2f08b210bc5118c81051a34ac9438561096e0c841e789e10fa2271a021c003012e1b04021818f0dd6127a0c7c043012e063c86a828987f64a44137c6c1230a0e7414889fa831f025c3609185070e063c32e8257051234b4674819d8de209ba0c7c0970d824a748c24043812e1b041c3918500aa000c27b818f0dd6010c3a68146831f025c360918507f62c341c38003031e4a4475186f10d7e00fc17b82f9230e167429584bd09f606741fd418f812e1b048c2818f06a7092414bc2570cb9063e04b8ea30d820e1c8c280550d7e000c14b823f063600fc17b82f9230e16742958c7b031e356a04bc09700060c2e37589c8852f1dac1fd421386d22eba0c9c6d10325076e31982b8833b0cfc1a483531095025e04b89c8824b06ac3b040eb94d6167c5404097812e234c07581250cb5063e2458ce8824b234c00181250cba242c1c18afc824b274c32e40eb812e234c075861f13a6194a075c0eb22ed025e00186d1012e26648d4817506d2049437589af19960e843168aa6824b000c04b836902ea46a40ce86d1031e105409281db042632042ce89af199645ba109c003033a025c8d48175031e04940ed83690da226bc665863883b70da4451813b08fa1972092c36900061b4420a8175235226649248e09047e04947668c810276147429e859d0ab1063e0ce81db0cb6076c001809702ea46a40ce818f06d2133a0edc097249206740928652831f051c0138492824b49244cc822f0006084c47580eb1296250c49e913524cd025e04b80030dd626ea08ec6e70a0e04940c78071076a362408e8f891ee61fc47b2418f83b60a8414d90c4824b1b9c283822b00d2442c86887f121c50476250811c80f702941c28297072a01ea05cc1a10abd025e4dd83fb012e0acc001851509a213ac71783fb012e0d041a680b9067a0b1c190819d0a0e0e2c8c28143085e223c15681250a5a11642b0854f061623bc0c78d530fe61c3437d85b90d2d13ae4dd809707f613440ce80030a2a0b1c15986530716461463881430d8a223c269c2f71489134604b83fb033a) (ReplayFast.packedGroup 6 0x456c92982b90453093c4d741a5800e19242c785e50006069446c84670f0600d41c2839312ad0646001800111b2047400385990322094435c88a5003e190c23181088323001c000811d251a17940018063032234c4568809d03b712dc8c380348323001c000811d0bca000c46c928d034a10fc0c84001800e076c1c3836f0002163c0b0872e8003076c1c3836f071608fc12780330d8a1b043638251023a000c368859900c61cbc2a7815d000210fc3fe90e9101900066f8854f02ba107406580b300021bcc25282f683b7001c0ed858f256e04741398003042313bc2d381df928234145d041db823a000c69e81df0762169c65441d79a621dca0c4c273030334f41f083e71335047600186d1023a47cc12481f1136e1b1c360836d028626740c082b10a5a035c18783311a1e4594031865303ae09ec46c8471008622dc156818915a21624466898883af04740c081f123e61b1c0a1852d061e0cc41144181823a07c48f986c10006001c2c585910a564adc0c088d90bca3aec0eb81919a6212440924181800616440f8858b03b5047608e8831023a000c09d8143042214b40c08ceb088610340c8803f034a0b1c3e686510ce90b1e6988ad102ef05dc152d07902e63e3a0c4c29902ef05dc0c48f328533445c7c784732221064608e81910453343c03c42118d8e344a0c8c11d000e01e44d081a0830310c40c0411d800e000c2b0858b0b2204741c583870a4608bc128824f06de223c20f8d470816018c0b0872f0bca064456880f98e0a03e46b68f328323176c92c8bb2823b001c2c8858b000614ac95b81910bca4a346988ad11a62018c01a8709076e12dc08e414f80c60ae432987250c6600d44548d8d029d07e600181db9a624adc568827282e305c42f5935718ad05c60d981708323001c2c592b70b22000c1398d3125c902ee0a7817305c9001e0018007018e0f7c039885f041609cc44488b8810f217c39740078176001c8f9836b129226ea003c0bb23e61b0412486c706d6096c137836d03e2000c105899d000e0ac48b286531a3e0842003c0bb03e247cc1b6899d0d820924363836b04b609bc001836f0416314429581910b1a0584152808703e2314429581910b1a47cc1b5800304160dbc0b082a5010a1b04003864908ce3aec5494087a3e61b0412486c706d6096c13786c50a0e021c33982990d69001e105827309de021420980070932068e2d18d36832347cc36286c10d8e000c105859b00c6194c75d845d0a0e0a4404241798596000c66592b703420e0c68080cb02f102ee05d89c882f303740fc81db035102ee05d80031a6219448bb41058dd6271205dc0bb06d63864679813b01ba067a05dc0bb056a041205dc105047e093c63d802f0d76000c10580bb02f214c4205872f113605820bcc23f049e1aec001820b070601e401786d102c2057406f8e4b239a067420a8330817704140018251047e093c05d820b04e613bc2d186b3273502ee63d802f0da205840ae858d0176037c72591cd1c4e0e0c0ce81910de504160018d3104161b441c5918510f6050c36386c106da34ac11481790562068c039810521fa0b1c8b28652858f4a4c001864903d6062c54e8ce7158d068e0d1807885631b1c66d852c83474adc0d0833101ba032c22e81a882f3461443d81a300e6032c0ae92930d821b4436382290006041410590fd02f2082c45482e502de1fbc85882df215d07ae157832683470e2c29591850d8e0db443d8d2b0d8a050c00181eb1c22393432785070b360a440318d310416021420983b703460e4c13942918a9e134a0f5c38b000634c414881eb054b082c138827283d7000c698838b230a0a44295836d041607ac15c82990ca60a342c680cd01c2143423380848533461436286c10d8e1b440ed841d010a0bac28341eb800634c436382910a561b141058087010a07ac329858d08ce03845f140878a0e021c03d876083d714ac105808508ba07aa148c52b256e06842c6854f1c96018c9728034850b1194640928684e709cc0c1816f1e6509ce82381731e9d09be124864713cd096e3688073252604140668042842300bc0b0889083f30374065835a835f37c41ed40bb98f6260c05d8387005e1aec0ae8df1128a0374065835b035e0c3c2a78530835f082c95681af03d33a340efccfb13260ec44d541af89de06bc9cd4001800213bc01a41a986b64db20bfc15d0b96283a0bcd0b902de41f20bacf8702e641c20b8d3530839049624c8d40823b068c24c81531a69025616181e880f7122c20e4073a2ba459c024838a80873b6417d40038086000c0bc80530801010e001838b244e10040018ab50715000e0218e0b00e6266404a83fb0566000c1a4826e800701cc4cc800300864a8404a807b23520fec09b836902ea04743208272823b0acc32b811d05ba090c179812522f2425a092c2b108ba4ccc24a86bd0dde14dc2468a4503be059c2e4411d835628fc49b4095808601cc950809511a6349a04ac0731332010c950836902ea1b4404a82570ff2047404989d91a4d047603983690006010c3688999012a095c704821317f6195a04ac17f00e7010c7058043000601cc3608387230a050403d811d0c96095c04a411d8006010c03986c1070e050403d91851d4604748f982130af626c435e86ed0d7e117431e92d124fe02e208ec0030086))) (q (ReplayFast.packedGroup 6 0x16e0018651034901062f98625029a182201cc191000200c40bf81670392063c0c980f5086607340bf81910002064c06f80f5031e00e42ca8399223900e600f84330da2103401f87f90a6e102c018816703920a3c87791152226010415982b5070643fc7c8902b007203c40c6841f0062059c21981c921de0104117860f0f761f6c15a8f910816444c02d84730d22025a020c40d007e125c0d3837d051e433c10b8e0f096612b47fb911901da010405182e30471016e001803102ce0724877801f08661b44206803f0ff20d8420f809503ae08bc1548cab00b640b486f8851072e32920ebc40d007e433c70784b3095a3fdc88c82e309da2b620e9cd7f15be317a0e6c1d30b3e316c6b98e3b15b5064e000817f032215dc0c7803102ce072449590ee812b35f462e8add0bea02520c7c001006206440b380031a622b443278193083e03d40c74193800600040c88d3115a209c432783e50062059c2bb81df084e063a0b3c249125d025e2cf809681bf0004001817f1a62192456880df081611742bb819281bf000c000817f032234c43248ad100c6037c07a840f02ce064e2b185932239059e324819281bf19242ff857702ce291406f4167803e00bc0158167006a0abc23c41918002064420581cc833f077c0c48569033d06460ed803f02fe0004368819103ce193c0eb843f028207c49b341ef8d8e34620f3c0031a622b4432985cd0b3a310c88e41918c9217fc0c88643087e079c1548dec83d346d474241e7803e00bc015847883b710340ebc001039b15dc693419d83be169464e8c5307c6350a0c8c5070aee000c031863d055e167405f417f800600040bf819d007e06449828d07081615dc46980031a621a0c22e864915a2037a0c8c001000634fc000817f033a102c2bb81910ca200c47f08bad000634c456880311fc2102c00f84dd00de018c045910921d6037c22e90830d1a1f9405b831722163fd487d849d05c22b520c8c191000205fc2058577000634c43418ad108ba037a0cec0930826341a0bfc17f033a00fc46981910006067401f817f1c1e34c434190fd21d22b440e684b30002000c982820f1a0e070c01791b4839b00042bb8003260a083c683802f0bfe29140ae85970ac641e40b790b6833b05fc0ce86510002024c68380031a6210340dac577001d067600080030126341c698802f0d0643f487481b50c92000c568819d1c1d06d68da84ab1d09067636081f7056a46120bfc17f0ca206720cfc3e503be2acc0c485110be6297c292419d82fe0646324868282ff05fc8f9824906da067c5d68e7313cd05fe000817f030200fc0cf80030b7a1b4434e864d188610fc03180bf033a01cc1c59185019a032c09b86c705a605740c841a1862e0d6a0cfc003000205fc2de8c430a0e018c0cf90fd00e5067e00181a5053105fe0018001260a341c0bf82491bda16720bfc003005e00042ce859b028215dc3a8934911c6157c26f81e702fd06260c488fc833b018c15a80be8323064434e85068323000c05f929300a60adc15782b519ce233454e8a9e831307341f38ba91879060626c849082f30ecc0524155a7320bf206fc5930ac617142ea911a8117022c06f8d7680b732ac75287b90f761dbc3b687db00b62aa42ec8aaa829f33bc6b14125934a32a208ec683159a433c87782e31fed041e88690ed0752022c67880df8846109c6a6408b884a109c6974059a26a016203ac53d02c1010e0f781ed19ad001e06e80cb03510006003800100a601cc08385ef000201cc03a8043056a022a021c00100e6041c00380530b160ffa000c00106d6386438c824f008631f40a34087883a232c32940438002386409d836b23e6067c06e8cf28003001c00180010032009c06380d101aa081c0438147008616442c785cf0bd1010e000800301a2031c103885f00f2000400c8027000603440638207010e051c003858b03f1000600180070da20474000812523e609240f8826f06de22948b2804f01be069436086c700f20a9446c82ab07ee115402140df914a013c27986d903b606844a280cb01be17b4044922d0a1504960009165000604941c58387049e223c36080010da2053c3fe800b07163b0c6f881db1a622b440f4414f84a2002c1b781611a3e194a092c001023a000c27981250c9e09448c2864d0d8e190c0bc82851a621a0c1988ad107ee4472092c11d09e6000402b9165000604742798001024a053c46c81db041a425c0aa83f71a622b4415241558da206020a7c125023a13cc003814f09fa425c0aa4181a50e45bc8c181b482ab1b443f0414f800204740bc8078824b000c031811d09e6000405f812511b2076c839800311b24a340ce82ab0da2194c8ad862b0452053a092c0010bde001a000c11d0006001c00091f3049207c436088a50db2007c09285e51d7634c43b9858f0c9211943c18181006904960f891f30d82000c00381250b1e4adc75d8188824b47cc36080031d76075a000c11d0006001c00088d90bca06441c58387047e0944127836f0066076c092858f0c92119c0aa821101f104960ed92a90d8e1b4436086f30d8a179446c859900c61c2c187812483b7078420b4125824a076c0d2cd3115a1049676186751a620a4476b81248323000408e81910c9e027416580030556001c324828d0c9e179446c928d033a1b440d287fd096e) (q (ReplayFast.packedGroup 6 0x1a6a01ec0c701a60d6c01e419f8c1a399c2f98ddc833b3054146419987622aba0cac3b11325064e0f991a0807b034c06a881f11ae216c4a586870079043e087924901e106462088fa482cf00640b3418f84ee0e720c6c215230906260b1867a814f0d44053417f8c0646220bac37907b5059e01584452199043e0788369254603c41b4816702fe043c4cc823f02ea00ac0498603007e228a0bad1a9047e04ec1b486d102ea039c01f87c882eb14540ba417f821e0cec0bb824f047e043c07881672542158435d91a9133a035c0bdc589052905d62b0852c82cf000c08783cb0c01043e07883692546000c0878177045e0f2c6688cc70da605d2087c0f10dda043c950836900061b440bb822f047e093c0bd86bb0d9217c40b38d1d02a105ee01586031146248449185f302a318243ba87f302a21ba20bbc99901e1043e07883692546043a0bac6e91c921fb43dd8e331a21043e0788369230a08bc001810f02cf0f2c663410f82ce1b543fa810e82cf1ba472487ed0f7638cc6d94121824235720a8c3cb187504762f98626821335942d389e4820f2aa465840f98d22138c3bf40f592ca169c56b40f1800634c2076d3851b45037e0fa81ed13d9029e8418504813b162447d409787b6025c0ec4043808626aa04bc0dd05aa0f6204ac8450d25015e29580568113022478e8183203502260be817b1e9d015e279805680eb158453a818a80e7078c10385ee80b7164404e4053887a2ab201cc3b117e5002663c82c315ed001e91b84ba80031b440008039000e00247158cf30da20dac38c83db14da038424880cd1c3206ec3778e31036e06bc98b80031a6210fc03986510fc20aa41db85ef0bd615842cc854b014e05e46914009800200e43688007011200243fe8e9d0d8200fc6838651070e10340a08599169100c602d8c548013000c0008007001209441248e17011201d43288d3115a2014c0a085770e0e00c2044c003000200e436880071a62163c56880890cd61ff474e84ff007e07dc683848b25263782044c0030072163c0008d311cd62b4a031c0df01b5014e21f80630b320fdc08340098002001c8c286c11bda194400186d11a621ff456940078012001c1b58719047e386400081af000600e497e825123e61bbc36883db19e6066406680e100e6194c2c787cd08ce173c33a85eb037212b413987370d06014c64683ef02e9014e029818303f5014e85d90bf08de3d72003c0010072001c683919d025a00a400c808d113a3a8c42f886901aa031c0018d310012118c03980950c9e163c3e6844500a6025c0b38089006a0a2204bc6750b5e17940bb409590be1a0c56880f080a7025422380f8800f00e4076858f0c9e00bc001800900020584003838701b61b1c1b09293098a03e4018c70507e1001e0018039000203b42c780530012193c003812d02824614117809503ee1b4420a8001007203b400380030b1e014c004864f23e604b40a09185045e02540fb87cd0cea0acc01882d90d060aa418f802f02c200ac13981770bc2179442e848b09c1001e01c800101da163c0298141005e058432780310012000c1b0838322ca03d40b381c9000e46d48ca81a901c2119c07c868304e606f42f28097023903e60ef83e515660624427827081eb00e407680010b1e014c0a0802f02c2000c004819d0d0603c683e81731f2103b60048001000634c432985cd04a2214c569405380e6014c85083fe812b077c1f28271084e067a043c1a103520c7415c400980020024324808706d64c5c38c8e1923e64adc97e8cf3019a16648ae8078810f00040438387028200248f99185237201d40018649056a166416340878012000400186430c92018c0438d070032031c06980d510d201cc2308599088a02fc28587351a621a2404a40878c92000c0048001010e102c317857707ee16646988ad12239021e00486490c861b14043838b056a20348748003000234c456881f106de058400f80630d821b448da80db2676065407c40df816e02e606591b4810f0dbc004816100061924362800102821664043863d055e0b1a043c649001200040a0859906de05840018d3121fa2b4403981768013000436880090dde0f7c1b587191c32341c1278137127100260008009070e04dc8c2824f047e46e48f980390b1e000c15a80870056023406980d5113a02e43178d31012902e62c781090d861a24406408782a234c456881f68013021c00180390b1e190c0008e6b0012341c07880190f6a34c404a890f0e6a2c02004c087000600e42c7864300c60004735836d0d8a1b1c015801f08ba347c0f5880d0716042405c892f1a622b441398d3115a237c40e18009148a12bc04b4009881a002401a40b98b1e018c21f80df0bbe4b8405c40878c8600e4000862f01e2007c015858f06de1b043638e6b01da03d4385855f0b76383c8da81c3096612ac04340f586de43a40ae40f186da1b1c6838019011a217c385889c81db10fc0c081ee81bf00d46858ad08073000401c80a386d647cc03540958122250c42d88bf15a238ea01cc001000600e469f405b99462fcc56a8f171a9d00e601c800300021944698805b012a03d40074095807200040018d310ca206d202dc0010072000c0bf805b0c9a194403186d1012a1034205843f007e37b43f082b5012f444c88c84731f21025669885771a91) (ReplayFast.packedGroup 6 0x65c06d805101860e9206fc1210116014c03184c307161d3c05983690dda1b4499c866f01be00bc0949145038a3b2c3d393210c3a12d206fc66f13fe0da436880df1072048c72582c10969018e05986ff00c6000414b819e80f3057c71480788147022c059812106d21bb400d81370a3a05fc1c5406381160da4090806300a6349a031c001028237e44ff819700c5014e045812106d2028c76a89470336014a051c00101e61b4405186ed1dda1972051c0f301660c4404591e702c6048400080a3033e065c8da826d232a098401480e281471b448c086ed0002266451f8197014619d4168851f10b209b40cc40f38da2460430d819e8167022c1b48001016638e4744839c8167067c0b48121027a03cc059808b06d21bb40008ebb135903ce5eb80b38116067c07980b28343167c41b40f3800219f46029202816704840b481410166349a06fd1b525ed02ce059819f011604841b486ed0da2460433a87b301be04dc4a3805281bf1bb40e28859005e04a406f40b3833e022c0908369000205a409b85e7048e095c1b486ed00021b4455c85fb073a030401280f280c702cc06d805100c5063609e89ac814700040cb814101b62164051417fa67206620b8d04506aa0892091c617032104860bf808b024206341b486ed0da2468438084190aa218da090c17f01160da43768001031a05c40cf821b180a034c0ce812102d213cc091419d86d22c6455c4171831a05fc04583690dda228c28a822702e246820cac2c3020905fe045836902fe127a0c6d203011505fe36886ed01160da40b481950aa606340a1813b033e090c63d80d102fd06560b4808b06d200040cf839d073e301406e8024831b05a40a1808b06d200040c689ad033d063604584d5031a082c0ce816902760da437686d1032a154c0cf8839073a034415384f0832b05a409d808b06d21bb400086d1032a1b2428b819f0bce20e20cfc99901150656045819502d106760c6859a8333000436887d6832b0004585418d82d204ec045816302ff057c20c417981ba24320b8c0010da218dc8224169a352022a0aec6ed119104860008bae821f28b41e58a62820b240c75240df843e2bfa059c26d2675022e001808a81474cec9a4805111a9016e02d8a708117000451683cd0002286a043ca650b3e29c2026c04d230a090c63d40858b0e15d4537405b8b42296a02bc9590b4e299201cca810b46257a00fc9db1b3900260a188f68003000432481710006043c0458cce800300e402b858f00b6028c0b8803900b6000c00480570b1e4c14683801f005e194432780010dda45940ab8e0f0e02170c2a68e47121a0334107916122ce02140f4405b8072015c2c7830a80af015c1b58719254a015c38c836b23e600049bb8c6c80af05c400480570072193c00086ed22ca340c0ab81691c1e1c0402d813d026e0c642ca837b0bbe21648ca81c322ce0216259808480b700e4000800900ae45940b4838706de16541bd88590381015e0b8803922ca015c2ca803900021c0402b91650dda193c00486d10bbe021c02d8a9b09e6013c5a54087800206d401c4057807200048b286510dda193c00486d11d623aec08280df0276050c02b8529010e0e0c23689cb234206dc0598e9b096d021e00080390006459408280df028600243768ebb1d6219448c2836d010d0416162870081bf2d1c004409f8ad612e204bc15b0b95022e1d88c18808314441b38cd4807300e4020404982320e7a01cc0390e9e002201cc65317ae0026004836b0e3200e495280008073012401c80091c3204dc38c8251045e0dac8f983df1a0e4c5c368922524e219440ae82b50dde10541f9843f02ae10a45dc81211a1a05e471984e30d29012601c8009262e0692004c009008305c40004031854e0e72004c6ed0012382412491f300821b1c1b6825b033a0ae419b890c80131bb436880490012043c6a4808b0062093c1288039028215dc0d080632691022e0048039021e166c2de8d488063002408780391bda3522004c1710072043c001809704a2093c04f8141128e385c117843f07ee022c2cc90f303a600240cf87b90ede1694018409f870e4cec1b78858812f043c01c8ded15a50106704826e807300e470c8719047e0dac8f98096807b11340204039807200f410a80008117022c135403d807226640004039807a26ec01e8039021e041201ec947007100260048dd6807300e41b48afb007a1944486403d821e00f49744053873e3f543804039807a272401c92b7000600f4105814300a6193c32891651a06141c0ab852b036e459c0424053821e271201cc1f1007a1bb436880390093193c9b5403983e2000c105810f12fa06640ca80df0072027c1c58ec31c2e3f941d88c3105862ed201ec6ed0da200f4029804906d20e7413b82a902fe0e22024c18d22ca00f40ab8053087e340c37686d106320dec0d781bb1536012404241bb831a06d68b2837b063206d20bfc4f302fd06360878ad300a7014c0b8c3690319014e001810f1d6225f46a085a9032900f601e810f0c9e2b4a01ec6ed01ca1934327810f007a04ec0a18929118646e43638cdb0562223c1bd8170807b0944327810f00060e2443c86c700a614bc1bd803c810f06dc8b38087234106de06580cf0b8d06d61c582b50e5d06be2ef8700835335042d489e2834b043c56941a18a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x37ac000815103c7086c0e64151841a19cc00086e70d9e3f6c0e6858302a2191c1a284511fe22b8c05c86d50fe61ddc0f1830325260ae413483d7108d07e64458b1883c700041178e49108d077e4458ff282a30004373820d0ce63f6c0e685830f4205445718e1f0fe619944234151800203cc10681cd0dce1814329906903be054436785150dda31020efc6050dce194c83486ed04fa03cc1068001039a14ec28a86cf0496077c0f184311056231a0f1cf41027207e20efc6e702a3168c345410d8b422d4a079c0f3021a2f34086821501e618140a882070dce05442cc80011fb6162429d810d042a03cc30286530f42077c190833703c61f4457141e382c621020efc00116721b9c7ed8185045e49743698ae320d2078a0a8c0010dce3f6c2c482150ce648d45718e1f0fda054432383451fe2485c423415180021b9c7ed8589042a19cc91a8ae31c3e1fcc38687ed03be1e82086c6e70c0a07ec1a08151021907ee8d180f3042a07ec373859b0c7600040e684a70437167c59c421581e608545e680010dce2d4c10d85a51671086e00086e71fb610942c4821b0c8e13247f888f315c5086e00086e71fb610943d084e9042f0f244234215841a435410683410dce1814108c1510ca50836373800116a616840e64207868a24fa0fdc2b7056a06120fcc23d04960acc45088151fc20b6c37e80cd22c107d659985a51669054613e83f924ae2b0c73440f39bd603ca086d0d50ca503ce00086e71fb614ec2c480f30c8e063c3d0810d0ce607e40a881f50fda1fcc38681df81f2211a0a8c67320d20c440b191e710460d0c72780e281e700043738fdb0b12181432980f31fe20d142f9815103f207ec5718e1f1ffa1fb43f985ad0f761ddc93992770c4e166413483a31b3645cc906853303be0ae20fdc66d0dce14ec33e8a310696058c4388847013e22344c741f9800207ca0a8c0011fe217cc3738fdb0b1206bc117815083eb308489e41f3a7360efc96c41f18b3e2d7a0f7c3c5120907a60488714839b0f2c0e6418f86e6063a0e1c0b11c6e07a40e141ed81ae224a0f5d37f16e5078e40a81e3030907a608d8da483cf175c3fb41e3843a208a078c0f107720f1458341e19c3e1fcc38687ed0f9e1b4c72487d1270e1a4414e884483bf107c30541db94e2168c4ac41d995ca168c4b241d786ca0d8a0eac4e324cd013e027830083a70f2c1e68a34839b0f1459341bd87962aea0ddc5a90d1506de2f9878b0f22476471941b5878a2e220d1c5f325e104861e68575141102ce05989990349008e38081a30dda09e40908022834709f492b8ac31fa902ce059800301bd02ce00080b28337000469c40d78a2e035a0ccc0550579064615486ac82ef22d4908406580ca018c0bb86e70c860eea032c06302ee1b9c1dd8b531fe21b54326903d0f421624032417b893617dc86c86250812121203cc07916fd043637380678d1616a45a9404f809e019a07bc1a3137903ce36b86d5148630ea045c6c313ea14ca03ad0190c6a0e72031c08b0dce018c2b080f30dda03dc0868c4311e2468c03a8e13027203fa086d24d05fe0432079c6e707f603dc03780f300c615841fd80f70dce01bc086808b00d615e461788f1234601d4709843d086a04e44458893118606448aa82ad0cb504368cf810d23d103fe21e843517d103de0bd80638dce0fec0d780630dda46840cc80f705fe219407f40f787f6018c8d08199062e1b9c07b8671069224547f5844107ba44c4046866283330c5c1a786431fd503de03183fb01ee03fe4fb84c281ef18fc0cd4063835e0fec373806f00c603ce1a08671122a0d1c0da40638dce06bc0dd81b707f6022c0bb806b00c6190c05c87ed0f9e47744ee8d4b0bee21b407940b7803604fc06d406380d601bc4fb81ab0922018c07f8a4b016e007409f8f570331018e0378b9d00d6018c0f280f7073d018e0378b9d035627dc0358579038607140ff803f027e04e41ac92ff11860c5c6cd83a3037a4c2c296854f0c7a018a0dec65b032226e20ddce0b035d06de37381af00de0fec1908e0b04a61f4454241b59dd619c436688811c7d06be0bb81a5878a25c2086c10d0629067e0f083a28337468418b869f1fd50666462813f116506461b9822c82ff0dcc143416d8a2a384c4d9816c82eb3aa42aa85150b1605b608590c9028905a61b88e390e8605d20aed019073904863628afb121902e670f91ab145d022e0bb80b901160f14090408b817205dc04541418b3e281a094ca270247168450f40b98172382c6984121960a168458440f38bba2b9202fc05f13ea3c5206fc3cd13f902e60bb80b393120eb44b8408b875a4c3203cce8904fe23d2033c15503aa033416d40638c4219a432d40538dce014c00083cb079a291a029c6d10dda022c1b481210166014c03183df1daa38e40cd806b02da0b3c46582f51069018e029808b02421b440318067260a1aac26a40678242018c3a780b301161bb400084c300f202c40b481370146019c0c286a303860c4c05c835c814704dc1b486d1048603243e482c113b101e6031874f01161bb400080790146067c55c865c80f3014c09080630e9e022c26180b306d21bb400086d101be04dc0a0813d053e165c0ae819106aa45c4160819f04c20e7433782a7096a392c03c40df8116130c090805306d200041c588e901be) (ReplayFast.packedGroup 6 0x1454700898303be004a10ec59b031e04fa0fac02125d1038e0af85cf1d224a1407141e19cd20e7a0c4ce0b02e905e611b803c820f08b41378189045a05e4758860502ae19248b28561106a1bb432886cb000207d40f0824b1d7a08748a381070f8e25cc65c41078f761f3c44f810684970ef45bc8421228e092c4b98b6484971f1c3c887bb0fba227c9a28a8c83eb0a24139827083c300041354179845a0624328864902f2101a0c4c22d04da45942c880f98ca2192434191650ac21b2c00080f902cb1b0407782af073903e60b281e103ea08740c480f9194e321c4d185a5113e326c3dc914703721db45608223187903e62fa80f90b4a169c0a68251133e2c748a381b902662af43588c3881f31b6c2fa8b2104aa49940d1803d19321f1c3c882370fba03e455f418984b6094c65d8b2b084e04cc44f8511031108766588cdd197a32445bc8427026609fa0fac291051209c4649814d19c9078665b824f050a2cc20b2c3bd16f20a3414a81e116aa2cdc5b58165113d078636e824b03c209540fa85a712d6451c0dc8a8b16260f8c10e424b84b62cfc5a784270b4e092c4bb83e303722c5a14ac291051209c40a68b40851b2d8c146824f029a2dc207cc67301f10a465b683bd197d09be2c780010dd609ba146cc97077a2d12144ccb3077a2d7a142c3bd0266325c661842704ff144413dc18910ad09ce2f98b7b077a04cc6498cbf084e1444303852484e3337c1de8b9284df02dc1de81ea84db08b4011c6490ca2000413587b72712008c66283bd16ce07845c24023a712008c1de8cb925de3332011c75900462dea135ccc9077a2dda12dccaf077a2d7212ac813190909461288b3284a72cfc1de8c8e84a30ef4641424f972e0ef4671414d8dc2227c0a6914a8497159c37c4195846e0652124c42509961cc211fcb6f077a330211ecce1077a2e5209fc0d7112610e409f853484731c3c66b422d804200045be802125d508a63ab8cb483db0dd408c81ec82cb1ee43dd91410fb605920c4c1890f8108765739344840f08dc4d341e183461ddc3c888030fba05920b6c16d236d06be2d883d2835b138c9ce41898f0a14920b6d33d12e505965fc8e7882b313b493341218cd6140c07184770e91016602c8dd519da3492011c4ed26310086302802100460064014812104c2266404f80228243008c000809f878a21ca011c1ad0006008c0f781ad1c16081a011c1ad040e008430286cf00461584705815904be06bc06b81210a2a1554754871702da14044458145023248e4388855b0742027c378837682430f140904159840e06b40118e0b02b20f142ba8b64804708741e28021152206b410386cf00460f14705815902ca44f43f687cf07da25c45bc818916f613fc335877e83131cac0f04023928e46849be8163126a062401180e2840f06b40018206844f0f140f54207835a130c1034225878a4b62103c207078a161c9944207840e08761e2821c843f0f34506421d879a282a10dcb771cc22dea103c165078a06b494881ad13d22dea0fdc3c5261907b613e83a083a7076c1e192d8837b0f0c0f541ad823e00041e583cd147505662aa8ea9028a0dd40ac83a104fa05d2095c6e70d160eec2d485a716a62ce42c585551d5205d406b81451116426208fc3cb0e3902de74a8ca88157181445840858b0227a2039c51d0255014e05580b68043081c001820703da19b43c486050dce01cc0428207004219640f689990486095402986d3045e46a408f84b1026e31a414f845d035a13fc45041ad8c0a10fc0e98a4504364d4c9ab8e0c823f19b44cc824311c246bc073803e8043081c37386d103da19b40cd811f25420084379411f83f6081c3738999235206b42cc83f7023d06b60fd8207042a07b4042866d1332090c12a836900e631ec8d7839d0c6206b421892ab05e6263a0d6c1bd0b52074a0b3c02701a21222042c207000602141038369230a08bc8d486e703da19b4039860500a61b4c0d681fb188616740cd821b023e18ec0e981670145086e72485a50fa906b637383690c0a4a840de8659033606b4451862d105506b610592f9035a0bc2042c6e7040e085404285970ac60da48c291a903f6047c0cd863b0146349a10bc137114108561b491a901a200941cf4085840e0da48c291a900aa090c63d92a10da201cc373808503f6154c2cd819b0c7502161e68084840f07b403986e721aa0eea0fdc6050dce01cc32c41ed80e61b9c302865c82a30f341e28a12823f0da43688ccb01320e8408f862d054e18ec36440f392b60f0c4b7407381e605440f6864721aa0d1433680011fe217cc36a820709fe07ec0548303030a01cc949856105721ba413492ba83f700047f886d50be61b9c7ed822f03f62ce42be842722921ba2103c0010dce0d143368b53040e0bf418192930572169494591af1671081e0008ff10daa1b9c7ed866d045e07ec59c857d101507ee125823d000205d42c591af10fa00fa0f6cdeb0c0a1b9c329827d02a203cc0008fdb0a761e840fd81ed0152081c57186d3042a2ce49988846842b1b9c29d858b0aaa035c106c88b0739081e3d881630d0107b600086e701e6054429d8fdb04fa08bc11e824b0566081c57186d324ba2ce42c58ea903da1ce47f98144840f19cc3d8816320d21a044118e4e83f700043738fdb16a613a4212821682a3)) (q (ReplayFast.packedGroup 6 0x163405e80130c0a014c04483c1261902264f580bd0d9619cc058807509f2022413141599b524b6440c87bb20c9016e02d803d0026435407bc1590329016e8b285a1007a1b2c009805b02be05cc376914701ee0f041e38c3682bf130c0e88a7a80b7016c0cf815987820f1c59240f7946a0ef4502405b802603dc02d8a7707822dea07bc0f7078207aa02dc013007a076c2c68013017a016c37a85c500a61f7c0af84a700ea1a84117847502b24cfa0afc3c12611016e37a805b0b8a2ba4029815f094d076e2d1895907824b62084c109129a0ef44a841bf837e281a0ecc3c71965073e1e38c8482af055c52041bf877a28da0dbc3c7164105061e38140831b06345044197878e2c8a0c6c3bd147105ce0b983c1078e2cc20b9ca17148d05ae1e08b8480eb0614351833900e9057e3ef86a082af0ef4508414187822caa06ec9c313f208cc54840c186d202040608389032e03261ce8c05073e03740af408186d2050201ec03d002602048b2859506d21b2c3028157133246a451f9289027a032480680c304420e8485186ef125611a20abc605175d05064cc818d235103de2cf8a648103004c040803d00e202ae95083c7273501c695081da807b02ac0408013024201c401e8141078e0f045d8403d8c8a004c09086cb0dd605ac01e83c70c0a055c1e08b23165609242288b1e807b0f1c07b83c116622c8c59586dd007905ae375864500260484302816b02ae05cc3228013077a282450886e1007905ce375860502ae1b2c51c8a410492114451a416b80261bac32291650ac204840b5801302e505ae5238a01146628e452086dd0b6238cc22687b90f861ea43b485450a8205ac1c0414182421fa41de814080e30204055819f078e067c00986b70c0a048412f80f709da1adc1ab83c100e22a2419290cb259e3d8a0cfc013032b28ec0b9c3bd1415048609083c707822c9a090ca0d077a28f2084c3c7078225a207bc3c1163902ae11780811332004c05583c713850306165809b873e0e740608024800f001c283408180064594009860504be048426180f7013610047e686a50d52059437581090102065406d41098c0a004c8b284011f9a1a9435481650dd6097c4e18333204e04220b2c25f0b2a17148d782f10b920ccc0f386a0813703dc32281210986004c302825f22ca3fa404d86eb02e60204199819507f60cfc0b24195810227ac2a6854f07f61a7c354884b09c2120c1e0840516f102061198235010105ce04d86eb00263fa4302825f13860ccc81389cc813745940098fe90c8a181412f859502e6026c30287f70f1e08cc11a8a95151e1b6c0db88010b6905ce2ca8fe90c0a097c4e1809b8666026c8d740f781ee0ff206dc0db1e8e05cc82040f7824227ac009860522ca065432b83fb03fe06ac97f882b01ed06568b28595002604840bfc6eb02df0ff44f581ff01f1059636581cf0745049e19986f28243004c081c3fb07fa229c8bf934102062e741cf83a30c8a05fa08bc15b07450426302843f045642b40c18f64820f02241438105833e038a044c02d06e60782011c023011103e61fd80e303564bfa07bc1ff0746236c95a40db82de060c7964089854615fc7af4023853a0a4c1508f708027008400989290026192432880d3121a008c06d91650b22163c07c40238c92004c01380010032034406380db041e3a4c0a2865101aa034c01586050d0e022406d86510026009c00c80d1018e083c749860501aa024c046802b00523b342868023088a1ca2044d1650dfa0b148b08c8122ce02240ab402381b6004c06a80d10046172c95640f585520ab40f44089888a203c04440db8ca2004c06a80d301a2031c0138019000219248b2916701b63a842c78591028a38b440780d301aa1a1c80481731e4d036e6f5801301a2000406d83fb055a038c375841a81b7004c00c800101a6194406a86490d0e46840478ed5018e14341f680d101260234013828f028a08240df80db064203d434987db0f7622643d6841f096e03da07ac9330b46206a06dc4bf002502d62d3897a81430dd47f9408985de0afa01bc9eb0142038a00bc5c50baa141c02c818b0b3644b2009c1070026000401080b501b6382c482858f002e266c26181090ca205240c786490d060fb41478deb05b203d411b810503fa00dc19082ad05663f34173839d0112273c09390232016045c8124105800205242c780e304d20aa43a282752051038e561932a81b7008405a8e0b029d02d6000800f0d96192432881eb1a4e272497984c709861a0c0b2875f12562f64053c2370209004e08380131d62008470580ad1bd6029a056c00103123aa42aa81ed0289029e70581a9098602b405a834f09fe19ac053803702421d240709321005e038a05ac0ad0c0a194a056c27d24ae2b0c05a815e802f37ac0b44013820e130c0838001015a1924328868301b6004c6d492d902ca1d7c93881d9032a4e7a009c107015a036c0c791650d9e131c00985190a4e14a400b4013820e02b406d8e0107f627ac375818f055a004c01283a280272b0c00940db8ca21924341860502ca498c8d740ad820e00840ef81f4802f005c05680da83bf4a448bb821d0c0a194c30283fb04fa145470086cf00020d3419e9167045a11ec0ef813e845b1af427b91870e79077e28a8e010d9e11ec0ef830909b6231c22e875483bf) (q (ReplayFast.packedGroup 6 0x15c0d541b587822d420d5ceb112a903e6045819f0c9602b40da84010b1e2e740d585cf1d2203e20dac64b0b1e07f410280f8833f02b40da80130156022c0098eb11c16067c4ae83c1188906d60098678833f29a41e08b5a82eb13a43fd85ad02ea169411441758b16238428a87950aad01de2c58076815b02b40ba864f258d05ee96181b3124e12d20bac0ad02b105a606e85a713520ef44ba40dd8efa32b2056c08b01ba02b43268e0b0b1e190c0ba8ad31c16190c0ba81490b1e04c44a386cd0cde1a0c71e86f2815b022c06e8e0b0b1e004c4f880ad0369037606e864d02f503760458e0b02f6193c06e814e8207166409883f70292040a06ec64f035205a426186430c9e19bc21b933705b236443418453152e36ec5768db51a2e0374637417b8116382c045817b033d06d62d38d76833f004c2d5417b80263ac46d741038d0640e206ec44d020502e606e8a80815702e4541408b8156022c0bd8195879a26fa055c0ab02f6022c1e28b3a815702ac261819e815706540da808b015606fc03788f8837f05ec1df80ab032a06d4948808b00de246a0dac17b011606d40ca864302f6022c0df8b41167e161c73085d31ff906fe1e2817a836b0f145a2417b811602ac68b4125878a087a045c125023e130c092808b02f606fc055806f03a60492045c125011605440bdc17b036a02ac03781c103e604920e0d291036b049404583c516f505ee092817780260f145ba413582ee2e42092c125026a05ec05584c30e8d05ee09280ab01163754009864d1b9104d609280ab011637540098dc900de45da096c6dd232649448a5405180a24aa2092c1250156130c9634125802602ac0458dbf1ab201bc6d7404398861674114820b0d1604c40a4813500864082045c08b079a022c055812481730f045c7408b8156022c05c8a81078a283205cc08b025a0734261812d044e04b40fd808b025a070432181b5039e08940d386d30a42035c2b080b91cc21fb43f984e5108e1f3c3bb870d02f5073e1e28b828383004c132412d811602ac0098dc90382003c32192711b9a31dc28a8af522ee4ba4700866f086e242c4eb8621025a08bc3de8dd10ece1de411141c1811602ac0098dc90b36003c06b92e8837f004c025408b8156022c0dbca79078a282a045c08b033f047c05592c68117130c0ca84ed0156190c0458b7d0b061a3c10d408b81560f146e18643033e13b434887db0eca16840078d591a82242c21b808b0cde04b43108c9f045e0cbc637419f89da0b342ea87fa81af035c396824126bd06560098b7501560f140bfc0131b5d05de1e28dda82070b0c87b40eb81d6040a0b2c1210b3e022604481be815702ac0b280f682e7184c04541658c9e059200dc01b005e07e20b7c10318c2167c3be416581560566009815882bf2d341de8ca082b34e045ba4143802619443258678827b168c084410397020ef466940eb8b4625d42d183bd135102ae055864100262f948b280ab0c9219142c6816f0156192408140ab8156192c32884c322ca004c07584010d4a1aa47e681650b1a2f92075c0ab01d6004c3258be481d745942c6865107f60cfc08340ab87fa04f40a180eb13d602ac36581ff07f606ac97f839d0d8206c46934143827a02ac0bf413d8156040a075c65701574594055858d0c9e004c5f240ab87f60ab4026402583ca00940e0404d820a0ff200fc013003d00f64b18a7c80732e041e08a7c804310cc21d888a802718140108013007a02ac01c8029003221344cc8261128601341e388d6809b08bc75287bb0fb6237440b894a807300e4055803d00260084302804d254226648d4813d0102090c569821709fe1972026c0ab06d2127c055814313320da407591a9073a0a0c0ac803d004200e436880130c0a01342a9865d035210c42b8898f09162e6c98f92aa828702ac1b480130c0a2ebc0558369002618148d48999073a050c06140eb807a004c30286588073056401e80ab0026008401c92a101d60f1c8dd4039807a004c0108039078e4642004c13b0011056600180aa828f0f0443f40b5816a2d82093d34107f502ae01e8021015604961e08b7c81bb0f045c340ab807a004c0108a78807b00f4068802701560da406e858f0911037606e8027003246a40a38003260903763758214815700f405583c110e502ae01e80131075015e1e0896c807b00f48b285910b1e1b2c009860500ae02ac32280c100b603dc101924d1bee0372055c057007a45942c885610b1e004c3028657024e0da40018125133246a4040822f231604b41ce8631015605643e0878502be149421383c71911057e1e387e6824b0f1c092412780ae00f48b28591002603dc705805b8782241202bc03d22ca16442c786cb0026181402b815f0c8a030407b805b249a037606e825f1f9a1a94093415f802600f48b2859100ae181432b8e0b01ee0da44cc808123160e743188a650b4a296c0778eba81830da406091a90136090c4cc41599d4a183c21391c48157000c0e7935d0bea0764932880501de3aec64c4089878206da02dd1650b221b2c05e89eb249a48440bb8fcd016208ac21f848c807b016c01e8013000602dc038c3c7010d016e009803d00e2000c055403d80b600f4009812121aa004c04489c914e205ac69381eb25e619cc058823503aa4e72044c013024229c40b5815922ca) (ReplayFast.packedGroup 6 0x130c037865b0bf2005c366861d1d9e014c032850700b217246e080ff1b4a011a029c6710d9a128c2ce8ace806f005c375801f02ca010c0298641006d00d601a807914a100d60508e57085a141c0348034806f005c028804300fa007c05e86eb22ca0334693403587da0e341d183fb0a9e0bb4052803520f6025c01b806d022203a415f4097a06204448534053802e1bac00f8165002e010c30e80210dd601440298d2680f30f0459d406980d20f04564816a80eb13b427381b500d1014e05e8074802f005c021801f0776190400f80170776050c02880430ce200840b2817321ba014c30e843500f20832029c07d0ce23044393809a802f010c0298017003e014469388350ac6164c031c01d0fbe18ec7014017808600840298051098601bc00f80a90316166c03185c5012e141c00b912d02a213b40ca4097a72a04fa029c0510986010c3388021003e19043259165106a16548d780530fbe1a0c077404b8ce602c427c4043803e00ee0098042806f03147a24021803e008409e81208043014486a8051006e012c01080ad0096052401b80970bf21904010803b00a2130c33886cd003e310c2ce8047122a096494480730c7600bc28d845d0aae156c20e84d702b61a14455863d07f215b404e40478b3a310c028801f0c3a011a04bc021009600dc02880ad0076014400f80370ce2008405c811700f7049c1fe4073911600cc3e2909d00e5008601d804b00a2130c01b801f01b2190402880370bf243c400f8c430b3a1f7c31d802106e63aba010c6cd0bf2370417a80330d8e008422e807b0ab6025c2ab40d98cb619c48b280bd019a09141b9807d01ae0c0c635839c81af12a401f875e819b007433880af022e028401988c308660334522854f074503362458218815b110403e40478a0e19c4032804700b240dc8698fa306fe0a8450a403b809602b401b8641003e00ea05cce89050e033419c8af8807703cc01d40af954e2dfa00ec671003a09640579130815b012c00f85950e95012e0288037003e012c056810b1c4502b605686eb01561f7c2fc85150d9a231c445909d01722c640a240b9921601cc28380330b9209140328058815b1bac32d40ab8ce2096421e891480f7116c03d407d8ce217f412286208097007c025807c8153049405c409d81fa2be203ec1d322ed018e4e885d480970ff401b801f0c82229c083404396ea0f045394039809602aa01bc01f0026076c01c401f803e1944009864d006e197a00fc01f00a2010c2c7807d179a0274031824d0c8601947f880770d462ce47ed884705761e5a04ec051008601f45e6801f0b1e1e8c028804300fa2f3400f858f013a2d4c0318643015a1b34338918115c61b6c0ba8fda813b007c021858f00a2018c321807d179a02b412681850d462e6419082bb0d2647bc98d407d8086007c01b812b00fa00dc00f80430b1e2d4c2c781ba80fb018c01b801f0086163c03b868b0b4e08a2031c01f0086163c01b80130cbd010e028804300c609343218065013a02c445e807c813b010c028806301ba190c03ec1cd0f4240f47f8858317fe46aa031c0430026259c00986e70cbe130c09a86d30dce018c3e5809d09da115a021c05101b203ac021864f021a08e2021c05101b203ac12680a901f20414621859d0086061406b8337055a3b2c03e83a2820b384435e8d3281f3193c06c40eb849a0fd4338832304ee09e490282da81bb19c4126832304f209dc1fa84c105b5036600980370cbe007c375801302dd035e0588673038636b448480a9000d007e00f864d01ae004c33b801f21aa014206bc0d70c9a007a06bc01f0ca205fa045c5b10259019e3708626803f014400f824d0c9e022c0328067258d022e00f864f00a219c4321824d0d9a019c7ed80ad0f46022c0bd9181030a2b8c190805f07ee1664341912b089a1f4411f405f886e017a045c01f0c9e0144033808b023e053a045c051049a3e8470886c5106a022a056cff10479022e1ce839f055a04640cc814480cf19c4056401f803e004c01b865f1d62037403385a502bd019e00f8013006e197c0c78eb10d960144339848f00ce02c44808191020a36b2033c0370026007c32f8eb102d100de6f58050803f014401b824d003e0194033864301163f6c11f8799047208f40b68b988117093403284c3002d007e02880370ce2093400f80b1106a063c48040678c9e00da031cb81078a372201bc01f006e056200fc08b00c6007c32780668117007c031864f0b36062c06b81e30087052410582390262010c81087a5165d018e00f801301d5007e00f80510986022c12680630c9e005a045c01f0026270200fc01f00a219cc1a0808b015b1b3412683f506464a2c379408b9d6a084200fc01f01ae193c2cd40518116047c028408b8116382c02881a50116382c056805103de19bc21b8453245a040496b9296815b05dc028c051015a03da05ac18d0782065a044c5a70111015e0a0815680a3022c70580ad00ae02d40cf80d900a2015c0d440518cde128c21b845300a22c34916405187f20144916407386ea01ca06cc0ad00ae036405ac79f078202d206cc3fd0116067c07c80d90cd21b3456586f281b3081427f843701b241b408040f980ae02b432d40578116067c36680ad0c8203e4705805681f33ac42c786ed02c646840b880e280af03e40458eb1015a)))) (q (q (ReplayFast.packedGroup 6 0x2662005c00b000a002429d86410016001429d814301aa034c06880c7011a020c015802700320244014808f0d0e004c49291ff00ae0d7435b80170b1e0484107850d123a3b34276912921ce43e47d390ab220a3fe4860806108960c3414d81cb05c2487200bc00b000a004c06380d501a2034c49280e280270014004864f0a75002e0028009001619040098003002d004e32180088017000c002800b0026005e00d83cd028d004e0098005018e006400591ff01aa03440698925011e3b54004808d0052192c8b2858f0dd6005c33891310c3a159400e81a7006a06841e085a110d5007600280d100f5005e06380d50a1a034c34380d1124a0064048802904ba00741ac8849107e20cc41084ed21f1004e00280c70032002c8ff80d501a2034c4928009005600a471688e70026005c00d80e504ba00743348e9d235e14fa00ec35904ba008a00dc825078a213200bc005004e00640098ea1028a035406880c701a6002c4928e2d209a131402d883a8027001400486cd0362218a005c0050012193c009800b002e062475081ef029d005e0028009004e006400d80170295006e00980090c9e001406a80d30d1a005c621859d233a203c81c4017903a218a009c00501aa034c8d092910d0d002e0028009004e006400e800500121934327800b1d42006c00280170d8e0024327800b1d4200640639167103a14cc004800501aa034c06380d11c5a193c00983a2803b052c0a2881d1d42218a00dc09f0205004e04883f50c3a0ab4009400b8032031c8b380d301aa0344716859b0015005e0b380048027023404880b30176216a004c0050026005c00488ce802f0ef41e388750002210a004c0030026001406a80c7012602340158027003221d41e283c1127a210c32880090b1e1bac28689070296111425b8133047623fa004c0050032031c00983c11086459c06a80d301a238b4071808d012203d415482ad01762152002c01706d20e7400b8369000a266400d80310c6203ba002c01b000a005c00485f904022662004c013002e000400e801b000a0da401280090042163c5f2401b8036005c000801f06d226640188247073a4114077401f802e006c002819d1331006e002801706d20004009801f070e266402a801d0042195c375801b01320e743788e891d06030c01f881523c9007e00f80170002004c01280030042459401b88bb000a005c1b483a10a92028400086d1006628fc2364037802e007c01288bb002e00043c38032803f005c0008656800b007c002863f000a007c00b8013000200743228020800b00dc00b801f000a0da4012839d05021904000927d00721afc31d803f07ee039c2964039802e0da400f8025073a18cc3188037000a0a04320801d2672296401e83f7000249f401c835706d20e7c9068ce7007644947d4818308de42f201ec61d133100de00e8017003e00141b48025073a0a04320800124fa00e41ab86d10b324a844ce85290aa6492c01b92f908d2121c0fb83ef07aa30fa002c01f002e0da402191a9073a0a0c4cc80010102090c02a8213053e4a8400e80050c6600f435f86ef006e011c21f841d073e4d4c9ab920d0bd5011e0008217132e205201ec01f0026005c000801d008602048d4899925424dc405192c8800b005c021899906d2007c8d4839d054e04dc00080812542004c00e86d1007a0e642ca863b0c66001405185950a0e02fc1e38c8c8087005c01284b1003e005c1b4839d0502004c000801d00421b444ce8eb10aa61fac105819b05e100ee2848c948073095c4cc401f803e005c1b480012352026c12389988067266400b4025a352005a00fc01f002d00864bc8a83078e336200fc369000203048d4813b0192266200ec003002f009400f80170b1e0eec70580210026007c00b80250b1e00e431f83bb00a2130c36686710bf213040198149003a00ec03e891504b24a24039851b08ba16cc02185570b6e0862021c1490b1e0eec00980390ce21b342b086f3059203ec09889e90e2500760a483bb0ce21b3400e86f30fbe0b2407d81310e26021488140338ce201dc4708ea90aaa18740a2802d009d00960108017003e00941dd8e0b003e008401283bb00a2004c01c8671106a00cc1fb859900c600ec00980390c7e24549448ab680770eec30e80b315a500ce00980390d9a19c441a863f0de602ac35f8033006e055430e8533021647aa01bc6c102b900ce360810100920512012c01f0c8200ea010c017003e0144010858f0776163c012402180a2007c01083bb004b435432d402180a2010c33886cd002e007c758864b004220448c086830d7a1b0401280b500ae24742268ee6804b1b3433888ad249a080c4f583391d72009402582f30742188422082868043005c758801f004202240844021802e010c0288671003e008403e8032804319c4758861d00421104019c0af0099008606b830318d6013200bc051003e00dc1dd84c3002e010c33886cd004201bc32d85f9008e245412c928900a6141c02c80330b9216746218dc11f46052c0be90368067014401080430ce2005c00f80370776130c0378047122a0964029928900fa196c2fc86cd182204e4019845d148a019417a8069030218f2034d35707350166054805900ea0652032c5070b92356c0ca805880a702c44848007068e4bb2023c043006e007c01080510776) (q (ReplayFast.packedGroup 6 0x143248c12800f014400f80071d62002c015801f000e3ac400581a7000a275400c800d0c0a007c0038eb10c460014007803f045e31941a08026801f168c005400d803e001c758800b000a00343278c66801b007c0038eb10016014c0028024800f0034005801f00a2014c0028007001e193c0028047077a069c00b812f000a17cc2d38ba707d608dc6f58aa2801b014400f80211d621bbc0058053000a00340078eb10b1e00143278047000a00740d380050dc2169c4ab875f02f22a8a00bceb1002d0086028800b004200ae2d1803880430144005801f00a600140068007004200962d18a2680431bac1ee80050c9e01342d1803d007d003601786510029002e028801f001600cc006800500a61b2c4a784c70251003636580050ca2005400683dd0042131c4c58991132a012c2cf86eb13090086328864f000a001c3758021185600946164021802a00140108c2717d6301c212882c8043001400a802b005a00dc5fa802117cd00de002842504920124606402b9846302c1248bf0801b194400a864f077a001401c8981178a00ac5df800d0dd63422015c249001a00aa019c00b003e1b2c02883bd000a163c01986510c9e005401b898117962f145df81b90ae62eec2128731100e33e201bc01f0066194400a864f0b1e002c00291650b220f74705898d132a261c02189848067014c00280368017007c0288053000a002c019803781ee382c4a74033877a00143278033006e0ef432880150b1e001401d8ba3177e0d94758884f177900ee32880150b1e00148b285610b2200ec5db8c0d18060d94427403b800a33d401d8133084e312c13d403b800a26145e6924d04062a8c15b82b3046e036a019c651002a193c2c783bd000a1b6c01d85f3006645940eb8c0b0b2227bc600403b800a00de5e28e0b131900ce36d858f000a00ec01b86f703ba00cc5d18883110e2efc1f481a302f2008490988088067163c0028deb1c1625840bc89868017007c02883bd000a0064327800b1786307401f8deb18c9002e00f80190ca20054327800b00a20ef4002803317962f145e784ed25de01fc5df832d000d00ce328864f1bd6001400a8033000e1bac60b800525de01140124033986a2edc55880331865006602980051449002e00f86cb00a6001437680551432289c00591470245002e02880f700a6001400c812317ae28ac0058a2880ab01441de8005178237ac0028918803f01441e2801e80a70f041da8051800a2c1a027c003173d01366048c2d183a022c614404b930e4bbc4c54049804a20a442b4025804a30249778c1c808f169c5fe4045840e2a92021c427105900fe0788c250c92307c01f89a7184500fe0788651184900f61be860518ca08d46f58a26807700dc73c4039800a4b7a012c03900760a3c012403b8756001400a864d143900e601d8039167900ee0028bdb0002000c52983af191900e600283ab17b500de2f987ff1002200c3dd87910e1a215c48b846b0d2100d637580068043068c99e86908023004401a8003004100d60008b7c8067088c8f791b6806339e49288972805f00142e08a1c805b139c0e3402b800a2eec1de83c7160a000450f402989da1fea010c00501be2c3c0db401f800a306200ec5a717ed006600289f307822a1a00bc00519f9004e1d583b112d2169c5904011802e004a007c5a71441003636584c6800f001c006400b846e41741734007800e0b744e48d27000607ac005866f00224bcc495801c8017000c0f5800b0032003a005c00b010e000c0f589c9000e0b74979806b1256193c00ec0a717c900661d68005181d002e00181eb00160f0c007400b800e0b74147801913921f34035800b12564a242344019800607ac003823113920b7400c800f0f9a01ac4958e8b03920b5c07090968033000c0de4007800a001c078800e800f2f64693800d13921d7c0038be5016219cc01f848321aa4bcc2fa80ed035a1982006c0b7001a00141d38c0e801b07ac0008070800f1b34355800d0c3a276448484cd000e080c8e1864b00dd001e006861d121202c43388e37115e046c90291b5019637dc7058006801b0034058805f0ce21b3437986bf0d7a1b041458267230a00640168da50389003604980c701aa3a8446e850d0019006e37c88030e1a43d42ec80950a1d006636681130c41005e0008016801300244938465036600bc0b08114802b005400c83c5000a0eac5f04019802a007c001800516060ee45a14015803e000c0028019002a192400d4015803e000c0028019003a005400dc5c114050056001864f167a000c0108b3f000a2c0c01187d90d260c843dc88571c6600a400d8153002a2cec926896b0b4e3ac459a4015808a000c59f85f310ce15bc0c3859f0b624d340d7842b0a86200422787810a261e4400a80668053163c375893a804f19cc35a4025800a0f042df4019803e0074001800507820eac50e86490c9e2f745ed8deb0032269a00fc01f0f6d008e36f91410eba39e41c8811c8043193c60d401f800a000400f83071439007e1d8800500020c1c519401d803a2d04000800314aa0f1c649401d800a0eac5ef401b803a006c59b401d800a0eac5ea401b800a00045268003190e0ebc5ea4019960608dc5504017800a043a009c00515dd002e0358e168013119c23280cf00b900160028093007e002c00486cd0f5e) (ReplayFast.packedGroup 4 0x2c324800d1726013c0098b6d01162de2006c00707560ee4008800b0c9200345c58009002a004c00b8b68801b002400383ab077200442e88035000e0eac006801910de130a00cc0070756005400480170016001c1d583b9002219245bb401782da2de2006c00707560ee4008800b0c9200245bc80150b3e005c3758b5d001a2d8a00bc0170dbe003401485b116d5005e5cb816d16e1002e00383ab0015004e004800707560ee400885d10069003e161906a8013001c1d580090017014c5054009800e0eac1dc801116e6163c36583b1000a19443278649002a002c0078b29164615cc226815300122c8400985a5109e2c7c1b381b9162100262c88d0f00124222007c00707560ee40088b7322ca16440058651002a193c2c78b79001e0f7400b8b65000e0eac4b987c70f76227c5ab40178bee1b8c58a8b6900822d6a007cb790bee1b8c0078b9116d22d6c018844d0a220e3c74f400f801e2d7c0a68b6c801f00345b8814d16c5003601187d9102d002e00383ab0772004432880150c92193c5b9858f0762014c5958b6b17262e2c8b286e50b222d74213851100160f441ee8b9716f2006c1c78bc88017001c1d583b90022192458b916516e6163c5b586e50c9e2e2c32880150b222d74213851106ce2f245bc4007800e007c0298005144a))) (q (ReplayFast.packedGroup 2 0x5c595400d8016001c1d583b90022193c00383ab077200440058649001200345c68b93002a003c5a882490b4a2db43758b5e801f002c00383ab077200440098015001a0f7458d86ed0c922e4c004800516f200645b68d0319ea054c226875f1532064c00740198dd607c2009c0150012001c1d583b90022) (q (ReplayFast.packedGroup 1 0xec45124009801200141e383b51781002600180078016001c1d583b90022194400a8009000e0eac1d8800d165a002c1dc80110b3e2c8437586491646) (ReplayFast.packedGroup 0 0x70006001400080091476)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37261 : (runProg 6 (evenMask 217) (s37261,get4 s37261 0) p37261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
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
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h45 h46 h55 h64 h76 h94 h95 h100 h109 h116 h117 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s37261 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R Z7044 u95 95),(R u1 Z4 1)⟩,⟨Z799,Z5075,Z799,Z799⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5470,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6020,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4310,Z7266,(R (R Z193 u76 76) u100 100)⟩,⟨Z958,Z5176,Z958,Z958⟩,⟨(R Z1842 u52 52),Z5586,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2869,Z6332,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z364 71),Z4546,Z7707,(R u71 Z364 71)⟩,⟨(R Z1127 u94 94),Z5314,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2071,(R Z5669 u100 100),Z2071,Z2071⟩,⟨(R (R (R Z3260 u95 95) u123 123) u128 128),Z6716,(R (R (R Z3260 u95 95) u123 123) u128 128),(R (R (R Z3260 u95 95) u123 123) u128 128)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4953,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5397,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u12 Z2258 12),(R Z5785 u117 117),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3632,Z6831,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4124,Z7078,(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z5092,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1715,(R Z5490 u117 117),Z1715,Z1715⟩,⟨Z2611,(R Z6100 u55 55),Z2611,Z2611⟩⟩,⟨⟨Z268,Z4350,Z7300,Z268⟩,⟨(R u28 Z984 28),(R Z5210 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1937,Z5602,Z1937,Z1937⟩,⟨Z2914,Z6428,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4628 u45 45) u109 109),Z7799,(R u65 Z424 65)⟩,⟨Z1182,Z5342,Z1182,Z1182⟩,⟨Z2136,(R Z5691 u100 100),Z2136,Z2136⟩,⟨Z3382,Z6741,Z3382,Z3382⟩⟩,⟨⟨(R Z649 u109 109),Z4980,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R (R Z1391 u92 92) u123 123),Z5417,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R (R Z5819 u45 45) u109 109) u117 117),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3691,Z6869,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4166,Z7188,(R u1 Z41 1)⟩,⟨Z894,Z5122,Z894,Z894⟩,⟨(R Z1760 u100 100),Z5514,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2694 116),Z6176,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4422 u100 100),(R Z7482 u55 55),(R u7 Z309 7)⟩,⟨Z1028,Z5238,Z1028,Z1028⟩,⟨(R u7 Z1981 7),Z5623,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),Z6512,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z485,(R Z4712 u117 117),Z485,Z485⟩,⟨Z1219,(R Z5360 u100 100),Z1219,Z1219⟩,⟨Z2210,(R (R Z5730 u45 45) u109 109),Z2210,Z2210⟩,⟨Z3496,Z6764,Z3496,Z3496⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5006,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R (R Z5435 u45 45) u109 109),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2444,(R (R Z5836 u45 45) u109 109),Z2444,Z2444⟩,⟨Z3782,Z6895,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4262,Z7222,(R u7 (R u1 Z101 1) 7)⟩,⟨Z913,Z5145,Z913,Z913⟩,⟨(R Z1813 u100 100),Z5550,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6252,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4474 u100 100),Z7605,(R u71 Z332 71)⟩,⟨Z1079,Z5276,Z1079,Z1079⟩,⟨Z2024,Z5645,Z2024,Z2024⟩,⟨(R u57 Z3032 57),Z6632,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z543 u76 76),Z4922,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1235,Z5380,Z1235,Z1235⟩,⟨Z2242,(R (R Z5765 u45 45) u109 109),Z2242,Z2242⟩,⟨Z3548,Z6794,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5033 u45 45) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1554,(R Z5452 u100 100),Z1554,Z1554⟩,⟨Z2487,(R Z5871 u117 117),Z2487,Z2487⟩,⟨Z3830,Z6924,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3927 u100 100),(R Z7052 u55 55),(R u1 Z12 1)⟩,⟨(R Z806 u76 76),Z5079,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1672 1),Z5475,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6036,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4320,Z7274,(R u7 (R u1 Z206 1) 7)⟩,⟨Z967,Z5195,Z967,Z967⟩,⟨(R Z1897 u45 45),(R (R (R Z5590 u45 45) u100 100) u109 109),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R Z2875 u117 117),Z6352,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u71 Z368 71),Z4570,(R Z7770 u95 95),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),Z5320,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2078 u100 100),(R Z5673 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3326,Z6720,Z3326,Z3326⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R (R Z4958 u45 45) u109 109),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R Z1339 u94 94),Z5402,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u12 Z2262 12),(R (R Z5790 u45 45) u109 109),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3644,(R Z6848 u95 95),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4132,(R Z7094 u55 55),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z5096,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,(R Z5495 u117 117),Z1729,Z1729⟩,⟨(R u116 Z2640 116),Z6116,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z289,Z4360,Z7378,Z289⟩,⟨(R u116 Z1000 116),Z5215,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1957,(R (R Z5609 u45 45) u109 109),Z1957,Z1957⟩,⟨(R u116 Z2923 116),Z6452,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4644 u45 45) u109 109),(R Z7826 u55 55),(R u65 Z431 65)⟩,⟨Z1198,Z5346,Z1198,Z1198⟩,⟨Z2166,Z5710,Z2166,Z2166⟩,⟨Z3388,Z6748,Z3388,Z3388⟩⟩,⟨⟨Z653,Z4985,Z653,Z653⟩,⟨(R u28 Z1396 28),Z5422,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5823 u45 45) u109 109),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3716,(R Z6880 u55 55),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4180,Z7194,(R u65 Z63 65)⟩,⟨Z901,(R Z5127 u100 100),Z901,Z901⟩,⟨Z1765,Z5519,Z1765,Z1765⟩,⟨(R u116 Z2701 116),Z6192,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4430,Z7508,(R u71 Z319 71)⟩,⟨Z1044,Z5246,Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R (R Z5627 u45 45) u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z6532 u55 55),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R Z489 u76 76),Z4722,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1223,(R (R Z5365 u45 45) u109 109),Z1223,Z1223⟩,⟨Z2219,Z5736,Z2219,Z2219⟩,⟨Z3503,Z6780,Z3503,Z3503⟩⟩,⟨⟨Z705,(R (R Z5013 u45 45) u109 109),Z705,Z705⟩,⟨(R u28 Z1412 28),(R Z5439 u117 117),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2450 u109 109),Z5841,(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3787,(R Z6900 u55 55),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4268 u100 100),(R Z7229 u95 95),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,Z5151,Z917,Z917⟩,⟨Z1817,(R (R Z5561 u45 45) u109 109),Z1817,Z1817⟩,⟨(R u126 Z2809 126),Z6272,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4482 u45 45) u100 100) u109 109),Z7639,(R u7 Z336 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5288 u45 45) u109 109) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2042,(R Z5649 u117 117),Z2042,Z2042⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6656,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z548 12),Z4939,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u121 Z1265 121),Z5384,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u12 Z2246 12),Z5769,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3570,Z6800,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z749 71),Z5037,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1568,(R (R Z5456 u45 45) u109 109),Z1568,Z1568⟩,⟨(R (R Z2503 u110 110) u128 128),Z5968,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3854,(R Z6937 u95 95),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4070,(R Z7059 u95 95),(R u1 Z16 1)⟩,⟨(R Z810 u76 76),Z5083,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1695 65),(R (R Z5482 u45 45) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2587 116),Z6052,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4328,(R Z7286 u55 55),(R u71 (R u65 Z232 65) 71)⟩,⟨Z971,(R (R Z5200 u45 45) u109 109),Z971,Z971⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5594 u100 100) u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),Z6380,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4590 u45 45) u109 109),(R Z7778 u95 95),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),Z5327,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),(R (R (R Z5682 u45 45) u100 100) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3353,Z6725,Z3353,Z3353⟩⟩,⟨⟨Z620,Z4963,Z620,Z620⟩,⟨(R u28 Z1346 28),Z5407,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2280,(R (R Z5794 u45 45) u109 109),Z2280,Z2280⟩,⟨Z3651,(R (R Z6855 u55 55) u95 95),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4143 u100 100),Z7147,(R u65 Z33 65)⟩,⟨Z875,(R (R Z5107 u45 45) u109 109),Z875,Z875⟩,⟨Z1743,(R Z5504 u117 117),Z1743,Z1743⟩,⟨(R u116 Z2646 116),(R Z6136 u95 95),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z293,Z4368,(R Z7433 u55 55),Z293⟩,⟨Z1008,Z5221,Z1008,Z1008⟩,⟨Z1966,(R Z5613 u117 117),Z1966,Z1966⟩,⟨(R u57 Z2947 57),Z6472,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4654,(R Z7847 u55 55),(R u12 Z453 12)⟩,⟨Z1205,Z5351,Z1205,Z1205⟩,⟨Z2186,Z5716,Z2186,Z2186⟩,⟨Z3428,Z6752,Z3428,Z3428⟩⟩,⟨⟨(R u46 Z661 46),(R Z4992 u100 100),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5427 u117 117),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2407,(R (R Z5827 u45 45) u109 109),Z2407,Z2407⟩,⟨Z3754,Z6886,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4216,Z7198,(R u65 Z67 65)⟩,⟨Z905,(R Z5131 u100 100),Z905,Z905⟩,⟨Z1787,(R Z5531 u100 100),Z1787,Z1787⟩,⟨(R u116 Z2710 116),Z6216,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4454 u117 117),Z7541,(R u71 Z324 71)⟩,⟨Z1060,(R Z5256 u100 100),Z1060,Z1060⟩,⟨(R u71 Z2012 71),(R (R Z5631 u45 45) u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6584 u95 95),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z499 12),Z4908,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1227,Z5370,Z1227,Z1227⟩,⟨Z2228,Z5750,Z2228,Z2228⟩,⟨Z3524,Z6785,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z714 7),Z5018,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1447,(R Z5443 u100 100),Z1447,Z1447⟩,⟨Z2454,(R Z5848 u117 117),Z2454,Z2454⟩,⟨Z3805,Z6905,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4282 u45 45) u109 109),(R Z7247 u55 55),(R u12 Z161 12)⟩,⟨Z941,(R (R Z5165 u45 45) u109 109),Z941,Z941⟩,⟨Z1823,(R (R Z5565 u45 45) u109 109),Z1823,Z1823⟩,⟨(R u126 Z2816 126),(R Z6292 u55 55),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4488 u100 100),Z7662,(R u7 Z340 7)⟩,⟨Z1108,Z5292,Z1108,Z1108⟩,⟨Z2051,(R (R (R Z5655 u45 45) u100 100) u109 109),Z2051,Z2051⟩,⟨(R u126 Z3197 126),Z6676,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4944 u45 45) u109 109),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u121 Z1274 121),Z5389,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2250,Z5773,Z2250,Z2250⟩,⟨Z3591,Z6807,Z3591,Z3591⟩⟩,⟨⟨Z774,Z5045,Z774,Z774⟩,⟨(R u28 Z1612 28),Z5461,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2507,Z5984,Z2507,Z2507⟩,⟨Z3861,Z6978,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4096,Z7071,(R u65 Z20 65)⟩,⟨(R u1 Z823 1),Z5088,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),(R (R Z5486 u45 45) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2598 116),Z6072,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z262,(R (R Z4340 u45 45) u109 109),Z7295,Z262⟩,⟨Z976,Z5205,Z976,Z976⟩,⟨Z1925,Z5598,Z1925,Z1925⟩,⟨(R u116 Z2905 116),Z6404,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4610,(R (R Z7790 u55 55) u95 95),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),(R Z5336 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R (R (R Z5686 u45 45) u100 100) u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,Z6733,Z3373,Z3373⟩⟩,⟨⟨Z628,(R Z4967 u100 100),Z628,Z628⟩,⟨Z1358,(R Z5413 u117 117),Z1358,Z1358⟩,⟨(R (R Z2292 u76 76) u100 100),Z5809,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3663,Z6859,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4154,(R Z7169 u55 55),(R u1 Z37 1)⟩,⟨Z885,Z5118,Z885,Z885⟩,⟨Z1756,(R Z5509 u100 100),Z1756,Z1756⟩,⟨Z2655,Z6152,Z2655,Z2655⟩⟩,⟨⟨Z297,(R (R Z4392 u45 45) u109 109),(R (R Z7460 u55 55) u95 95),Z297⟩,⟨(R Z1017 u92 92),(R Z5231 u117 117),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1974 u110 110),(R (R Z5617 u45 45) u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2952 121),(R Z6492 u55 55),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z473,Z4682,Z473,Z473⟩,⟨Z1210,(R (R (R Z5355 u45 45) u100 100) u109 109),Z1210,Z1210⟩,⟨Z2198,(R (R Z5726 u45 45) u109 109),Z2198,Z2198⟩,⟨Z3469,Z6759,Z3469,Z3469⟩⟩,⟨⟨Z680,(R (R Z4998 u100 100) u117 117),Z680,Z680⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z5431 u100 100),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2433,(R (R (R Z5832 u45 45) u109 109) u117 117),Z2433,Z2433⟩,⟨Z3775,Z6890,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4244,Z7204,(R u65 Z71 65)⟩,⟨Z909,Z5138,Z909,Z909⟩,⟨Z1802,(R (R Z5543 u45 45) u109 109),Z1802,Z1802⟩,⟨(R u116 (R Z2716 u100 100) 116),Z6236,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4466,(R Z7600 u95 95),(R u71 Z328 71)⟩,⟨(R Z1074 u117 117),Z5270,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2019 71),Z5641,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z6604,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z535,(R (R Z4913 u45 45) u109 109),Z535,Z535⟩,⟨Z1231,Z5375,Z1231,Z1231⟩,⟨(R Z2238 u123 123),(R (R Z5761 u45 45) u109 109),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3534,Z6789,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5029 u45 45) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5447 u100 100),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u46 Z2469 46),(R Z5859 u117 117),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3826,Z6912,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4298 u117 117),(R Z7261 u95 95),(R (R Z189 u76 76) u100 100)⟩,⟨Z948,(R (R Z5170 u45 45) u109 109),Z948,Z948⟩,⟨Z1831,Z5575,Z1831,Z1831⟩,⟨Z2858,Z6308,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z344 7),Z4514,(R Z7681 u55 55),(R u7 Z344 7)⟩,⟨Z1121,(R Z5308 u117 117),Z1121,Z1121⟩,⟨Z2058,(R Z5663 u100 100),Z2058,Z2058⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),(R Z6708 u55 55),(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z557 12),Z4949,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u121 Z1280 121),(R (R (R Z5393 u45 45) u109 109) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,Z5778,Z2254,Z2254⟩,⟨Z3611,(R Z6817 u55 55),Z3611,Z3611⟩⟩,⟨⟨Z787,(R (R Z5065 u45 45) u109 109),Z787,Z787⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R Z5465 u45 45) u109 109),(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R u121 Z2535 121),Z6004,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3875,(R Z7030 u55 55),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3884,Z7046,(R u1 Z5 1)⟩,⟨Z800,(R Z5076 u100 100),Z800,Z800⟩,⟨Z1659,Z5472,Z1659,Z1659⟩,⟨(R Z2556 u117 117),(R Z6028 u55 55),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z194,Z4317,Z7267,Z194⟩,⟨Z961,Z5181,Z961,Z961⟩,⟨Z1871,(R Z5587 u100 100),Z1871,Z1871⟩,⟨(R Z2872 u117 117),Z6336,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4560 u45 45) u109 109),Z7713,(R u71 Z365 71)⟩,⟨(R Z1128 u94 94),(R Z5315 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2072,(R Z5670 u100 100),Z2072,Z2072⟩,⟨Z3317,Z6717,Z3317,Z3317⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z4955,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨Z1322,Z5398,Z1322,Z1322⟩,⟨Z2259,Z5786,Z2259,Z2259⟩,⟨Z3635,Z6832,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4126,Z7082,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z5093,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1723,Z5491,Z1723,Z1723⟩,⟨Z2613,Z6104,Z2613,Z2613⟩⟩,⟨⟨Z269,Z4352,Z7329,Z269⟩,⟨(R u28 Z987 28),Z5212,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1951,Z5606,Z1951,Z1951⟩,⟨(R u116 Z2916 116),Z6432,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4632 u45 45) u109 109),Z7808,(R u65 Z427 65)⟩,⟨Z1193,Z5343,Z1193,Z1193⟩,⟨Z2151,(R Z5696 u100 100),Z2151,Z2151⟩,⟨Z3384,Z6743,Z3384,Z3384⟩⟩,⟨⟨(R Z650 u109 109),Z4982,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z5418,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5820 u45 45) u109 109),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3696,Z6874,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4168,Z7189,(R u1 Z42 1)⟩,⟨Z895,Z5124,Z895,Z895⟩,⟨(R Z1761 u100 100),Z5515,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2696 116),Z6180,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4423 u100 100),Z7490,(R u7 Z315 7)⟩,⟨Z1032,(R (R Z5239 u45 45) u109 109),Z1032,Z1032⟩,⟨(R u7 Z1984 7),Z5624,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),Z6516,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z486,(R Z4716 u117 117),Z486,Z486⟩,⟨Z1220,(R Z5361 u100 100),Z1220,Z1220⟩,⟨Z2212,(R (R Z5731 u45 45) u109 109),Z2212,Z2212⟩,⟨Z3498,Z6765,Z3498,Z3498⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5009,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u28 Z1409 28),Z5436,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2446,(R (R Z5837 u45 45) u109 109),Z2446,Z2446⟩,⟨Z3783,Z6896,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4264,Z7223,(R u71 (R u65 Z115 65) 71)⟩,⟨Z914,Z5146,Z914,Z914⟩,⟨(R Z1814 u100 100),(R (R Z5551 u45 45) u109 109),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z6260 u95 95),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4476 u100 100),Z7607,(R u71 Z333 71)⟩,⟨Z1082,(R (R Z5277 u45 45) u109 109),Z1082,Z1082⟩,⟨Z2030,Z5646,Z2030,Z2030⟩,⟨(R u57 Z3033 57),Z6636,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4925 u100 100),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u57 Z1239 57),Z5381,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,(R (R Z5766 u45 45) u109 109),Z2243,Z2243⟩,⟨Z3550,Z6795,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5034 u45 45) u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1557,(R Z5453 u100 100),Z1557,Z1557⟩,⟨Z2489,Z5956,Z2489,Z2489⟩,⟨Z3831,Z6925,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3942 u45 45) u109 109),Z7054,(R u1 Z13 1)⟩,⟨(R Z807 u76 76),(R (R Z5080 u45 45) u109 109),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1689 65),Z5478,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6040,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4322 u100 100),Z7278,(R u7 (R u1 Z207 1) 7)⟩,⟨Z968,(R Z5196 u100 100),Z968,Z968⟩,⟨Z1898,(R Z5591 u100 100),Z1898,Z1898⟩,⟨Z2876,Z6356,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z369 71),Z4578,(R Z7771 u95 95),(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),Z5321,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2079 u100 100),(R Z5678 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3328,(R Z6722 u95 95),Z3328,Z3328⟩⟩,⟨⟨Z599,Z4959,Z599,Z599⟩,⟨(R (R Z1340 u92 92) u94 94),Z5403,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2269,(R (R Z5791 u45 45) u109 109),Z2269,Z2269⟩,⟨Z3645,(R Z6849 u95 95),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4136,(R (R Z7144 u55 55) u95 95),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R Z5098 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1734,Z5496,Z1734,Z1734⟩,⟨(R u116 Z2642 116),Z6120,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z290,Z4362,(R Z7391 u55 55),Z290⟩,⟨Z1002,Z5216,Z1002,Z1002⟩,⟨Z1960,Z5610,Z1960,Z1960⟩,⟨(R Z2928 u128 128),(R Z6460 u95 95),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z436,(R (R Z4646 u45 45) u109 109),(R Z7829 u55 55),Z436⟩,⟨Z1200,Z5347,Z1200,Z1200⟩,⟨Z2177,Z5711,Z2177,Z2177⟩,⟨Z3390,Z6749,Z3390,Z3390⟩⟩,⟨⟨Z654,Z4989,Z654,Z654⟩,⟨(R u28 (R u12 Z1397 12) 28),(R (R Z5423 u45 45) u109 109),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u46 (R Z2370 u45 45) 46),(R (R (R Z5824 u45 45) u109 109) u117 117),(R u46 (R Z2370 u45 45) 46),(R u46 (R Z2370 u45 45) 46)⟩,⟨Z3722,(R Z6882 u55 55),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4182,Z7195,(R u65 Z64 65)⟩,⟨Z902,(R Z5128 u100 100),Z902,Z902⟩,⟨Z1771,(R Z5522 u100 100),Z1771,Z1771⟩,⟨(R u116 Z2703 116),(R Z6200 u95 95),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4440 u45 45) u109 109),Z7517,(R u71 Z320 71)⟩,⟨Z1046,(R Z5248 u100 100),Z1046,Z1046⟩,⟨(R u7 Z1995 7),(R (R (R Z5628 u45 45) u109 109) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6572 u95 95),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z490 u76 76),Z4724,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1224,Z5366,Z1224,Z1224⟩,⟨Z2220,Z5737,Z2220,Z2220⟩,⟨Z3505,Z6781,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z707 7),Z5014,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5440,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R Z2451 u109 109),Z5842,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3789,Z6901,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z141,Z4272,Z7231,Z141⟩,⟨Z926,Z5155,Z926,Z926⟩,⟨Z1819,(R (R (R Z5562 u45 45) u109 109) u117 117),Z1819,Z1819⟩,⟨(R u126 Z2812 126),Z6276,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4484 u45 45) u100 100) u109 109),(R Z7652 u95 95),(R u7 Z337 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5289 u45 45) u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2044,Z5650,Z2044,Z2044⟩,⟨(R (R (R Z3120 u92 92) u123 123) u128 128),Z6660,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z4940 u100 100),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u121 Z1268 121),Z5385,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2247,(R Z5770 u117 117),Z2247,Z2247⟩,⟨Z3583,Z6801,Z3583,Z3583⟩⟩,⟨⟨Z758,Z5039,Z758,Z758⟩,⟨Z1574,Z5457,Z1574,Z1574⟩,⟨(R (R Z2504 u110 110) u128 128),Z5972,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3858,Z6938,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4074 u100 100),Z7060,(R u1 Z17 1)⟩,⟨Z811,Z5085,Z811,Z811⟩,⟨(R u65 Z1698 65),(R (R Z5483 u45 45) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2589 116),Z6056,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4330,(R Z7289 u55 55),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z972 28),Z5201,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5595 u100 100),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z6384,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4592 u45 45) u109 109),(R (R Z7781 u55 55) u95 95),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R Z5328 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2099 57),(R (R (R (R Z5683 u45 45) u100 100) u109 109) u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3357,Z6726,Z3357,Z3357⟩⟩,⟨⟨(R Z621 u45 45),Z4964,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u28 Z1347 28),Z5409,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2289 u100 100),(R (R Z5795 u45 45) u109 109),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3653,Z6856,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4144 u100 100),Z7153,(R u65 Z34 65)⟩,⟨Z877,(R Z5115 u100 100),Z877,Z877⟩,⟨Z1744,(R Z5505 u117 117),Z1744,Z1744⟩,⟨(R u116 Z2649 116),Z6140,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z294,Z4370,Z7440,Z294⟩,⟨(R u116 Z1009 116),Z5222,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1969,Z5614,Z1969,Z1969⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6476,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4660 u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1206,(R Z5352 u100 100),Z1206,Z1206⟩,⟨(R Z2187 u110 110),(R (R Z5717 u45 45) u109 109),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3443,(R Z6755 u95 95),Z3443,Z3443⟩⟩,⟨⟨Z663,(R (R (R Z4994 u45 45) u100 100) u109 109),Z663,Z663⟩,⟨(R u28 Z1401 28),Z5428,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2418,(R (R (R Z5828 u45 45) u109 109) u117 117),Z2418,Z2418⟩,⟨Z3756,Z6887,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4224 u45 45) u109 109),Z7199,(R u65 Z68 65)⟩,⟨Z906,(R Z5132 u100 100),Z906,Z906⟩,⟨Z1788,(R (R Z5534 u45 45) u109 109),Z1788,Z1788⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6220,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4458,Z7557,(R u71 Z325 71)⟩,⟨Z1070,(R (R Z5260 u45 45) u109 109),Z1070,Z1070⟩,⟨(R u71 Z2013 71),Z5632,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),(R Z6588 u95 95),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4909 u100 100),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1228,Z5371,Z1228,Z1228⟩,⟨Z2230,(R (R Z5753 u45 45) u109 109),Z2230,Z2230⟩,⟨Z3527,Z6786,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z716 7),Z5019,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1458,(R Z5444 u100 100),Z1458,Z1458⟩,⟨(R u46 Z2456 46),(R Z5849 u117 117),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3806,Z6906,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4284 u45 45) u109 109),(R Z7257 u95 95),Z164⟩,⟨Z942,(R (R Z5166 u45 45) u109 109),Z942,Z942⟩,⟨Z1825,Z5566,Z1825,Z1825⟩,⟨(R u126 Z2818 126),Z6296,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4494 u100 100),Z7663,(R u7 Z341 7)⟩,⟨Z1114,Z5295,Z1114,Z1114⟩,⟨Z2052,(R Z5656 u100 100),Z2052,Z2052⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6680,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z4945,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u121 Z1276 121),(R (R Z5390 u45 45) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2251 12),(R Z5775 u117 117),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3594,Z6810,Z3594,Z3594⟩⟩,⟨⟨(R u12 Z776 12),Z5058,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1614,Z5462,Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z5988,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3862,Z6988,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4108 u117 117),(R Z7073 u95 95),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z5089,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),(R (R Z5487 u45 45) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2599 116),Z6076,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z264,Z4342,Z7296,Z264⟩,⟨(R u28 Z978 28),Z5207,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u46 Z1926 46),Z5599,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2908,Z6408,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z418 65),Z4614,(R Z7791 u95 95),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),Z5337,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),(R Z5687 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3375,Z6735,Z3375,Z3375⟩⟩,⟨⟨Z631,(R (R Z4971 u45 45) u109 109),Z631,Z631⟩,⟨Z1381,(R Z5414 u117 117),Z1381,Z1381⟩,⟨(R (R Z2293 u76 76) u100 100),Z5810,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3665,(R Z6862 u55 55),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4160 u45 45) u109 109),Z7173,(R u1 Z38 1)⟩,⟨Z888,(R (R Z5119 u45 45) u109 109),Z888,Z888⟩,⟨Z1757,Z5511,Z1757,Z1757⟩,⟨Z2658,Z6160,Z2658,Z2658⟩⟩,⟨⟨Z298,(R Z4408 u117 117),(R Z7467 u55 55),Z298⟩,⟨Z1023,Z5234,Z1023,Z1023⟩,⟨(R Z1975 u110 110),Z5620,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2953 121),(R Z6500 u95 95),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z476,Z4686,Z476,Z476⟩,⟨Z1212,(R Z5356 u100 100),Z1212,Z1212⟩,⟨Z2200,(R (R Z5727 u45 45) u109 109),Z2200,Z2200⟩,⟨Z3489,Z6760,Z3489,Z3489⟩⟩,⟨⟨Z683,Z5002,Z683,Z683⟩,⟨(R u28 Z1405 28),Z5432,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2434,(R (R (R Z5833 u45 45) u109 109) u117 117),Z2434,Z2434⟩,⟨Z3776,(R Z6892 u95 95),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4248,Z7210,(R u7 (R u1 Z89 1) 7)⟩,⟨Z910,(R (R Z5140 u45 45) u109 109),Z910,Z910⟩,⟨Z1803,Z5545,Z1803,Z1803⟩,⟨(R u116 (R Z2717 u100 100) 116),Z6240,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4467,(R Z7601 u95 95),(R u71 Z329 71)⟩,⟨(R Z1075 u117 117),Z5271,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2021 71),Z5642,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3029 57),Z6612,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z538,Z4914,Z538,Z538⟩,⟨Z1232,Z5376,Z1232,Z1232⟩,⟨(R Z2239 u123 123),(R (R Z5762 u45 45) u109 109),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3545,Z6790,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5030 u45 45) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5448 u100 100),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2472,Z5862,Z2472,Z2472⟩,⟨Z3827,Z6919,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4304,(R Z7262 u95 95),(R Z190 u100 100)⟩,⟨Z950,(R (R Z5171 u45 45) u109 109),Z950,Z950⟩,⟨Z1833,Z5576,Z1833,Z1833⟩,⟨Z2859,(R Z6316 u95 95),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4522 u45 45) u109 109),(R Z7697 u95 95),(R u71 Z361 71)⟩,⟨(R Z1123 u94 94),(R Z5309 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2059,(R (R (R Z5664 u45 45) u100 100) u109 109),Z2059,Z2059⟩,⟨(R (R Z3234 u61 61) u64 64),Z6713,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4950,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨Z1282,(R (R Z5394 u45 45) u109 109),Z1282,Z1282⟩,⟨(R u12 Z2255 12),(R Z5779 u117 117),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3613,Z6818,Z3613,Z3613⟩⟩,⟨⟨Z788,Z5066,Z788,Z788⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z5466,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2541 121),Z6008,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3880,Z7037,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,Z7048,(R u1 Z6 1)⟩,⟨Z804,Z5077,Z804,Z804⟩,⟨(R u1 Z1663 1),(R (R Z5473 u45 45) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6030,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4318,Z7268,(R u7 (R u1 Z195 1) 7)⟩,⟨Z964,Z5192,Z964,Z964⟩,⟨(R Z1893 u45 45),(R Z5588 u100 100),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2873 u117 117),Z6340,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u71 Z366 71),Z4562,(R Z7726 u55 55),(R u71 Z366 71)⟩,⟨Z1129,Z5316,Z1129,Z1129⟩,⟨Z2076,(R Z5671 u100 100),Z2076,Z2076⟩,⟨Z3318,Z6718,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z564 12),Z4956,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5400,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u12 Z2260 12),Z5787,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3641,Z6834,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4128,Z7083,(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R (R Z5094 u45 45) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1724,Z5492,Z1724,Z1724⟩,⟨(R (R Z2634 u52 52) u55 55),Z6108,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩⟩,⟨⟨Z270,(R Z4354 u117 117),(R Z7367 u95 95),Z270⟩,⟨Z997,Z5213,Z997,Z997⟩,⟨Z1953,Z5607,Z1953,Z1953⟩,⟨(R u116 Z2917 116),Z6440,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4636 u45 45) u109 109) u117 117),(R Z7814 u55 55),(R u65 Z428 65)⟩,⟨Z1195,(R (R Z5344 u45 45) u109 109),Z1195,Z1195⟩,⟨(R Z2160 u58 58),(R Z5705 u100 100),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3385,Z6744,Z3385,Z3385⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4983 u45 45) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5419 u100 100),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z5821 u45 45) u109 109),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3712,Z6875,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4176 u117 117),Z7190,(R u1 Z45 1)⟩,⟨Z897,Z5125,Z897,Z897⟩,⟨(R Z1762 u100 100),Z5516,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2697 116),Z6184,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4424 u100 100),Z7496,(R u7 Z317 7)⟩,⟨Z1038,(R Z5243 u117 117),Z1038,Z1038⟩,⟨(R u7 Z1986 7),(R (R Z5625 u45 45) u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),Z6520,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4718 u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1221,(R Z5362 u100 100),Z1221,Z1221⟩,⟨Z2214,Z5732,Z2214,Z2214⟩,⟨Z3500,Z6774,Z3500,Z3500⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5010,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5437,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R Z2448 u109 109),(R Z5839 u117 117),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3784,Z6897,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4266 u100 100),(R Z7226 u55 55),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,(R (R Z5149 u45 45) u109 109),Z915,Z915⟩,⟨(R Z1815 u100 100),Z5558,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6264,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z334,(R Z4478 u100 100),Z7613,Z334⟩,⟨Z1088,(R (R Z5285 u45 45) u109 109),Z1088,Z1088⟩,⟨Z2036,(R Z5647 u117 117),Z2036,Z2036⟩,⟨(R u57 Z3034 57),Z6644,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z545,(R (R Z4929 u45 45) u109 109),Z545,Z545⟩,⟨(R u57 Z1242 57),(R (R Z5382 u45 45) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2244,(R (R Z5767 u45 45) u109 109),Z2244,Z2244⟩,⟨Z3564,Z6798,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5035 u45 45) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1560,Z5454,Z1560,Z1560⟩,⟨Z2498,Z5960,Z2498,Z2498⟩,⟨Z3833,Z6934,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4056,Z7055,(R u1 Z14 1)⟩,⟨Z808,Z5081,Z808,Z808⟩,⟨(R u65 Z1692 65),Z5480,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6044,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4324 u100 100),Z7283,(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,Z5198,Z969,Z969⟩,⟨(R Z1919 u109 109),(R Z5592 u100 100),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2877 u117 117),(R Z6368 u95 95),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z370 71),Z4582,(R Z7772 u95 95),(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),(R Z5323 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2081 u100 100),(R (R (R Z5680 u45 45) u100 100) u109 109),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3335,Z6723,Z3335,Z3335⟩⟩,⟨⟨Z602,Z4960,Z602,Z602⟩,⟨Z1341,Z5405,Z1341,Z1341⟩,⟨Z2271,(R (R (R Z5792 u45 45) u109 109) u117 117),Z2271,Z2271⟩,⟨Z3647,(R Z6851 u95 95),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4138,Z7145,(R u65 Z31 65)⟩,⟨Z859,Z5100,Z859,Z859⟩,⟨Z1735,Z5498,Z1735,Z1735⟩,⟨(R u116 Z2643 116),Z6124,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z291,Z4364,Z7403,Z291⟩,⟨(R u116 Z1003 116),(R Z5218 u117 117),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1962,Z5611,Z1962,Z1962⟩,⟨(R u57 Z2939 57),Z6464,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z440,(R (R Z4648 u45 45) u109 109),Z7843,Z440⟩,⟨Z1203,Z5349,Z1203,Z1203⟩,⟨(R Z2183 u110 110),Z5714,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3425,Z6750,Z3425,Z3425⟩⟩,⟨⟨(R u46 Z656 46),Z4990,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u28 Z1398 28),Z5425,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2401,(R (R Z5825 u45 45) u109 109),Z2401,Z2401⟩,⟨Z3742,Z6884,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4184,Z7196,(R u65 Z65 65)⟩,⟨Z903,(R Z5129 u100 100),Z903,Z903⟩,⟨Z1773,(R (R (R Z5524 u45 45) u100 100) u109 109),Z1773,Z1773⟩,⟨(R u116 Z2705 116),Z6208,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4446,Z7518,(R u71 Z321 71)⟩,⟨Z1051,(R (R (R Z5250 u45 45) u100 100) u109 109),Z1051,Z1051⟩,⟨(R u71 Z2007 71),(R (R Z5629 u45 45) u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6576 u95 95),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z492 u76 76),Z4905,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1225,Z5367,Z1225,Z1225⟩,⟨Z2222,Z5741,Z2222,Z2222⟩,⟨Z3506,Z6782,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z710 7),Z5016,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5441,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2452,Z5845,Z2452,Z2452⟩,⟨Z3801,Z6902,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4276,Z7235,(R u12 Z159 12)⟩,⟨Z938,(R (R Z5157 u45 45) u109 109),Z938,Z938⟩,⟨Z1820,(R (R Z5563 u45 45) u109 109),Z1820,Z1820⟩,⟨(R u126 Z2813 126),Z6280,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4486 u100 100),(R Z7656 u95 95),(R u7 Z338 7)⟩,⟨Z1103,(R (R Z5290 u45 45) u109 109),Z1103,Z1103⟩,⟨Z2047,Z5652,Z2047,Z2047⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6664,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u12 Z551 12),Z4941,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u121 Z1270 121),Z5387,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,Z5771,Z2248,Z2248⟩,⟨Z3585,Z6803,Z3585,Z3585⟩⟩,⟨⟨(R u12 Z770 12),Z5040,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨(R Z2505 u128 128),Z5976,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3859,Z6939,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4084,Z7061,(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z5086,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R (R (R Z5484 u45 45) u109 109) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2590 116),Z6060,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z247,Z4334,(R Z7291 u55 55),Z247⟩,⟨Z973,Z5203,Z973,Z973⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5596 u100 100),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z6392,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4594,(R (R Z7786 u55 55) u95 95),(R u1 Z404 1)⟩,⟨(R u71 Z1161 71),Z5334,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2112 121),(R (R (R Z5684 u45 45) u100 100) u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3359,Z6731,Z3359,Z3359⟩⟩,⟨⟨(R Z623 u45 45),Z4965,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u28 Z1349 28),Z5410,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5798 u117 117),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3658,Z6857,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z35,Z4150,Z7158,Z35⟩,⟨Z879,Z5116,Z879,Z879⟩,⟨Z1746,Z5507,Z1746,Z1746⟩,⟨Z2651,Z6144,Z2651,Z2651⟩⟩,⟨⟨Z295,Z4371,(R Z7443 u55 55),Z295⟩,⟨(R u116 Z1012 116),(R Z5223 u100 100),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R Z1971 u110 110),Z5615,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2950 121),Z6480,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z459,Z4666,Z459,Z459⟩,⟨Z1207,(R Z5353 u100 100),Z1207,Z1207⟩,⟨(R Z2188 u110 110),Z5723,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3446,Z6756,Z3446,Z3446⟩⟩,⟨⟨(R u46 Z667 46),(R Z4995 u100 100),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5429,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R Z2423 u45 45),(R (R Z5830 u45 45) u109 109),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3762,Z6888,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4232,(R Z7201 u55 55),(R u65 Z69 65)⟩,⟨Z907,(R Z5135 u100 100),Z907,Z907⟩,⟨Z1790,Z5540,Z1790,Z1790⟩,⟨(R u116 Z2714 116),Z6224,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4462,(R Z7569 u95 95),(R u71 Z326 71)⟩,⟨(R Z1072 u117 117),Z5266,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2016 71),(R Z5634 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R Z6592 u95 95),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z519,Z4910,Z519,Z519⟩,⟨Z1229,Z5373,Z1229,Z1229⟩,⟨Z2233,Z5754,Z2233,Z2233⟩,⟨Z3528,Z6787,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z719 7),Z5020,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1461,(R Z5445 u100 100),Z1461,Z1461⟩,⟨Z2459,Z5850,Z2459,Z2459⟩,⟨Z3809,Z6909,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z179,Z4292,(R Z7258 u95 95),Z179⟩,⟨Z943,(R (R (R Z5168 u45 45) u109 109) u117 117),Z943,Z943⟩,⟨Z1827,Z5569,Z1827,Z1827⟩,⟨(R Z2821 u117 117),Z6300,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4506 u100 100),Z7668,(R u7 Z342 7)⟩,⟨Z1115,Z5296,Z1115,Z1115⟩,⟨Z2053,(R Z5660 u100 100),Z2053,Z2053⟩,⟨Z3211,(R Z6688 u55 55),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z555 12),Z4946,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u121 Z1277 121),(R (R Z5391 u45 45) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2252 12),Z5776,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3609,Z6811,Z3609,Z3609⟩⟩,⟨⟨(R u12 Z777 12),Z5060,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u28 Z1623 28),Z5463,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u57 Z2512 57),(R Z5996 u95 95),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3866,(R Z7001 u95 95),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4112,Z7074,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z5090 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,Z5488,Z1706,Z1706⟩,⟨(R u116 Z2602 116),Z6084,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z265,Z4346,(R Z7298 u95 95),Z265⟩,⟨(R u28 Z981 28),Z5208,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1928,(R (R Z5600 u45 45) u109 109),Z1928,Z1928⟩,⟨(R u116 Z2910 116),(R Z6416 u95 95),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4622 u45 45) u109 109),(R (R Z7793 u55 55) u95 95),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),(R Z5340 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),(R Z5688 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3378,(R Z6739 u95 95),Z3378,Z3378⟩⟩,⟨⟨Z646,Z4978,Z646,Z646⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z5415,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5817 u45 45) u109 109),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3689,Z6864,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4162,(R Z7179 u95 95),(R u1 Z39 1)⟩,⟨Z891,Z5120,Z891,Z891⟩,⟨Z1758,Z5512,Z1758,Z1758⟩,⟨(R Z2665 u123 123),(R Z6168 u55 55),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z304 7),Z4412,Z7470,(R u7 Z304 7)⟩,⟨Z1025,(R Z5235 u100 100),Z1025,Z1025⟩,⟨(R Z1976 u110 110),(R Z5621 u117 117),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2958 121),Z6504,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z483,Z4688,Z483,Z483⟩,⟨Z1213,(R Z5357 u100 100),Z1213,Z1213⟩,⟨Z2206,(R (R (R Z5728 u45 45) u109 109) u117 117),Z2206,Z2206⟩,⟨Z3491,Z6761,Z3491,Z3491⟩⟩,⟨⟨Z689,(R (R Z5004 u45 45) u109 109),Z689,Z689⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5433,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2435,(R (R (R Z5834 u45 45) u109 109) u117 117),Z2435,Z2435⟩,⟨Z3778,Z6893,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4254,Z7219,(R u7 (R u1 Z99 1) 7)⟩,⟨Z911,Z5141,Z911,Z911⟩,⟨Z1805,Z5548,Z1805,Z1805⟩,⟨(R u116 (R Z2718 u100 100) 116),Z6244,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4468,(R Z7602 u95 95),(R u71 Z330 71)⟩,⟨Z1076,Z5274,Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R Z5643 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3030 57),Z6616,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4915,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1233,Z5377,Z1233,Z1233⟩,⟨(R Z2240 u123 123),(R (R Z5763 u45 45) u109 109),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3546,(R Z6792 u55 55),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5031 u45 45) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5449 u100 100),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R Z2479 u64 64),(R Z5864 u117 117),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3828,Z6920,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4306,(R (R Z7264 u55 55) u95 95),(R (R Z191 u76 76) u100 100)⟩,⟨Z952,Z5172,Z952,Z952⟩,⟨Z1836,Z5580,Z1836,Z1836⟩,⟨Z2860,Z6324,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4524 u45 45) u109 109),(R Z7701 u95 95),(R u71 Z362 71)⟩,⟨(R Z1124 u94 94),Z5312,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2064,(R Z5665 u100 100),Z2064,Z2064⟩,⟨(R (R Z3258 u123 123) u128 128),Z6714,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4951,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨Z1288,(R (R Z5395 u45 45) u109 109),Z1288,Z1288⟩,⟨Z2256,(R Z5783 u117 117),Z2256,Z2256⟩,⟨Z3619,Z6824,Z3619,Z3619⟩⟩,⟨⟨Z794,Z5073,Z794,Z794⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z5467,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2542 121),Z6012,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3881,Z7038,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,Z7049,(R u1 Z7 1)⟩,⟨(R Z805 u76 76),Z5078,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u1 Z1666 1),Z5474,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6032,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4319,Z7273,(R u7 (R u1 Z205 1) 7)⟩,⟨Z966,Z5193,Z966,Z966⟩,⟨(R Z1895 u45 45),(R Z5589 u100 100),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R Z2874 u117 117),(R Z6348 u55 55),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z367 71),Z4568,(R Z7769 u95 95),(R u71 Z367 71)⟩,⟨(R u7 Z1132 7),(R (R Z5319 u45 45) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2077 u100 100),(R (R (R Z5672 u45 45) u100 100) u109 109),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3319,Z6719,Z3319,Z3319⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z4957,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5401,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u12 Z2261 12),(R (R Z5789 u45 45) u109 109),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3642,(R Z6838 u55 55),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4130,Z7087,(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z5095,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1726,Z5493,Z1726,Z1726⟩,⟨(R (R Z2635 u52 52) u55 55),Z6112,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩⟩,⟨⟨Z288,Z4358,Z7372,Z288⟩,⟨Z999,(R (R Z5214 u45 45) u109 109),Z999,Z999⟩,⟨Z1954,Z5608,Z1954,Z1954⟩,⟨Z2920,(R Z6448 u55 55),Z2920,Z2920⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4642 u45 45) u109 109),Z7823,(R u65 Z430 65)⟩,⟨Z1197,Z5345,Z1197,Z1197⟩,⟨Z2164,(R (R Z5709 u45 45) u109 109),Z2164,Z2164⟩,⟨Z3386,(R Z6747 u55 55),Z3386,Z3386⟩⟩,⟨⟨Z652,Z4984,Z652,Z652⟩,⟨(R u28 Z1395 28),Z5421,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z5822 u45 45) u109 109),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3713,(R Z6877 u55 55),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4178,(R Z7193 u95 95),(R u65 Z62 65)⟩,⟨Z899,Z5126,Z899,Z899⟩,⟨(R Z1764 u100 100),(R Z5517 u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2699 116),Z6188,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4426,(R Z7500 u55 55),(R u71 Z318 71)⟩,⟨Z1041,Z5245,Z1041,Z1041⟩,⟨(R u7 Z1990 7),(R (R Z5626 u45 45) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z6524,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4720 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1222,Z5363,Z1222,Z1222⟩,⟨Z2217,Z5735,Z2217,Z2217⟩,⟨Z3501,Z6779,Z3501,Z3501⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5011,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5438,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R Z2449 u109 109),Z5840,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3786,Z6898,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4267 u100 100),Z7227,(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z5150,Z916,Z916⟩,⟨(R Z1816 u100 100),(R (R Z5559 u45 45) u109 109),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6268,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4480 u100 100),(R Z7626 u55 55),(R u7 Z335 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5286 u45 45) u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2041,(R Z5648 u117 117),Z2041,Z2041⟩,⟨Z3071,(R Z6652 u55 55),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z547 12),Z4930,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u57 Z1248 57),Z5383,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z5768,Z2245,Z2245⟩,⟨Z3568,Z6799,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z746 71),Z5036,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1566,Z5455,Z1566,Z1566⟩,⟨(R (R Z2501 u110 110) u128 128),Z5964,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3835,Z6935,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4060,Z7056,(R u1 Z15 1)⟩,⟨(R Z809 u76 76),Z5082,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1694 65),(R (R Z5481 u45 45) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6048,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4326,Z7284,(R u71 (R u65 Z231 65) 71)⟩,⟨Z970,Z5199,Z970,Z970⟩,⟨(R Z1920 u117 117),(R Z5593 u100 100),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2878,Z6376,Z2878,Z2878⟩⟩,⟨⟨Z387,Z4584,(R Z7777 u95 95),Z387⟩,⟨(R u7 Z1143 7),Z5325,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2082 u100 100),(R (R (R Z5681 u45 45) u100 100) u109 109),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3351,Z6724,Z3351,Z3351⟩⟩,⟨⟨Z605,(R Z4962 u117 117),Z605,Z605⟩,⟨(R u28 Z1342 28),Z5406,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2274,(R (R Z5793 u45 45) u109 109),Z2274,Z2274⟩,⟨Z3649,(R Z6852 u95 95),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4142 u100 100),Z7146,(R u65 Z32 65)⟩,⟨Z864,(R Z5103 u100 100),Z864,Z864⟩,⟨Z1737,Z5502,Z1737,Z1737⟩,⟨(R u116 Z2645 116),Z6128,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z292,Z4366,(R Z7410 u55 55),Z292⟩,⟨(R u116 Z1006 116),Z5220,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1963,Z5612,Z1963,Z1963⟩,⟨(R u57 Z2941 57),Z6468,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z452 12),Z4650,(R Z7845 u55 55),(R u12 Z452 12)⟩,⟨Z1204,Z5350,Z1204,Z1204⟩,⟨(R Z2185 u110 110),Z5715,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3427,Z6751,Z3427,Z3427⟩⟩,⟨⟨Z657,(R Z4991 u100 100),Z657,Z657⟩,⟨(R u28 Z1399 28),Z5426,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2406,(R (R Z5826 u45 45) u109 109),Z2406,Z2406⟩,⟨Z3752,Z6885,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4202,Z7197,(R u65 Z66 65)⟩,⟨Z904,(R (R (R Z5130 u45 45) u100 100) u109 109),Z904,Z904⟩,⟨Z1779,(R Z5529 u100 100),Z1779,Z1779⟩,⟨(R u116 Z2707 116),Z6212,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4448,(R (R Z7538 u55 55) u95 95),(R u71 Z322 71)⟩,⟨Z1054,(R Z5251 u100 100),Z1054,Z1054⟩,⟨(R u71 Z2010 71),(R (R Z5630 u45 45) u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6580 u95 95),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z496 12),Z4906,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1226,Z5368,Z1226,Z1226⟩,⟨Z2224,(R Z5748 u117 117),Z2224,Z2224⟩,⟨Z3519,(R Z6784 u95 95),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),(R Z5017 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1416 28),Z5442,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R Z2453 u109 109),(R Z5847 u117 117),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3803,Z6903,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z160,Z4280,Z7240,Z160⟩,⟨Z940,Z5158,Z940,Z940⟩,⟨Z1822,(R (R Z5564 u45 45) u109 109),Z1822,Z1822⟩,⟨(R u126 Z2815 126),Z6284,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4487 u100 100),(R (R Z7659 u55 55) u95 95),(R u7 Z339 7)⟩,⟨Z1105,(R (R Z5291 u45 45) u109 109),Z1105,Z1105⟩,⟨Z2048,(R Z5653 u100 100),Z2048,Z2048⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6672 u55 55),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4942,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u121 Z1271 121),Z5388,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2249 12),Z5772,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3589,(R Z6805 u55 55),Z3589,Z3589⟩⟩,⟨⟨(R u12 Z771 12),Z5041,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u28 Z1611 28),(R Z5460 u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5980,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3860,Z6955,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4092 u45 45) u109 109),Z7070,(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z5087,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),(R (R Z5485 u45 45) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2596,(R Z6068 u95 95),Z2596,Z2596⟩⟩,⟨⟨Z261,(R (R Z4338 u45 45) u109 109),Z7294,Z261⟩,⟨(R u28 Z975 28),(R Z5204 u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1924,(R Z5597 u100 100),Z1924,Z1924⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6400 u55 55),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4602,(R Z7787 u95 95),(R u1 Z405 1)⟩,⟨(R u71 Z1165 71),Z5335,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R (R (R Z5685 u45 45) u100 100) u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,Z6732,Z3372,Z3372⟩⟩,⟨⟨(R Z625 u45 45),Z4966,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u28 Z1350 28),Z5411,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R Z2291 u76 76),Z5800,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3661,Z6858,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4152,Z7163,(R u1 Z36 1)⟩,⟨Z882,Z5117,Z882,Z882⟩,⟨Z1755,Z5508,Z1755,Z1755⟩,⟨Z2652,Z6148,Z2652,Z2652⟩⟩,⟨⟨Z296,(R (R Z4390 u45 45) u109 109),(R Z7457 u95 95),Z296⟩,⟨(R u116 Z1015 116),(R (R Z5227 u45 45) u109 109),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R Z1972 u110 110),Z5616,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2951 121),Z6484,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z472,Z4674,Z472,Z472⟩,⟨Z1209,(R Z5354 u100 100),Z1209,Z1209⟩,⟨Z2189,(R (R Z5725 u45 45) u109 109),Z2189,Z2189⟩,⟨Z3447,Z6757,Z3447,Z3447⟩⟩,⟨⟨Z679,(R Z4997 u100 100),Z679,Z679⟩,⟨(R u28 Z1403 28),Z5430,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2432,(R (R Z5831 u45 45) u109 109),Z2432,Z2432⟩,⟨Z3763,Z6889,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4240 u117 117),Z7203,(R u65 Z70 65)⟩,⟨Z908,(R Z5136 u100 100),Z908,Z908⟩,⟨Z1791,Z5541,Z1791,Z1791⟩,⟨(R u116 (R Z2715 u100 100) 116),(R Z6232 u55 55),(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4464,(R Z7598 u95 95),(R u71 Z327 71)⟩,⟨(R Z1073 u117 117),(R (R Z5269 u45 45) u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2018 71),Z5636,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),(R (R Z6600 u55 55) u95 95),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z531,Z4911,Z531,Z531⟩,⟨Z1230,(R (R Z5374 u45 45) u109 109),Z1230,Z1230⟩,⟨(R Z2236 u123 123),Z5759,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3530,Z6788,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5021 u45 45) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5446 u45 45) u100 100) u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2463,(R Z5858 u117 117),Z2463,Z2463⟩,⟨Z3823,Z6911,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4294,(R Z7260 u95 95),(R Z188 u76 76)⟩,⟨Z945,(R (R Z5169 u45 45) u109 109),Z945,Z945⟩,⟨Z1829,Z5570,Z1829,Z1829⟩,⟨Z2856,Z6304,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z343 7),(R Z4508 u100 100),(R Z7672 u55 55),(R u7 Z343 7)⟩,⟨Z1118,Z5301,Z1118,Z1118⟩,⟨Z2055,(R Z5661 u100 100),Z2055,Z2055⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),(R Z6700 u55 55),(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4947,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u121 Z1279 121),(R (R Z5392 u45 45) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,Z5777,Z2253,Z2253⟩,⟨Z3610,Z6813,Z3610,Z3610⟩⟩,⟨⟨Z782,Z5062,Z782,Z782⟩,⟨(R (R Z1630 u30 30) u64 64),Z5464,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6000,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3868,(R (R Z7008 u55 55) u95 95),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4116,Z7075,(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z5091,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,Z5489,Z1712,Z1712⟩,⟨Z2605,Z6092,Z2605,Z2605⟩⟩,⟨⟨Z267,Z4348,Z7299,Z267⟩,⟨Z982,Z5209,Z982,Z982⟩,⟨Z1931,Z5601,Z1931,Z1931⟩,⟨(R u116 Z2911 116),Z6424,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4624 u45 45) u109 109),Z7798,(R u65 Z422 65)⟩,⟨(R Z1177 u95 95),Z5341,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2131 u109 109),(R (R Z5689 u100 100) u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3380,Z6740,Z3380,Z3380⟩⟩,⟨⟨(R Z647 u109 109),(R Z4979 u100 100),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z5416,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z5818 u45 45) u109 109),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3690,Z6865,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4164,Z7185,(R u1 Z40 1)⟩,⟨Z892,Z5121,Z892,Z892⟩,⟨(R Z1759 u100 100),(R (R Z5513 u45 45) u109 109),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2693 116),Z6172,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4416,(R Z7473 u55 55),(R u7 Z306 7)⟩,⟨Z1027,Z5237,Z1027,Z1027⟩,⟨Z1977,Z5622,Z1977,Z1977⟩,⟨(R u121 Z2959 121),Z6508,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z484,Z4698,Z484,Z484⟩,⟨Z1217,(R Z5358 u100 100),Z1217,Z1217⟩,⟨Z2207,(R (R Z5729 u45 45) u109 109),Z2207,Z2207⟩,⟨Z3493,(R Z6763 u55 55),Z3493,Z3493⟩⟩,⟨⟨(R Z699 u94 94),Z5005,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 Z1407 28),Z5434,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2437,(R (R Z5835 u45 45) u109 109),Z2437,Z2437⟩,⟨Z3780,Z6894,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4256,Z7220,(R u7 (R u1 Z100 1) 7)⟩,⟨Z912,Z5142,Z912,Z912⟩,⟨Z1808,Z5549,Z1808,Z1808⟩,⟨Z2738,Z6248,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z331 71),(R Z4472 u100 100),(R (R Z7604 u55 55) u95 95),(R u71 Z331 71)⟩,⟨Z1077,Z5275,Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z5644,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3031 57),(R Z6628 u55 55),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z541 u76 76),Z4919,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1234,Z5379,Z1234,Z1234⟩,⟨(R Z2241 u123 123),(R (R (R Z5764 u45 45) u109 109) u117 117),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3547,Z6793,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5032 u45 45) u109 109) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1498 u94 94),(R Z5451 u100 100),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2485,Z5868,Z2485,Z2485⟩,⟨Z3829,(R Z6923 u95 95),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4308,Z7265,(R (R Z192 u76 76) u100 100)⟩,⟨Z954,Z5175,Z954,Z954⟩,⟨(R Z1839 u52 52),(R Z5583 u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2868,Z6328,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z363 71),Z4532,(R (R Z7704 u55 55) u95 95),(R u71 Z363 71)⟩,⟨(R Z1126 u94 94),Z5313,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2070,(R (R Z5668 u100 100) u117 117),Z2070,Z2070⟩,⟨(R (R (R Z3259 u95 95) u123 123) u128 128),Z6715,(R (R (R Z3259 u95 95) u123 123) u128 128),(R (R (R Z3259 u95 95) u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z561 12),Z4952,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u28 Z1302 28),(R (R Z5396 u45 45) u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u12 Z2257 12),(R Z5784 u117 117),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3620,(R Z6828 u55 55),Z3620,Z3620⟩⟩,⟨⟨Z798,Z5074,Z798,Z798⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5469 u117 117),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2547 121),Z6016,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3882,Z7040,Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37261 ok37261)
