import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s18079 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1044931881713664038) (lf 155653) (lf 155653)) (lf 129205167055019) (lf 122610245001371) (lf 125354795368476)) (node (lf 1695879) (lf 105015642841239) (lf 131407277777063) (lf 14228602964)) (node (lf 7895918115861830975622) (lf 125908377247941) (lf 132507124760752) (lf 11811553316)) (node (lf 6509830173) (lf 7584096337) (lf 3187075) (lf 118756651335692))) (node (node (node (lf 1409392645) (lf 127557845778480) (lf 1409392645) (lf 1409392645)) (lf 96768634470540) (lf 122610245099727) (lf 14631108648)) (node (lf 14027071633) (lf 12550824107) (lf 1080992019110461608) (lf 125358016593996)) (node (lf 119307280507017) (lf 1035945575865442438) (lf 3293449) (lf 5682263782215928414216)) (node (lf 12013887651) (lf 14698586323) (lf 1917067) (lf 972862191839690772))) (node (node (lf 6198790635083801870468) (lf 7583703085) (lf 123710025179345) (lf 125355869110316)) (node (lf 46731190542357) (lf 140200551866551) (lf 132507192090799) (lf 131955757547606)) (node (lf 120409073868947) (lf 129207314768067) (lf 3490121) (lf 6494001586253917896712)) (node (lf 127005875364007) (lf 119311307415701) (lf 100065759117336) (lf 7674566195271317061658))) (node (node (lf 112710479093893) (lf 12148170915) (lf 15772442819) (lf 126455917625396)) (node (lf 117110136348821) (lf 14161584323) (lf 9372026984762097385646) (lf 131956697071716)) (node (lf 10805813389) (lf 112713499443340) (lf 3514795) (lf 1071975467697684488)) (node (lf 97318121824393) (lf 999917878962176198) (lf 15704719384) (lf 792724797103849508)))) (node (node (node (node (lf 1204357) (lf 972874287944171562) (lf 1204357) (lf 1204357)) (lf 8633913991695816810634) (lf 120410617757850) (lf 17046929436)) (node (lf 7600842271574581133446) (lf 104465887019158) (lf 127008828350631) (lf 15033909344)) (node (lf 1253401) (lf 1026937276964839618) (lf 1728691) (lf 114361021104176)) (node (lf 123705863954585) (lf 132506252353743) (lf 774702708119928856) (lf 7305703363693911605260))) (node (node (node (lf 10000375941) (lf 972888583340376132) (lf 10000375941) (lf 10000375941)) (lf 12819243183) (lf 140202699612319) (lf 15704850472)) (node (lf 10134659219) (lf 105015911211163) (lf 131407411962059) (lf 17047322700)) (node (lf 119307817394313) (lf 5436399625) (lf 3162391) (lf 972859992011096072)) (node (lf 55528357437477) (lf 14430134467) (lf 8486204919017992585240) (lf 7674566191972782178324))) (node (node (lf 756688309946753158) (lf 132503030849705) (lf 123709958062288) (lf 17047060524)) (node (lf 83418980840616371656237060) (lf 140200551833759) (lf 140203907735759) (lf 15436824678)) (node (lf 8043618171440365453450) (lf 8634058123378647646346) (lf 3391829) (lf 7231916385199915925512)) (node (lf 8486322024707295297670) (lf 118761551593620) (lf 8855355973274968883224) (lf 118757993512992))) (node (node (lf 7527046280383705464964) (lf 12282388627) (lf 23891583044) (lf 12483739702)) (node (lf 7822230220957885309074) (lf 15235342531) (lf 202317723713616) (lf 17047535718)) (node (lf 10805829783) (lf 14966989007) (lf 3424613) (lf 972858892767887372)) (node (lf 96768366002312) (lf 999917328870719638) (lf 92369446043676) (lf 118758664650788)))) (node (node (node (node (lf 1335435) (lf 7305793455477668479024) (lf 1335435) (lf 1335435)) (lf 26941055131685) (lf 123710025195727) (lf 94569274638376)) (node (lf 9731940489) (lf 450613) (lf 1044962122311188646) (lf 1917114)) (node (lf 1677910025) (lf 8412670172895966150788) (lf 17114710206) (lf 14497218640)) (node (lf 123705863905425) (lf 132506252353681) (lf 11543863340) (lf 1044942875085275148))) (node (node (node (lf 73735) (lf 972891882009526342) (lf 73735) (lf 73735)) (lf 16040452267) (lf 8265145767599913156766) (lf 100067101294636)) (node (lf 10403111059) (lf 1532061) (lf 130857656139946) (lf 1144039663905570900)) (node (lf 972861642219094152) (lf 1663051) (lf 3309863) (lf 7305631303900850290696)) (node (lf 88858040197222780681601030) (lf 8043744303020015894674) (lf 8264898033328603856920) (lf 972886381095862292))) (node (node (lf 1400971) (lf 132503030800529) (lf 123709555343520) (lf 112162266251316)) (node (lf 117108525670547) (lf 1144019321196232862) (lf 140203773485263) (lf 125359358771296)) (node (lf 18143888236557) (lf 1495239061920104516) (lf 3539285) (lf 1044931879700398088)) (node (lf 22542605918217) (lf 122610110882003) (lf 117657945423896) (lf 7305793446681575456800))) (node (node (lf 1302673) (lf 1482805) (lf 127558718603460) (lf 14631223350)) (node (lf 1237015) (lf 1613893) (lf 202317723467824) (lf 81373255860236)) (node (lf 12819095707) (lf 16040714443) (lf 3424615) (lf 7674539165976971395084)) (node (lf 1044931881915957384) (lf 123709622493337) (lf 100066027552796) (lf 127555160375332)))) (node (node (node (node (lf 1597603) (lf 7674737344151785357360) (lf 1597603) (lf 1597603)) (lf 1351106279510409228) (lf 140202833862871) (lf 139650460352552)) (node (lf 10805715081) (lf 434201) (lf 128108608659625) (lf 117661435084876)) (node (lf 88520954929301) (lf 127008023109831) (lf 3482023) (lf 5682227753418909384712)) (node (lf 1008894837687255184) (lf 8855446076609906966672) (lf 12214951990) (lf 972859992816402452))) (node (node (lf 1630343) (lf 8781505959783715651750) (lf 9371950412022486253726) (lf 116559775957036)) (node (lf 14161240211) (lf 102266662387868) (lf 1957999) (lf 14631485526)) (node (lf 120407194837147) (lf 120410282221763) (lf 3522881) (lf 747672307484622856)) (node (lf 100617059377319) (lf 186922681532436) (lf 8855211858086892765208) (lf 972885281718435862))) (node (node (lf 80999653353768227677749252) (lf 1080961229026328720) (lf 15369789603) (lf 123157382692916)) (node (lf 99516071190661) (lf 401441) (lf 9372026984762366017742) (lf 131956428636256)) (node (lf 1279039888305586188) (lf 112713566560397) (lf 3318163) (lf 1044943974328483848)) (node (lf 3288670245) (lf 122610110881943) (lf 123155503644696) (lf 7674737335355692335136))) (node (node (lf 1433739) (lf 12148162708) (lf 196819964190790) (lf 15704965174)) (node (lf 118209782161559) (lf 55531042086981) (lf 132506789224625) (lf 108861046964236)) (node (lf 14966841503) (lf 1712209) (lf 3457393) (lf 7305631306099873546252)) (node (lf 102815948431523) (lf 123159866687640) (lf 14631010332) (lf 118761215098916))))) (node (node (node (node (node (lf 286725) (lf 972885282792177702) (lf 286725) (lf 286725)) (lf 129205167022243) (lf 122060489244874) (lf 1144039660147474460)) (node (lf 1433759) (lf 100617327796375) (lf 128108608413863) (lf 14362820694)) (node (lf 7896026202252887867526) (lf 117111747289221) (lf 132506722107568) (lf 13288128548)) (node (lf 6509830169) (lf 6510223377) (lf 3219847) (lf 127552744357900))) (node (node (node (lf 9463472261) (lf 1044942878440718398) (lf 9463472261) (lf 9463472261)) (lf 3288719399) (lf 140202699612375) (lf 123156577386536)) (node (lf 14027202705) (lf 12550758555) (lf 128108541542568) (lf 126457528238156)) (node (lf 88520954912905) (lf 8486466157489704943750) (lf 3244301) (lf 5903624711100845686792)) (node (lf 15235113123) (lf 14295916739) (lf 2080907) (lf 720657306655916052))) (node (node (lf 684626317392527492) (lf 7583703081) (lf 123710025179297) (lf 126455380754476)) (node (lf 46732801155093) (lf 140200551866543) (lf 140203907735783) (lf 17047404630)) (node (lf 6862900449933387776138) (lf 8043708269824413548682) (lf 3391821) (lf 7305658325498614562824)) (node (lf 6715398561535624495238) (lf 118761551708356) (lf 12483493912) (lf 972865490777276442))) (node (node (lf 112711552835717) (lf 12148170899) (lf 15772442787) (lf 15704948788)) (node (lf 117110136283269) (lf 15235326147) (lf 9372022478413690945710) (lf 17047519332)) (node (lf 720662262378037388) (lf 114362968211596) (lf 3539297) (lf 666609713080860684)) (node (lf 128104984289447) (lf 999917878962176150) (lf 131951596797976) (lf 891803990382395428)))) (node (node (node (node (lf 1335429) (lf 1044931881982099498) (lf 1335429) (lf 1335429)) (lf 8633913990596238000266) (lf 999919527894007962) (lf 7527046293573482151976)) (node (lf 1187857) (lf 100617260679318) (lf 131407143297191) (lf 128658162794596)) (node (lf 1677910037) (lf 954875284410613892) (lf 15168323762) (lf 14496956464)) (node (lf 88521223381137) (lf 132506252353741) (lf 10201686040) (lf 972874285930905612))) (node (node (node (lf 13221601413) (lf 972891881875308612) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 140202699579599) (lf 131952670539816)) (node (lf 10403094675) (lf 855786745484361882) (lf 131407411962027) (lf 117661971955796)) (node (lf 720660063086346376) (lf 5436383241) (lf 3293463) (lf 1044917586049024008)) (node (lf 55528894308389) (lf 14430134419) (lf 8855139800492854706200) (lf 972865490374623252))) (node (node (lf 106507) (lf 97318390276241) (lf 123709958062240) (lf 100067638165556)) (node (lf 86321931657363) (lf 860289795624386718) (lf 140203907735727) (lf 1917146)) (node (lf 8043618172539877081226) (lf 8634058124478159274122) (lf 3424597) (lf 7305703361494888349704)) (node (lf 1384489) (lf 188022797295686) (lf 112160387203096) (lf 972870988738150432))) (node (node (lf 7527046286980976582794) (lf 12550824099) (lf 23891583012) (lf 112162400469046)) (node (lf 7822230218758660702340) (lf 14161633475) (lf 202317723713584) (lf 16108044400)) (node (lf 12819112095) (lf 16040730831) (lf 3506533) (lf 693631310845132812)) (node (lf 127555161366694) (lf 123709622509781) (lf 94568469331996) (lf 127554757672996)))) (node (node (node (node (lf 1597579) (lf 7674728336952530599984) (lf 1597579) (lf 1597579)) (lf 26941055131661) (lf 140202833862875) (lf 98967321215016)) (node (lf 10805715085) (lf 450601) (lf 1071984270166769830) (lf 16107651184)) (node (lf 2214797333) (lf 1026937276964839556) (lf 17114579134) (lf 15570960464)) (node (lf 725166411895472272) (lf 1080987069898670284) (lf 12080701492) (lf 972886380558991372))) (node (node (node (lf 1122439) (lf 1044949476047454278) (lf 1122439) (lf 1122439)) (lf 12819226791) (lf 9371954918371161194654) (lf 128655344107564)) (node (lf 12013723795) (lf 1482925) (lf 130857655943338) (lf 126458065109076)) (node (lf 972865490711134344) (lf 113813212455107) (lf 3522861) (lf 7674566185375712411656)) (node (lf 96218610196643) (lf 1744981) (lf 92369177608216) (lf 972891878654083092))) (node (node (lf 1663115) (lf 797232803100295312) (lf 15504023779) (lf 116560312827956)) (node (lf 117110136283283) (lf 516145) (lf 140203773485231) (lf 1144039664710877280)) (node (lf 15944730714125) (lf 1495239061920055308) (lf 3359063) (lf 972885280778911752)) (node (lf 3288670247) (lf 119311441748167) (lf 14630977560) (lf 7674728328156437577760))) (node (node (lf 1433745) (lf 3557072917) (lf 15571132642) (lf 123157516910646)) (node (lf 84022336846697872777953286) (lf 5704884293) (lf 132507192074449) (lf 87970325725196)) (node (lf 14966579355) (lf 14966972615) (lf 3375473) (lf 972862191302819852)) (node (lf 127555161366664) (lf 123159866687700) (lf 12483526684) (lf 118760006991908)))) (node (node (node (node (lf 7158066364012550996100) (lf 972886382974910512) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11879686315) (lf 123710025162911) (lf 112161460944936)) (node (lf 11879456905) (lf 335897) (lf 132506789404841) (lf 14631403596)) (node (lf 84122774184073) (lf 963883583311200390) (lf 3178761) (lf 5903588682303826657288)) (node (lf 11476983971) (lf 1080987069898670224) (lf 15704998027) (lf 693635708891643924))) (node (node (lf 79790579942186610048679940) (lf 1450033) (lf 193520556818512) (lf 117659287601196)) (node (lf 7748434236364146507923) (lf 1564735) (lf 132507192090855) (lf 123159664394326)) (node (lf 120407060603027) (lf 129206375243971) (lf 3547567) (lf 792708304429416456)) (node (lf 127005875314855) (lf 119311307530437) (lf 94568200896536) (lf 720660605190799386))) (node (node (lf 81000834017446539126980612) (lf 1080961229026295952) (lf 15772475619) (lf 8486529193584326639668)) (node (lf 117108257235077) (lf 175926021586976) (lf 9372026984762366017710) (lf 17047486560)) (node (lf 88521223397517) (lf 114912724033677) (lf 3408225) (lf 972891877848776712)) (node (lf 26940786647049) (lf 122609976631447) (lf 8486529178191163850776) (lf 972886381901168672))) (node (node (lf 1695883) (lf 4228309015) (lf 196819964190758) (lf 131953610063926)) (node (lf 118209782145171) (lf 117111747289283) (lf 132507124957392) (lf 114358605185036)) (node (lf 1318945) (lf 6510223437) (lf 3506545) (lf 7674566187574735667212)) (node (lf 129204227498147) (lf 123159866671256) (lf 8486511165991677591580) (lf 15571025956))))) (node (node (node (node (node (lf 286739) (lf 972886382303821862) (lf 286739) (lf 286739)) (lf 6862972516324592599178) (lf 122060489244826) (lf 126454307012636)) (node (lf 1695903) (lf 105015642742935) (lf 131407143526599) (lf 15705260218)) (node (lf 7896026205551489900678) (lf 125907840311429) (lf 1859795) (lf 1769508)) (node (lf 88521357631641) (lf 123709085573325) (lf 3416479) (lf 972870987395973132))) (node (node (node (lf 10000343173) (lf 972886384317087812) (lf 10000343173) (lf 10000343173)) (lf 11879702699) (lf 122610245099679) (lf 125355600674856)) (node (lf 7674638256168252833928) (lf 105015911276715) (lf 131957033582760) (lf 15705145420)) (node (lf 119307817394325) (lf 5436399685) (lf 3195157) (lf 972858892499451912)) (node (lf 1017911383730471075) (lf 14295916691) (lf 6198808653873847435288) (lf 6125039689778361270292))) (node (node (lf 756683911430455428) (lf 97318524526761) (lf 123710025113761) (lf 15704883244)) (node (lf 46732801187861) (lf 140200551866527) (lf 132507192058063) (lf 15034171488)) (node (lf 8043492070650799079562) (lf 8634004080183119200394) (lf 3490125) (lf 972868788104249352)) (node (lf 8486285992611741450374) (lf 118761551708308) (lf 7822338305145354944536) (lf 1044942876024799258))) (node (node (lf 6346382602072256233604) (lf 12550856883) (lf 8634112179769926238370) (lf 131953475846196)) (node (lf 6641530511650192507012) (lf 13624729795) (lf 1974385) (lf 15705358438)) (node (lf 2214846487) (lf 14027448523) (lf 3375461) (lf 6124985642184786214924)) (node (lf 128104447402121) (lf 972895731106496662) (lf 17046896664) (lf 127554489204772)))) (node (node (node (node (lf 1597573) (lf 972881984525680682) (lf 1597573) (lf 1597573)) (lf 8633913991695749628042) (lf 1826911) (lf 7822194198753371848744)) (node (lf 1140957193) (lf 104465886920854) (lf 1071984270166999238) (lf 15302344804)) (node (lf 18143619768329) (lf 1026932878448541828) (lf 140203773386943) (lf 15570698288)) (node (lf 123705863938201) (lf 123709085556881) (lf 774711504212951080) (lf 1044931879968833548))) (node (node (node (lf 13221666949) (lf 1044949475913236548) (lf 13221666949) (lf 13221666949)) (lf 11745452199) (lf 140202699579551) (lf 17047027752)) (node (lf 12013707411) (lf 1532085) (lf 131407411765419) (lf 8486529211176512684116)) (node (lf 7969714099905612644488) (lf 180325276237892) (lf 3440925) (lf 5903651732698609958920)) (node (lf 55528894341157) (lf 14698569923) (lf 85772107743256) (lf 7674611227969055965204))) (node (node (lf 1155211) (lf 132503030833321) (lf 123709957996704) (lf 12483723316)) (node (lf 99516071190675) (lf 1144019321196298414) (lf 140203773485287) (lf 16107913328)) (node (lf 1286173) (lf 1679437) (lf 3473749) (lf 7674638242969750470664)) (node (lf 26940786663461) (lf 188022797295638) (lf 116558433779736) (lf 972874287273082912))) (node (node (lf 7527046286980775231620) (lf 12550824083) (lf 195719848296484) (lf 116560447045686)) (node (lf 7822230220957683957892) (lf 15235375299) (lf 1657386792661942320) (lf 2081002)) (node (lf 14966595743) (lf 13893198023) (lf 3539301) (lf 6125012663782550487052)) (node (lf 1044931881915957384) (lf 119311441764505) (lf 8264952078723155656732) (lf 891809487940616228)))) (node (node (node (node (lf 1335443) (lf 972885283463266352) (lf 1335443) (lf 1335443)) (lf 24741897609229) (lf 123710025195679) (lf 100066832859176)) (node (lf 11879456909) (lf 450585) (lf 1071983720075411622) (lf 2080954)) (node (lf 1677893641) (lf 6912925767) (lf 140203706269886) (lf 1900760)) (node (lf 1008894837821505688) (lf 1008921229322190992) (lf 12080734260) (lf 972891878117212172))) (node (node (node (lf 1237127) (lf 127557845958726) (lf 1237127) (lf 1237127)) (lf 16040452263) (lf 9371954918371161129118) (lf 12483657772)) (node (lf 14161207443) (lf 1482909) (lf 129207784521898) (lf 131955623329876)) (node (lf 972865490711117960) (lf 120410416455883) (lf 3522869) (lf 972865489569316872)) (node (lf 100616656707747) (lf 22817710148) (lf 7527046284777389129752) (lf 972865490508840982))) (node (node (lf 1155085) (lf 1080961229026328744) (lf 15772459235) (lf 117659824472116)) (node (lf 86321931657349) (lf 516129) (lf 140203773452495) (lf 126458870415456)) (node (lf 18143888187405) (lf 114912724082885) (lf 3408215) (lf 1044942874816839688)) (node (lf 26940786663433) (lf 119311441748119) (lf 8486511163792654336024) (lf 972885282389524512))) (node (node (lf 1695889) (lf 169328347742228) (lf 15369781444) (lf 125356540198966)) (node (lf 100615582834835) (lf 6778626117) (lf 132507192074417) (lf 9395535884)) (node (lf 12819095703) (lf 16040714439) (lf 3408241) (lf 720652908609404940)) (node (lf 96218878664867) (lf 1008925627905638552) (lf 116558702215196) (lf 118760409694244)))) (node (node (node (node (lf 1089541) (lf 972891880533131312) (lf 1089541) (lf 1089541)) (lf 11611234445) (lf 140202833862863) (lf 116559507521576)) (node (lf 14026940553) (lf 12819325099) (lf 132506789388457) (lf 8412724216084984234060)) (node (lf 119307280507029) (lf 1035941177349128326) (lf 3211529) (lf 972854494452875272)) (node (lf 12013854883) (lf 1080987069898653840) (lf 1523847) (lf 6125012668180596998164))) (node (node (lf 92919001325701) (lf 3288703017) (lf 193520556818464) (lf 14631141420)) (node (lf 1220629) (lf 105015911309487) (lf 140203907735787) (lf 125358687682646)) (node (lf 120409073885339) (lf 129207314784459) (lf 3408201) (lf 891787497707962376)) (node (lf 100617059360931) (lf 119311307530389) (lf 8264952076524132401176) (lf 6125039693076896153626))) (node (node (lf 112709673787525) (lf 1080961228892078224) (lf 15504007363) (lf 125356405981236)) (node (lf 117110136316053) (lf 13356277955) (lf 8855513644349823500462) (lf 126459138850916)) (node (lf 10537361557) (lf 114362968260804) (lf 3440993) (lf 1044949471886704648)) (node (lf 2751766537) (lf 118211661586583) (lf 125354526933016) (lf 972891879459389472))) (node (node (lf 1302663) (lf 3691307031) (lf 131407277777123) (lf 17047142454)) (node (lf 118209782210711) (lf 125907840311491) (lf 132507124957360) (lf 15570468884)) (node (lf 2214830105) (lf 7583965261) (lf 3252619) (lf 972865489837752332)) (node (lf 129205167038635) (lf 122610245066955) (lf 123155772080156) (lf 7305703377987562766374))))) (node (node (node (node (node (lf 1138821) (lf 7305703380186586021930) (lf 1138821) (lf 1138821)) (lf 8633859947400709554314) (lf 122060489179290) (lf 15704752156)) (node (lf 1695919) (lf 104465887019174) (lf 131407143526567) (lf 1786042)) (node (lf 7896026205551422750854) (lf 125908377182341) (lf 1859763) (lf 1900580)) (node (lf 123705863954589) (lf 132505178595533) (lf 3383707) (lf 1044928581433901068))) (node (node (node (lf 13221568645) (lf 1044943978355015748) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 140202699612367) (lf 126455112319016)) (node (lf 1812111379) (lf 105015911276699) (lf 131957033566376) (lf 131955086458956)) (node (lf 119307280490633) (lf 4765294601) (lf 3227925) (lf 5903633718300100444168)) (node (lf 29140078370853) (lf 14698602707) (lf 6641530511643681980440) (lf 7305631310497920057364))) (node (node (lf 756688309476966532) (lf 132503030849709) (lf 123709622460577) (lf 131952938975276)) (node (lf 83417800140907063963435012) (lf 140200551833775) (lf 132507192058031) (lf 15302606948)) (node (lf 8043618172539944263818) (lf 8634058124478226456714) (lf 3375445) (lf 1044926382142177288)) (node (lf 8486322024707362447494) (lf 117112082825364) (lf 8265060162915189489688) (lf 972886381498515482))) (node (node (lf 7526974222789667537028) (lf 12282388643) (lf 1876069) (lf 17047126068)) (node (lf 7822122132367603810436) (lf 14161600707) (lf 62129856716849) (lf 131956831289446)) (node (lf 10805829787) (lf 14027448519) (lf 3391845) (lf 7305577262904345001996)) (node (lf 128104984289417) (lf 999917878962077846) (lf 8264898035527627112476) (lf 891806189405683748)))) (node (node (node (node (lf 1204363) (lf 972881984928333872) (lf 1204363) (lf 1204363)) (lf 1417261) (lf 123710025195735) (lf 1053936882079334440)) (node (lf 2214731785) (lf 855784546461073558) (lf 1071984270166999206) (lf 15436562534)) (node (lf 2214797335) (lf 1026937276495052932) (lf 17114710238) (lf 14497136710)) (node (lf 123705863938193) (lf 132505178579089) (lf 11275427880) (lf 972885281047347212))) (node (node (node (lf 882786900221427845) (lf 127557845942340) (lf 882786900221427845) (lf 882786900221427845)) (lf 12819226795) (lf 9371954918371161194702) (lf 98967589650476)) (node (lf 14161191059) (lf 1532077) (lf 130857656139978) (lf 125358553464916)) (node (lf 972865490711134356) (lf 180325276221448) (lf 3473693) (lf 7231844327605877866504)) (node (lf 1368103) (lf 14698569875) (lf 1144000077459849240) (lf 1044942875622146068))) (node (node (lf 1269899) (lf 132503030833297) (lf 1013431976446263456) (lf 8855355988668131672116)) (node (lf 117108257235091) (lf 1144019321196298398) (lf 131407411994799) (lf 2080986)) (node (lf 18143888236565) (lf 44535388921869) (lf 3490133) (lf 972874285662470152)) (node (lf 2751782949) (lf 188022327394326) (lf 8412679151501408124952) (lf 972881983854592032))) (node (node (lf 1187979) (lf 6863008549520194945170) (lf 128108474425541) (lf 117659958689846)) (node (lf 7822230220957885309060) (lf 8338874188302428700867) (lf 1657386792661942320) (lf 17047617648)) (node (lf 10671579287) (lf 14966972619) (lf 3359079) (lf 7305604284502109274124)) (node (lf 127554691580040) (lf 123709622509721) (lf 98966515908636) (lf 118759067353124)))) (node (node (node (node (lf 1597587) (lf 1044942877501194288) (lf 1597587) (lf 1597587)) (lf 26941055082509) (lf 123710025162959) (lf 12483625000)) (node (lf 14026940557) (lf 434217) (lf 132506789404901) (lf 116561923440716)) (node (lf 2214797321) (lf 127008023044291) (lf 140203706269886) (lf 5460866824533992112136)) (node (lf 1008894837821505680) (lf 1080978823360118928) (lf 12214919222) (lf 5903633724897170210836))) (node (node (node (lf 1368199) (lf 127557846040656) (lf 1368199) (lf 1368199)) (lf 16040583343) (lf 9371954918370892693662) (lf 112161729380396)) (node (lf 12013756563) (lf 1417373) (lf 1071985919098699946) (lf 17047388244)) (node (lf 1269787) (lf 129206509478091) (lf 3408193) (lf 1044923083607244808)) (node (lf 127004935774371) (lf 22817710100) (lf 8412490000317058220056) (lf 1044923084546768918))) (node (node (lf 42334217805837) (lf 8855234388183685070992) (lf 15369789635) (lf 14631206964)) (node (lf 117108525703317) (lf 4228259873) (lf 140203773452463) (lf 15705309280)) (node (lf 1279039888305635340) (lf 114912724082829) (lf 3424599) (lf 972886380290555912)) (node (lf 2751782921) (lf 122610110881991) (lf 8855446045267516456984) (lf 1044942876427452448))) (node (node (lf 1302667) (lf 12148170901) (lf 15571132612) (lf 126456051843126)) (node (lf 100615985504407) (lf 6778691653) (lf 132507191877809) (lf 96766418878476)) (node (lf 14966579351) (lf 16040845519) (lf 3441009) (lf 6125039685380314759180)) (node (lf 129204361732267) (lf 119311374647448) (lf 117658213859356) (lf 118760543928356)))) (node (node (node (node (lf 872488965) (lf 1044949474571059248) (lf 872488965) (lf 872488965)) (lf 11879686285) (lf 140202833862815) (lf 117659019165736)) (node (lf 11879587985) (lf 12819325083) (lf 131957033582820) (lf 123158993305676)) (node (lf 88520954929289) (lf 1035945575395639430) (lf 3227913) (lf 5534689829625983565832)) (node (lf 15235080355) (lf 14430150867) (lf 1523851) (lf 7305604288900155785236))) (node (node (lf 92919001391241) (lf 62125695672361) (lf 193520556703776) (lf 123156845821996)) (node (lf 29139004497941) (lf 105015911309471) (lf 132507192090831) (lf 15705227350)) (node (lf 120409073901723) (lf 129207314800843) (lf 3424585) (lf 118756382900232)) (node (lf 127005875298467) (lf 117112149942421) (lf 98966247473176) (lf 7305631313796454940698))) (node (node (lf 112711552868493) (lf 12282405043) (lf 15504007331) (lf 1144039661758087220)) (node (lf 117108525670533) (lf 13624713411) (lf 9372026984762365821102) (lf 15705342052)) (node (lf 88521223348365) (lf 114362968260748) (lf 3490145) (lf 127557845450760)) (node (lf 3288670217) (lf 122609976533143) (lf 126454038577176) (lf 127557845647392))) (node (node (lf 1433735) (lf 105015642841255) (lf 128108608643239) (lf 13691732044)) (node (lf 6715326495144419672198) (lf 125908377182403) (lf 1085498367650955440) (lf 96767761055776)) (node (lf 53328528777241) (lf 62128917192781) (lf 3449251) (lf 891789696731217932)) (node (lf 129204361715875) (lf 122610245066907) (lf 8486529180390187106332) (lf 972874287675736102))))))
set_option maxRecDepth 524288 in
private def p18079 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1341af495980f601bc1cd49578832112a4aac4bd0a01254e2b3846a8efb054c3be4951845a066c0e2494f81f20e7c1e183e307ca0dcc219494d8342068c285406980d20adc033439981460e624a5c16b0111252604f894782da02224a2c3750641250e0b589408ea3005c49d884101cd1d1e3a3875103ae20023a3c1d303be1d1a242c3a712210f5e1ba850e85d30f5c174850f090a0c724a0c229059524fe028822f011124f620c82cc92771174285493982de02c4083493786e60c82189c36d062509760b882a9045e0b2a12ac25d00e6095249ac397089924ce2b7856492630e9c20240ef8156050a074c0ef001203a2497c3a107850c4e172831c86130c24006831280d3025c034492d80560d6416f830a9257141c23a492987420f12493c3a1078d2496282847292470e7c1e2492184be09e248fc33d08112476180847492370e2c228491981f20a2248bc455095d245619e8402922703e41f683e2922304f4202490f88b2006a486c22f05a1242e06f83c69213116422b801a848f0e84201410d848e0432483c8ff0899241628784cb0992022447f890387221132480c4cb011123fe0c78187011123f611b84dc91f705c428948f983fa12c247bc49d11eb115423941578302055a479c36907220222478c37109b923be015806691db06c404782df06c522ee05088ba91d7116c25748e98046019a473c22b09ee23961b584dc88431084471c3a7080523860b780b10285233e04d8027119d237e1d3840f080523760a181470172100a451c4631145236e242850a91b308a412c48d785d20b9c28548d58ae20c2a469c367063923461cf83c2919f079c02248cd8992143a465c3730645232601a81750111231e20c8512918b0abc16548c389a2143a460c45508e122fe25e84b2917b021c1ca48bb888a065a45cc179059522de1148179068d148e0bc8522916b116c25a48b38136160a458c4bf011122be0548106915b15c418748a786ee229a42ec2dd0635149e140850a8a4708dc42e40c788aa12d202cc059018e149c29148ab86e60c6a453c50d114d22a600c830c914f08dc270458785ba0c8a2c2c2cd0b030b2c11b850e8aff0584032457d812201122b8c2e305c2142a2b4c4190a1d146e04c8123004a16020b2c0a10729047e0af811e809700942c1403b8066146a000c1650001000e0258002806300c401d4059809601622b0c57f0ae1155e2bf85568a7f15fc29f45438afe15a229dc5850a85149e2be85268a7314ec29c45358a7614d2299c53b0a65157e2b0855e8a9f15842a745458ac215122a0c5610a8115be2c3856e90e70144439486f80a221ba438c05110e10d0e029834280db01340364069809a01a20e1c03703850d1602983448693014c1a441c9806e07220e2c0370389071e01b81c6841b0144106420580a20812103c051040d08260288208908f0144423420b80a2082a18ec039063903fe01a80fe820b00d40824107806a041a024c0330091019e026806680cb0134032406b809a01aa081c0350205040601a8100828b013c0a24143809e050a0a4c04f02910c7e01c831e864300e4190431b80720c6a432c2e510c920f601b883c914b008c04885828a5305a401a81190a51228e230801a823f024c0c94043806a047c04c8042864700e41914435886a10dc450c3a70811227e25e8514909b0dac1af4849802e00241874045806601122acc0f5017514c602888488a57009c42645218462138a28dc49b00890d2e01983ef00850d1e051822386d202220d8c053068d04361278088811f014c1a5405b806e089c044400586d210e2001c01f00b50006086808f03aa088c01880010ab214c40d880050006146a000c0310a4214ac000489d8456138a44dc09504a5226603882528a3f147c291489782e20a3a020c07100fa01022a4c5850a9122560dc8286912706ec1434579812615e2448c36b0111223e012804690cf0244433488d8132064a28fc57d0a3d219e026802300c903ce0128866800300ec00080f280830094020488b80a60d940444579809a057c2bc45838066010a2c0c0330081051e02781468a5302a407f451b81e600ec29485810a3514962c1852491130144444486380a6218a444c22f041115e60148064808f00cc02345198a3215e2443c027109d052e027814a859f0dcc22442cd859e020c1664885898614420cec19d033e142a441c0f905152206050819690ff05e41688087086d152e2ae854b076d21f61cf83ed10f7035c1e24879871e1402296c52d0a9715fc2a54877813e094a1e5c3cb0a8e154e2c3855290eb005400b846490e7068c118820690e308bc102486f845a081a1cec33d06b90e4e1c98075073921b60048017061521ae3c782171029214e172885290d302a40724867806602640918042810301ec040801a90cb00e41b6831a90c70dbc1a54861855e1a4a42fc4fb0a0608ac42ec3770111216e05783b083330abc3414195833201c40ca485986d20e6a42bc083032d215604f825890a7014c1b683429097014c16f884a90a30d9c219c03905ba0c72217c433010a10ba427c033013a0112426c033013a010a425c35506ca0d0a424c2310411211e0cd82048acf16142b348458a12210e0dd828a90830e8c1d2801a907f0904278483d833608b40e4483b86f620e234fc37d07021a7a41cc3150659) (ReplayFast.packedGroup 6 0x2a4e1618a9189961442547c38d070a0222546c2990bb12a2e28589a588ba2692544ca3f0035298617d83c694b3296453045d38ba6195a543c667150b0a4433e43a9875224ea339c6730cb12a0e261898709fa22dc27d4a81941219424fbc9f70cad15b62a0856a8a6714cc2b64a7f884e0cd42034a7d86de10c253dc0190761259e09e89669053235c191478f8a9e11b21a7c2f3105620a41a7878e86a30df41a84a79846a070a53bc075086d29d604283948ae70c5441a43998732028c0438258887715cc21d4a738752142a2b9c55f0af513ae12084ea88f711ec2b7857294e30dbc1a24a6f85e60ed2536c00b00320c2a1edc3db0a1529ae01381ec890b108c2424a6988b211d252bc29114ad299e14b85b294cb0da419a835c94c70dbc21b495f809a014c037807b12bd29862df82950c9529061e18a41078d297e03a843094bb09ac136801a94b711640d24a5985220a642e04a57852e18524f7c9ef06c12956112820694a7021c2184a518a120b041444a4f85be0d12526c1bb08a61264247499988b2114c4cc46f580ae1bd21a4c2df0691292e0148064887b060421e4a49849207a2523c1bd057a0a324ecc9d90cc529160228132913b227427d4a43844e13f22e9c2990ba5290606b83f8947f117c2854a3d805202540324a398a0a28e251dc49d08e128e60df8494931b0e844c6415780ae055a51bc49d08ed28d622c847294670a443184a31836e117c0d2498d878624a416f898c945f09941554a2d837626ea515c2970c4128a6162851293931bb433189ff1391243e23b8473060a243a513c49d0a05227644e8502944b09941454a238106064a510c38b0899287e1c58448943b14241554a1b871613ea50cc251049202222dec18102fa16f250bc379097214024c7c2eb131d23a624b88e8942b0be42344a138146094a508c2ed05be11d24fcc30b08e914d64fc865284eb15b429a82748ce70a443394a0f93e617ba506c09700cd282e176846494130a4433543e187d20f8407c83fa940f0a5c30d4a0588a6125c23949d786ca275a501c3af02821012500c365068927fe160851293fb099449d49fb85ca0db41a249f9852219b2311c2970c4527de148867093eb184c149864a93e70a5c2f449f186ca11224f7c08f06ca0d8a4f6c2990bb9242e06785588b2f0c0c48545938b2e164a4f5c17105a127a614b862a8bcb0a642f249e7853217820c2c18501112796160851693c7043428043b98772153e2a7856a93bf0dc411889de93c30bb416f847093bf083400c808e93bb05bc058814493b70afc14449d9852e18a24ebc3710a01041608281328b2f0a442cb49d5843614024e9c31508f1274617b83b4939f0c6c24a455b818a06042ad83b6939b031418a87b093970a4433a49c9852219e24e3c30508e927160b38088938708c427f45a78306169a116c23109f9066e0cd822d0419253e06281810f5522ee1f6894e80970274025482786f2209a3bcc779106901a604b80688afb05b445d4003811a000a05cc1730171008e011857c90e712ac4394847845a211a0d8c1b1068a0e8416f83c693830c341e149bf827a101a4dec377046202224ddc265050d26a604a89a88aff024c2bf49b98a0e1242457c5090515041608288af0269265604b806a8f870dc411884ad09b91df621189308ee71dcc3be87c28e4b1e5c394810b0e49209e194882691d3114c246425b8136096a3b7c75f0ede20d21efc3df051502e605c89948123024447449b7804a02a408d80e6936b0e8420249b382e603ba4d5c50b0ae2269622f801a90df066c43741d5934a07544d549b18a1e0b4226dc461067612ba26cc4d9010e136a4d7c02b00c91e6639281110f31160e01385828ab715242ad843e935b0ec4285477382aa053c3b94827904e0cac41949ab83a21fb24d4c21f04a51cce23887318a0a0f1a397c72f0e660c9439847d3856205123e8c50907d11efe0c0843e8ef30c9c417476f865220da396c7d106521f4a391c4a7094a1c8622984748e371c6c3df81530ef11c6e0aa814f0edd1c6619e84ae8e2f1c64391871702a21c8238cc7190e36054c396471982aa053c38c49a7835a11b24d2c7e303b61ff24d1c1810fb51c7e087871e8e4f1c9c08587228f2f045c08a81110f2d00e601c80370986124a4d0c037006a0b04132828e933f141428481a4933b083415782069337009c023499981020c724cbc2df068526561ff814a838706740e14993856201920adc09302b601924c8c3a9131f0bb4285498d805a0c324c5c29b0532184a4b8c30708e905760ae80ee90a30dc425482ed068914a620c8569118e0fac491895712e211242948281073e0f841e188db10a1262601b81c5002202224c3c4c30a1d26161cf850a930703e44c0c3a708060c4c1f4497f85ea11a24bec16b127d25ee19e836092f315142b5452d88aa07dc258415982b214b41dc497787e224a24bac02b00d922d602980511169150e2a1857692e7014c027840692e30e7c20c83e292df12ec27e492387d6248a3b1c7a302a21d8a4b6c053009a0e2c1af496b80a6013c209840692d3014c0278967874210224b2c39f07da0f1200fc01f006111f623e850a92c7114c28544ed8a3213b2205c053009e0e9c211840a92c3014c02888be92bf0e6c1af495d8b320a442ca477182aa053c3b8495b80a6)) (q (ReplayFast.packedGroup 6 0x9c022426f95c20d0c137850a8b63062422545a58b4a060c0be85e68b4b16c40c085a48e4f02dc0a141138f2e044c393475586520c943aa47a388a6130c3d1848c887f060421f4b9b80ee01bc0cb47739736141458e47698ee61da258bc301163d1eee03d8b168f4701ec00984c30ad20c6a3cdc50709191dde0dd81f08ec71d8c3cd47758eea1eec0a987a28ecf054c3bb458f973e163a38dc71b0ecd2e8603c807705952e7e14b8594973b014402782c1145d2e6e029805109692e661e0830e96eb116c5ba49d5897a275459c426f8032005c1374b978376093424d81ea8e630c04398891c972b005c1d685a9881216a42014b9380a2014c0634b918846143a5c7c49510ca12ba28fc1e10255000e28f800291df0d6c4774b8d839207a25c5c42b11992e161c88b84818717d406185ee8997132c27e4b89929213ea5c3c4c709f92e160c884509707129c2474b8188b62dfe26684b0838712540e1827f0a15070e11981c296fb0b2408042eb85d60ff40474b7b850e0a2c0ba8ac1130a04025bcc2c114592dde1d083c5136710244d9840296eb133424648a9801622a25b9c02900d92dc618083c2965f130c24b8b2f09f525261bb894896df0cf44df4b6d885a144a5b5c49d09f52da61bb836f11d52d9e03f89aa92170e84132814112152d961cf80f907c9244e1cf89129247248c1f58b63805a0f0a1e5c3cb07691e2e22d878a96c302ac0578404900312ec475476d82aa053c3b647e589b213741bb85128f4f08c410647a586ce0c823d0c7a1039e076440047a18fe2074c3f2479f837607aa3cec4490142112a3b3c79f0ecd1d963ce87648ed31da43d081510f551e7e3d381510f3d1e763ce81510f49069e0d381a90cb91ca608781170e512d7e4a6820496bb05c415488dc96b70dbc4cb4a4f85c60c32434c94d10e11c7e0388085072d0d961b28a4e8bf7050c1b6c00906d916a60b981428227044c0bd87970e3d0db600b830c80930274024416f8bf6060c2d440b1816205ba191c02510d10b961b682e506452d6616f8a709697114c5a54b57882610125aac0a902052d4e11a81c693e310444f8840296a30dbc1a1454389d2150c2344b4f8a1210125a6c9d7097e12ba5a5c49908e52d261a08402968f08d40f548e38846238a5a2c677052219825a1c16702852d06028804d04421632219c4830865088e04e803302f2088a59fc09908a1068e1048205034612ba59ec45509612cee25e84fc967312f4258453d8a9214f2416c32710592cde06e83f293bf12b44ef475180321d4259ac41908992cce016886d01cd2cc626b8510965f261c2618885092e22dc27e4b2d805a0c2a595c41f08992ca60508890964f0fc41e242db84820b6a480c4c912012c9619a8402929308ac4a44b238826113226fc07300ea137a590c4b1108e125258fc04d00a60d8258ec04f00a610223bcc7790ebd2c6e4f58288963303ec1f28acf07c52c5e027805300ee10d44b94b1581ea0a2a589c49d08e5203e1828a368b17162c14c85948f9f115c17f847085a70b4c40782d90f9d2c16582847695732ae4588c49d08e611543764b0f860e28da586c50705112c2e22c8b09836a0692583c0f705a12c16185845708e52c0e0bc82d081d700b40754b0182d6058a573c45915cd2bfe132888295fb035c0c683f10896058c05c83c4940f281c3284afb9456195a57cc25f12752ba62608af10a01202620789308fdf115423a47e9862a1b0a3c5c4bb09611e160298ae88f031e04404878b042a1fba3c0c7810422085c3c247818f02084c3f44af786d210da57ac06f00f2094a551c13b15452bce1d3850a942328441a24115810e0452578c225045612c2577c225040929d60388a7482df05bc080496f892e25ba44cc08311311e661148252822b01d4129410b8f320454085872881ff05bc05880fe95db0e542804aeb82e2052a574c2df00352b9e005801913f12b96508834295c708bc1064ae185d60d0a56fcadb078d2b76145828702ea040256dc50508e92a560388a9495b3189c14b866095af184414b862e95ab03e44418ad385122b4611981c494c7298c20444e3846e138a567c3730639206612f850a90270d0448b474d8e9a204c193881895970ebc09d8acb159b29c42044acb880610141a2813b01012b2609c8404958f01fc2854ac59566142a561c12b07ed203632a82970c3d1fce40787f304222032560c28b157f02d42854abd80e601c41684abb896a13041024ab9856a2aaa559c26104c6006a03fc267156501f601b807f00f92ad655a8500956f05dc09943d587aa142a55ac07300ea138a559c26900352ac61b48394955f08d40e24aad846a072221fc37b087d188e31186589557199c14b862c95530eac134850a953b210400d80d10789299e1488668931703e414642d58a120a1a169c2d305aa1f322e0ca9d1316299a2d9c5c105260a542d945c18b820a6c30a4aa78c3a0a5c329418b82721022056c0ad015e142a0c2c18b03092a960b582d094af0dec52b407d806a01f4168828c95470ebc2024a5785e620aa4faca5713e923b61d6834486670d7c476833310c52a8609e8408953f0e2421c4a9d931616fa54dc49f03d917962f28666953306b40d58610952f0b7418f49118832261a435c41312211fd614c86528a6721ac3fa42198a66086254ac0750871) (ReplayFast.packedGroup 6 0x14241e344eb80d2058a03ec4a10e8d00de25c84ea806b00d4156859c806b00d401b85931342289403e49a19342167239dc1d30e7529e622d84cd092920b638c85051229209e21389b48ebb015c1bd82f506a51d563aa875d105a20ca3cdc5070a12124453c879a8eb312bc25a823116bd1d5641387550eb11cce1808732938b050415c47a985922db23b5c2c117991d8e3b58762829f053c0a981510f51053e378814f0ef51dd602789c48ed71dd40aa814f0ed5314e4178835064a20da628c81d05b21f72323c3fd06de2b82121c23d0486191a627c25f051131362858c4b875e0eb400d4c498cea0a4c31240598bd20a4c2f8402180420162623c5110871311631582410c21010608d80a9008204020b6c45102da1122621c3bf10b53106289844b0142112247cc79708e907f60fe837111f10d4617a8350987f00fc0c880a4987b0e4428045e38bc60a6433249bd88c607ec25847d38fa60aaa4c8c84711120a1a05dc3af01750f9602889bc854f05c41538726854b11842318bb684df0f945a880f908c2264425882a504dd029e280850f013a2ac202cc0a702a601624a4c5111292144a50ac38b0a060d7c04a89ae85f30be41dc8a14935f0d7c4d7835c987713d459e4b6996d210c229ec3b50a7a0cb25b8c1fb08c62c2250bc4130a2520e601f81e88adf2f8c24a456596e2141448e4541862a15942b5856f0a8211e450b8838987306d40f74c3784d2156261ac2b7055e17ca619c1fb1863118c0d24c2f897a143a612c24d093a23dc27e82b7093a28dc5138a3511dd24b661282af0d0d0f5e10e8475125a12d218ec2dd07ae0c72616c39f12ca0fb40af8bb705ba0f0a615c49b007130a622a850a9767093423b84fd146a23d451388ef91de2eca4abc4190a26255c49ec16b0b0103f620d80fc86cf013411042cf86ce0b3a048c0910441223600b800d01d916fe15b888c87cb214c57083e48b0b24f42c240c390da1e5a046c07905a1007e046801e81831e740c9844a817f16fc06180c1017e194a2dfc5cd0b5a03142df4c278c9a0a642e14a8d951a1962612c2b7055e0ba434a49e993d21992611c5ef053216b2610c625183f0a5c32e4c1d914a266c0248362982f0e2c28142e9874e108c5c8877d181e3054201837111c20ba41f4440f881e305a60ac3a7084630543be45218a42088260dc36d0b5130662eb81810b55305e1d38931182b23841f14c13907a072411a8b3c90a321442014c11852e185a607c3a708461df4289850b02e21c9a1ecc98107b223844984c0d897a2e42600c5dd053219725dac50917690f5e21583d6977f0214043807b14ba01fc1654bb7819e036c00d4b6781ea2d9a050c0a118011e8e24b87a2972b0ce45ca4a83802a2a0a01cc03911092d960518bb695f30a1457c4acb81462efa191c11b0645057e1f68b6480cf057c0334923873e248a477c09711dd1d460098750958309a45604a8380122b2a01cc0391505266622b8998945310a45144ba984ce28fa53ec40114f92e162008862904b2ea45c2882497b7141c5ed483b81ba25922b6c56d1075302e21388cc981306fc0d24c07862a0f2a43dc3f110f530161438289180727745dc4c0186d61faa5ffc3ef07cd153e2a7846897fb0e8c3c38a6097f702541994b85970a20c25fcc665052219ea5dbc36b176d12de214840702e2145a12ec089084e1344203840311ba14144f2851704ba12da5fbc4cd11d52df61438b7d05152ece5d9822097eb0cf44d983af01ce00b4014897a97e712d4257823109c12e265c48502973300b45cc4bf1840606925f7c289051608cc13e4bed846607224c1c42313052fae21183a712292fa65e18505123d2f9e45184b496a712045a94be5883a13542874be391ae0c6a5f0c00b002a039a511c073144522b601688ac97bf024c0354bdd805622b22c0c5810a252be60ba823305952a2612f8af9151128360148a0c80cf024c014806697b7235c18f4abd8376220c4c580f915fe142428383e307ca2af41b98179062e0224563822917b300f40f44bd7882a2b225eac33d117d2f4e2318bc297a3049c0254219843211aa217c42f179f05e44424bcd897a1442265c2490995276e07b826513b522c626088b097970c0c1e34bc984be036413c49df84be220a4a3c221055e277c1af4787802e0034072478380a60dbc4a34217842e1e343c182110f0d29f60b98a7c970b2ea41958756949f245c52784ae90b32e8c5c280888f6b028c42c47298e521ed25e3c3f9078910de0bc843683fb07f425a4bc58036118c1018bc3867a12d25e0c35d06c2252e04b80649017141c14347eb846e252a10bc217101608543f84217842e084c3f54b0182e22c025dfc22b09ee096226cc4d909c20dc425a4bbd813e04d213ec19d0389000613e80009123028c4484bbb895a1e9a244c4890a15121e243850a97730abc43782aa9473099c51c8a3e912308ac4484bb789ee0e6a5dac94d04192afe0428071073502ce0598abe806700cc04d808897670abc3d34bb182ee0402175c36f05d52ebe07b828886cb0d541b24bad8112240446683690a012eae1288503013a07ca5d4cba90ea60ca44154ba9864a0c9c3ad47fb8b960a6432841db83b61fea5d3c1f3038d1ed639a81110f6903f607e83e2974b128c27d4ba3883a23325cfc0f907e51e5e01680ec8bcf))) (q (q (ReplayFast.packedGroup 6 0xa9e28482a716ad0c4601683108b8b0bdc17a85c48bf702142fd4cdb8a1615c41df8b2c80c301840174cd9934a328a5b6c50914c209846488bcb14e524f649e8512836f06dc5b64c6b8832113a483c41317ca143c26b8906974f005c1a24b6d83f2069247ec8c711fa15a23dec42d0a1d1db609f84088ecf2e9c0f847658eca1db43b387bc898b0b145b64493910e11da153c413054e144a0a5c14b0272104c2c04485890a31aa18cc4c50632124a529c08314a52a3e17f8a8e99af05dc2184cd5948231c41f8885890a3141420988511449024604881f299a7092c668c03f03e52ebe1648bae999f2cf406384d10685333605680e69997141c5f74bff9756022258cc0f917fd2a461d58b1894830b1c548487b90f62902664c07f003603d406580ba998f2f9c2014cc590823302661c45708b2324265ec5070a0a2fbc0548101010605d465e4cc1976e2c9a65fc415089923be51a847711ea23ba50dca1b182e0e2c5028cbf06e223d444e4cbf8716087c1af49c392a22abc2584225840e08944e14a43838a2abc5214cbd88b2071440545d581ee0afc146416f82de05f40c085d499770eec2854a7594e22722440ca75110132e61838908996f0bf4238490f88ee0bf44874cb5995e0d8a659c7cf06021ccc2388cb188b22eda657c38f070e0222638c2c918e102e615880b895532864044838f0a0521d643a8aa8995b0da427d4cab936a0dbc6524ca9834612ca653c12f0266009442745fb924e17ec4da4ca5874226ca651c8410a1529de0388a7699430e842854c9f96c6006a64ec8411565326e07b828c99330b1c04442bd857a0afc0444c97875a0ebc1a28b43080d1d460068750916f22dc27d4c9181c632425fdcbfb078a0f0c17d8bb697f70e8c4208bb706060f225eec45f0a0a11745db83c491db09944dd88ed1771240e481808892470d745ee835e89172fec60b43e789160f9a248c92309212d8e5b183c491a321dc2284491861a2342247c50507ba12420a4c48f0926117445540ab8156052264ac1910fd5324e20c8bd49923034c00d4b1584d22c5205dc13b0175215e42b8854991f2f9c5444c8d95822b72645c8410e5532261f588d0990f0d042574c85929a082a641c26502ee05cc5dc828e99030604570c0570de5214e59d88530945200625e845b15c220021b9c37317c52da620f85b0885f261c2178b6898ff0fe449447d9897a13ea323cbcd0a1e191c3ec4c7d899a116c5708bf698f71f942884bd597aa143a5bac4cd16e931e65e5801a87b3108c1ec4c77848a092c0444c75889a1c7c2c04b7589b60c6c5ba485780e6215a639c51502d626c2575c075010a064a215c42b0111052e575814b18e3107c2894c6f867a259a598c2c7166131364c68246989714c4444851698830964114822b0a2d2c062c08b010a2522ce0f788b303d52bf60f781eb004e22ca2b7c1eb006607ba275c5050a1215ba05ccafd10f6035c1f8818d07921144225802b06b602e427543e5812a01aa01ac03507c91dd601a8774985b00d46264be7806a312a5eac03518810a9601a82a4977f00d46164949806a25225dbc035176d2d9e01a8b66975b00d45df40a1806a02825c4c0351711286601a8a18965f00d45f34783806a1e0a483c035120d269601a89a4951700d45454abd806a2af2562c03515892a2601a8a8890b300d442c48b1806a22c2445c0351115224601a88908fd700d43f54ac7806a2eb2559c035158d242601a8908953b00d45974901806a24020c2c03503091e1601a8784951f00d454e4905806a2412539c0351565297601a8a8e80ff00d403f49ab806a2972487c035121d268601a89aa92fb00d44be4751806a1d4249fc035127d043601a810c91ff00d447f48f3806a23ca291c0350a4522de01a88b6868f00d41a3485f806a217a044c0350111006e01a801a908300d442049198582231a230c46114e523b6058828890f30994160891884bb104c5ab88ed080d07de01a84bd12c20cf45ea89a1182a12dc0fb810d10f2097260ac4bd067a2f540d1822f1799268601a808700ea02144d043d987b23052636c0350a260b244824c6b874e231c5eb858498d312f45124c6791ba101a632c33d17ed318e57a84fc98c3141c13087a7979a21c459c457f841a1e9c117851081270e2c50f84510666024c2bf89af001a218a590c45b16412b864328b2093c700d45d188f313c5191e11781a30c8e21a23ecc8bf0fb22ce2429c8850986116c40088c310a6191c24d81c294f7005453d48c396ea214c5fb464795c2191c4614b298546247a154c035123e050448a833d05522f9c2598523071e017602e835e959725d43f746ff806a2ca456586fe914f229c154891e914f0cf45e184b308b6229a5b7c91516de14145ae4c5f806a2e4c22a8c5f0fdd2d7619e8bc316ba101a62fcbc3060a080c1508c4c969300d46258b49003512a62098505080612a45124bc5806a0c3448f81411789317628588a3806a228a62dc3f118b300d4209896b1882289262bc3ed125131560c88b22944b104c287454b8a9610f24d0c33f04b924c626985108fb311845a840ff87ee24c407f89808f6f133428747378826112a395c2fb0785016e051805a822f02a408040b381660402088c72b022e1eda087c111021e1cda2cec3270fb1153e17b854f13a1164e26e850e878f) (ReplayFast.packedGroup 6 0x17740ca829500da20740be8aba82df05fc18a816e8b970fdc2e545d983922fb467445cb86120bcc4174295852a18c20bec17d15c116b663485ad0b770fdc39b45ad88262bac64b825d08062e9c5a1414f829e1f020f6c443127901b62dd85cb0b5a32042ec406b87ca219c035806d03da01cc00581c89743006c03c8ba118f5019e0338a0d08a114ce1798b730a6619125fac531111214422a0c6e50d7e150423445c3832a170c0818bf485f318dc31c82f90c81322e59687ee983708144388083010e134c60d4c87840a21c44398083010e306e623851697eb0fd43924b8f82e6144a564c429159122e645c850e96d3097c68b89208bb7134426988f71726031c41e8b6900e200fc08385da96d326bc0448b690735176e2ed813296b711e44c249ad8ae226b21a1c5090eb20b7c153834316b602142c04b7b8f0a0814269891696ef09444d74b5d836a2b725aac0e319163242597c28502652c2645884b085df2f9c1774b0389ea12c2527c013061e2c7a415c84710e22bbc415828c880b27ac58184049197006c1a08b2e902b343402888a3190e006a0d1c921179a258425e8a41055a097c5e480dd019a343440a884710d2068c00c888313660ec2000cb55100a2f844b084bd18d23054617819507ea10a421388cb143214041ca8a4f00012afe218889e93672584617833f085228644c6c83901111e9e15684bd0f4e09e406c8127019a34344238a4904091e9e28387a6912b0b1c44a48f191462054285801910b520ae4db81e8902b228c00d898f095e12d42698204869317ec1a481f2900732944c78caa8fab248406e80e3056a097c3dc8c91036a1f0e24f88b28f730bec4c78bc08ab3156414482c9028d1d4e451850b16f606d4420471d92d21c72397c25f17ea09e2396c45b171d191e3238729942e31c42098a25058e23c4633464784be31c42098a2512d612a46338c2d0f862c222fecc591a2903861d080e11365177625483a119bd171625e86468097104c2548b5d0a250006184804b0e52200c3bc85dd09f2171419388150ea600043dc4295852a16ea0c1c98d16ed05f60be81830bf91c764518ca0864f1cd43ed83270fa91676397872d065616720dbc45f036d1ad635a82f3105506c60d88c1a8b93172438e4ab79162338a431c27904c2089a42ac8051a110ee61dc846884b32bc412c45db90aa07a2167c2cf0641173e2e783150bb5041655b810488f30c1c43140f381ba0f040798478947b0d8c1b08abf013a222a2fdc86700960d8a1a4ca3d04b2028c1b141b186922d642fd81b09a33041c0954c1398262f645904d1788aa336c3f74d15855a1a52556c0a5011124ce6448aad03d511e6025845088d711e4499846a88bb117424644f18a1213c2270c07300ea1382644c22b04b12e361ca81650d5f00fc09a46a1813a1de234bc03f032204ca177c34105dd0bce34b82f30d5d089e0f9822703dd0bce17982f70d411a5e17a82f70d2d2c863f787850eb11e5604180710f292aee14a866a94c7020c460849f0ecd293e03981c891fb1e1455d8a4e8923005c24848c1810601c412c481d852a17c23cac25917191c5e5ca87bb003512461a085a88843298c20243eb867e108216ec3eb19120b7424846a78eaa1c5c3b7469f8d3e1a9c1bd86d88b9317243ca4811894a230238bc3c1166507460e887168ecb15a41b588fc8ec70cac19488108e9f116c4c2460f8e8e085c30745d7894a11ca2dcc35d06261d522dbc74f103a0ca440d45b5905e20dc195875e897712ec59043518b6e16e41a885b483a31d8c0e887648b930ca43c945c78b92175c1be85c690cb21944a289168b930dec1c085c89a270bec4af8c909373079c0f089b88d6b1a7c35386b514ae1b62688c4d90961343e11882049a1b12c425980531145342e0168ccc8e7f1cfc3fc83290fed3426016830e8fff0c2441247458e8a074c0eb874e8e8b1d140ef87fe9007200c3a24111928a0bba087c10f02212566417875f0ef20cac3d28836900b005c00680e69007200c1938804921f0e4c4ac890e9a0f0c6c41247e1810e311a3a4c1df03ba075c3f043258e920c943a5443b870210ea682c61f062a189a0e1c47f038513c628382ee82ff174435d817f0bed10ee21d84f09a0708ac26e49d185ee1e3e3c789d09a030df467fc2f30a7933f618a853c99f728645134cf998e225b4520885899ef31c46798413144a319c1b8834504ba33d600b814299e70b0450b4c5598e22f945988a5d18aa0222678c3a1159a0b7c2044cef84ca2e5403f493b9276269455941498376261c261849b029133b60a5825c99d715e4032838d08a133a611a8510962f2c5c398891d019e036c484492b925609e21e3c3c704f1339e1bf883e99270fbc6494ce588a630b2671ca190a013386037807904b1337e153850a8917122c42f4acd87422b344da4cc388a6261259ac72308ed193e1bd864e90c70bfc53940df90c62722068c0df01a2242234ec56911fa0dac5758b348b7b0c4c471442d87021a72215c42d0855089e11381c88b4f16f42d341f9908207e44cf4c83923a2c5c6618730920f25ac4834bb3893a2eca15fc2bf19050c7618e8a96996f0e2c1b14c4385c2310a3d1c7a315392a0e00b8a8295ab115c65b4a61874629822f6c25f15a9169e2d385ec995732941a2808501de32aa66ec24503d5)) (q (ReplayFast.packedGroup 6 0x43e10b810f0b111546216826304be09dc1d88c5912c6310c3904277800210b41d8888f04c631c4069810118b209dc250855118860e8c1a54277885a098c63883b101a6040462c85511886000413b455184c6097c0008bee87630ec41fc4495800232f21d8c26304be10b41de850b0002095407180d30762116c51f896319b22fd4253844f809a085c2c843b1885a0004069826318e204041de825f17dd003e007801307610dce261898706e612520a7c14f089d15065c983248a7f31c41dd8b1f094630742dc853b888229741638512842306543a285a50c221f243e582110f9908ee0fb823a8a4f1494218825300f62b1a243c001090d14960388a5e890f121c557451d832a16943ef44ef955e11e65688510869f1d141a7446b97be2654228434f8f022d04305860d11e60d3a216c92104c50f1e3db83fd17ed0ece434893116bd0d46252834b8ef2234c2da434986d60da428a43478bd2186c02b8610839b07543a181cd0e95098e156826280fb095403e434389e602944804331897a1cb2197c87702c5036606680d900350cb61008088864b134c268808885df0a4c33b42e789462cea170c00108aa2e4c5ad88108577000425342958f42188213bc4a508ed096660a825884c7000430b82930cd109862be8b8884b312f422a8b3d122e096419f8073072a2ba212ccae7040908ee25184bd167613ec08a889901461e6455f41ff810608120f6c4a500030ab468a80010d0e0ad417441e796fa034c49041b192d6289462a84cd19ed068e22d84cd0a4e125417383b08003000468a82b318fa1a420bec3a118fe25a451f8c9081e7167416c874d0ec60c92000c2ad0001022e52e835e80030ad4000403784be3232000cd150566000200ec1170515000600e80010d0e3054348401d856600741748686803b007401b8bc904be00043438b950c8e022c05e80cd01ba167c2f986350d261a24079801b030215440da8539050e0aec16d4151935a11d2045c921006f007404580cd01b202f400081510d0e1a442cf86350d2603cc19e88a30a9a12bc28c803681e70edc340408b8116007424f827904c2176443181eb007e03ca0a8c0dd04f214245b68b2712bd022e00e80011906022c066868702a21a420b7c0cd01b23164209896b024a2424226847506aa319c47d840682a31154025833d0e320fcc2ed408b800209e449585090a0e098413182fd060a2c845d0401d803a00040be808b0d0e1cbc348408b803a00042cf87d4803b022c00e817d02a2127c1fd871482a315a446389570b0a01c4531849f0696002c499408b803a05f41cf849f0116038c45980e1833a1762045c3c704f22bf413085d8803b05f400e808b07ea0542045c01d02fa022c34380e105ca065424f83f902a605bc41a401d82fa007424f83f70e2903ce64488d90a2100760be859f003a038c3e1849f0002068c1e08a9701e62d5453181f30ede06cc1a380c0834717ec1a481b3044d05f6000869119061fbc22a8b9305fa0c14666827902ab141c4e38a7282a7127c1fc87de82a3127c38a414f95d6288c26e8c7280030ad4000410386fa10b2000c2ad000101b618a846a80d7097c56e40019a2a00041ec868680031a441598000806312f445c8bcc8003000403580d9006201b40a781a316d203740bf406d8062000403580cd01b201b425e89611a1a2054451883d03fe26cc257406d8062000403580cd01ba0364036817f08aa1fbc6458a6d05c22c82036c06d18b102ae17981028063000403580d901ba033401880ab16e60c2417985c50207127c3c8817d0f8a05443eb812502462562018c7ef006229b45bd406b924205540a98103000201ac0f681b107e60bcc1848c0b06422e3436f882518a6079c2a041038206054a0aac06b02a607b40d8815502fd06c61d081b1124d07b613c85090a0e098c23a85a905be0d145ac83710a1d054e342806b924201aa0a7cc690c8d044e177801a80d701ac0a7811302a605fe18483f307261ad2035c15300d6055603685fc80d700040898153029e0acc03541538566318413c406b85e60c2424f806b0f5e1e440be815502a61f5c3e28189028d05f62fa854f0c01053e08982b30002115447b87ef11ea09e41a18a6d10da14241f98c1304b2079c5de411385660004089814f07421244493892911520c3401387a7093e218a0a7c2b304f21424283826102f9044e3f78b9308f209e2036c41300d90006000869082070a9c13c40c985122ec4289408b84f214245e3401d84f20f1c13085d9093e2bf2000c00104ee0074000826304be098428482b318c21a1c15385a900a60d0400d817f0fde009c2e140318fde333c16f80c6803b0004131825f020609842838509039609c41d981ed054e12444b48195056609dc1e385a90036176463082f112ea11e4198801d004e0e4c089879503d2171c0a1823b15de096419684b1011612e427785750aee0a5429d853f06a20cbc018851d0a4a032437882150f5903260648771029d0cb60ca8c19029e16aa14ac5750aee159c29f846d0b9e0cb20f6c00104ee000413085070a120acc0becc1b0eb212c41e384d1132d01b60f68c74800301b4343817d04f205fc2d683f512c22f841598b73017a30bc0008427085220ac50c878105f105fe24f85ca82fb1fbc599827880db1a1c159896904f22dcc06980e30ea6) (q (ReplayFast.packedGroup 6 0x6fc49080d900de03345e4808101f201f400081271732129c1cd875507a6122203cc2630082007403c800e80fb15a420c83ef07cd01e622989df037e097c1d4883b12422f2423980d9090211d42b4895f11a9003e0208263003a00044908bc9019a0acc12a800f00fa06fc4238079089e323a03cc263003a0acc12f80411792248406e80cd00f20aea03ec263003a0acc49080cd1792097c00082870516046c08e807d015601343a287810b1902ae12f89a5151206945f3407d91120f1c1d9400f84c6097c00e80411792248406e80cd175e01f40df81c1015602f400789a501b226b446b845d09aa02240578263003a02ac59b8920801f01ec0078431090e143a05ec2b300fa211c020847f16fe1a12055c263003a0acc03e884704be01045e4892101ba033403c800104aa0aec227801d0082098c49080dd04be2f2406682b300f201f415d8be50382211c0008255175e26944788089135a2f8c05580af8d42314a055c1270eaa252c10b864480fb098c12f801d00822f2449080dd019a0acc03c800104aa0a1c14581a305761e84314407992c6114c0a88475078e23540d8899112be302467240418082098c000825f003a03e45f783a70d0d0106000807d0082098c12f801d1242037415980a9015631640578b9500f222b41a88867147902be03e801d04c6248406e80410002254405740ab84c6007402080a90566097c5d7892101de03745e4800100fa04745f783ad01560fca057c0010566095405e84a116e6085c17c40ab8e52012c1868b73015502a649080dd000202a457c8511155e29ec0ce40a984be00046278bef14f62b4203ec263003a010400089211792033403e85d680f301e40de80d880fb067c484807903890106131825f003a0a2c2168119023a0004159825503da208416c87de806f2424616401d855a0acc00e82e9006e01044238b810d09010615980a90082098c01b801d04be000421680af1222261c1fd888f10aa0f7c01c882509f201f2057c0a9085a000402080af085a02a400e8263006e097c14580fb01ce00a44db80c90a0a2f8400080410182082c12a856908fa183a064c001003a00dc054842d04c6097c40c8d0b05161c8c24740af87f6129c05740c188b613345c140a984c6007401b825f130a117c3a783a90aa210b2049c7811681010600e826304be00dc6618453008210b201bc093006e00042168be109dd024e0008037003a098c12f8985073e067c243847880fb06543a285a5064d00de01b801d07b21a1201bc263003a00dc5c58a410f5210b412f800108c2258425e808900fa02a417380a3174901f612f898508c6324201bc2b3006e10b400e807d012600040f680af84aa223c3a3851c812710643b2814e80fb00dc0498001085a223c03e8628812700dc216801d01261a741fd4093803a098c12f8001130a14a406980e31906266444784a5121e1a9a01bc42d003a00dc17480010942095414a4037803a0b84054401d855a098c01b8a41085a00040498be1003a071444282c9056608143c5803908fe120c666888f07ee001c0578d0b195e2092057ca05100a0c4441284f90a6500e62618c63007100761598101085a024c5f0826304be02bc13183f5085a097c000888f0422226400e409384c600dc520842d04be000406980e30182320c15987b916fa032442382c915f2024c087898702fa149a087c2b304c6097c07187b9148200045f781c504760ef41d083bf0022149c4f78caf119a219c68340938566098c12f87b9000225b400d81bf033e067429f8ca11672024a060c42d04c600dc12f810f01821d4408b81bf0aa10306216826304be00dc087880301a629040008117038a004400c819d077a0efc1598b73018206540a982c90a4e143c447834b03b713d41a1415384be0322060ca41000231c45d1888f018223cc683411784c6097c0f3410f81c6034c38e82b30b890406131810f085900de159803680d71e04322403780d600dc4238b81000218a414d85e0806f0acc01b40419a1611d201bc263085a00dc5f0825f00020954057810107ea0844020828a815f081443880ae821f097c080cc71003902be080828e8153115468587ee80d7098c216803717c2097c000806b038a2b440418117051101ae216800104c6097c03580af01522fba035c06b04c500de15980368203020c08b403784c6097c21681530ea20404087817d006e12541d881db077e14146048b1f192100de131842d076204040a9810f03b614145bf8847006d076e131825f078628fc689410f84c6097c21681530ea2043c00081db0a0a0e8413b8551037e32322a8c5a11921125629882091112312c04187e084ef129c46141db82a6098c21680e301a6097c2858a8b08b616820a9c10f020206541d8800104aa10b425082770786266c0a988210ebe076c2d2427780020e8c1df888f06a1043e216826304be0ec42b2810f12c60efc390410f885a038c069826304be043c38e8802821f10b4131825f021e142c6218474821f098c24a842c82030ec4000826304aa10b407180d304be316463880c10202107444782770aa2159c6758be3094e2dd43bc876f17ea310c4d08445021d159e2a8826304be10b413b875100020ec444780d318e2040462c825516e6159c282857511862fd46048c9100de064c08745758aa20aea2b3c0e31381) (ReplayFast.packedGroup 6 0xea2230cac9148205246058089030a286401f812b03d20a0c14285710a162f3423243d385621a5212bc0a301120e2412b42d1858223b213bc9830efa06ec5bc8b15084e050a0f5c26707a506961f88cd507162fec48d8a1f02da06444d7836f0f0610e44bb82b90232291a08bc1eb03de043c01f83c511b20b52087c1eb03de0c8c01f88d90519010e1f88bfb036a099c1a1847917ba0a2c23e80f714ba2ea40da82670516002c0d28117021e2de413b88d903d2010c22841d5874211840ea89fd17522eda0eac3a108c22f2c132893a822f045c11781d507520b42098c451153e112a001c1dd000502f605e8130893306e412281f0892b31c429d4491871a017c1258c3e89030fc46388bd5083a12040dc8cdc891f0b2465740fd8036210407e43e387ce33bc44a8baf011100be01e802e81fb09a407a80cf0ab102360dd83ef01f2262c57f884507c603f420c808d1579122607c83ed02662e6c5df44838906127a243ca41084e12f458a8ac7137a143c40a8524890706ec2138be51662120652e808918ee017c61f447f8baa03dc1468aa5026511f60438237139d11e60dd889305aa099c660446187422e545d48bb718f10cee126842c805f018c06d8303005d044617d84db0676044222fc84108ba09a407a80cf163630da22ec8410036317417d84db067625142784433897a25545e6850f02f232ba216ca4103d2109c01f8ac6884f0b2464d43f5858226ea1b3c05106cd063e00a826716b9061e04f877482c3061c0c7816106be014c19b8ab687d30cec00d413b874231bc19e8597123e04ec451875887cf0e841efc42716490f7619e8139080d0cb628c832c87b70fc422843d794c20e844938bcb17890cb619e839d12f62c7c1bc809709d212e441684b70966109c19642a992c212f40fb87190a0a0aa45e643d3836a220a1e8c92d05710f1e25e856884570b1c0dc8511045607a21dec3ef18d50ece63883250a1e144420e8c9885bb0b740af43b185822214262887502890ea626681bb0e590e9663884bd12c229044f1850e873f06b437a4397813a0e5a1b9c3a109210d4600b8a90869f21f443d411788be045a1a1c3a30e5509be1b7826e864f013c481431188aa0f5a17cc97316910aa615482e9914e2dba170c16713690b6667a8a0085771334288429b84ca29444b1429584ca0b041588ca118090a3e4b483a11565073657983a7039909de03a84df09d5054e502849902a606ec52681ef01363222131c785198d097e17f830712d201fc54189091941096628788e50899090e4b483a1144a285c209824308060b1c1b888fe8487289450b8b23058e239211dc96b08262412108c7ef08aa0c1c17f807f0ea60e94285420b862a1e4a104cadb078508162858cb1078907ee1ec8423139107b64978927176e0fe20f3c2651941067e1f6819e83ab06d45f841cd85020fa20e0c1d5039a1cf20d1c5051995067e1cf891302be2b3c0bec2ff0785034e1d080d3194105be05688f882d304d45cf812a81b30364493415389321e7a0a7c44d07a2114208bc2671811043e444886f041608242988c850342021c51c828f07ba13aa083c89518f504060f2813081df0f6c14440e78e3e050a071c971151d03460688ade81bb12f459e40d98f0e32aa069c7270841007e19e8bc303f6006c5f38409016e142a001c003003d03360c481911161032627c8af111a1030609a813102d2041a05ec5e7013204ba057c9ab057102ae19e871917e613841b589ae8153238444b80ee812703dc486407d89e6212c48b404195de30ea01cc47d11b61d5200ec2431889003e15a82ad04c60074007803900820acc4ef81bf04be0ea44888b8b1076130c502800112422f2403e80d881030e3c49140418002098c00e800f0072277c2f6825f01f22fbc4a8819f16720e9c34240398566003c02084c3003a2814131825f000224845e480dd019a00e460581b117c628e4647807d80de2bd45278aec8073003c020826304be000401c868508b612ec241837280830acc131825f001e01f460588290082290400e8baf000202a404989890102128c057409384c6007412f800f00fa24840548c0b10520104000828b0236024a054c263003a003c03e892104be2ebc0778b371816104c6348c5904ba0494510407d8082098c0078a4104be00745d78001124202a4145811d023601f429388cd1052024e04084a30ef10206131825f003a010449080dd115901f606e82631482097c5d7800110b2128c4568013069501e63bc84f31049019e510825c8083003c131801d1482097c5d7800112420374020806712a20714054801114d228d4605825908660fcc03c88670a3600cc3c086430c7617ac31f8315134501e600e8263124203741f98001001e254403c8af90232144427a82d280f30074131892101ba0fcc0078a41000204cc2bc88770f0218ca033c2631242033406e8bc904be0004145811d023601e412c899100ce24240d28c2c80f3098c12f800102a2242422c8c8700cf013457a87450125010600e8263124203740078a41000201040e280a902de2b9a020c263003a097c5d7892101ba2f240078a4100020a2c08e81190236216467c8067089601440298af511aa0d3a007c26304be010400e800f13be01e400080f900fa06fc1d48921179203640378b9b148a098c12f83a913be))))) (q (q (q (ReplayFast.packedGroup 6 0x1aaa030c08d055e010c35b809305ee018432440938002199a046c0430a9e1a02036c1ad00d901860d6878e80b7126c3bb404380c20fc400080430172335402d8bfb1236002c0da81eb034a093404981e902462c9a02dc0610086016c0da84670172335405480db021d016e23382dd19aa016c04683f1074222bc07b811902610236233805b017633541f8808c81770b7466a80b907e2000401f81230646112c228828d02f20e240798438811b07a4524825108fe02244f886ce80b73354054404380c2119c021805b011a120c240408d805e0fc41a1807f17f62dc4376405b80b601841f88bd5083a31c40218467011a036c05d81b503722edc420808907861a5c171828319b502ee03083f100b62f5420e8467008602340888c7118ee02ec54d411182460e5c22840bb80c2010c02d83f118e22f5420e8c7716622632046cc7107e22f5420e8c77164e142444a808d011206ec24f8cd280b70184021805b08ce0adc24f80a901b602ec087cbb710821b3c1f883c3030609942b840f38306313420882bc817700640db408d87e22c9c1e483a317b20c3202dc3f117ba016c06d815f0d29016e0468b27055e0b52021c06100b6119c05c804307e22fec0da8001093e045a021c3f117f607ac021405b80c202ec05c83f108ce03cc638852917aa1074088849f00b6043c0dc8cd10111043e000810e80b7000424f8937021e016c0f0876e822300045bc82b881e7018405d80b908ce1b3c06d83f1030624bc13285710619034e16f875881770fc45938509015231c45ea8895083a02240c886ae815325dc3674061817602a4069812111760444030811b055e0cec0da819b17f6049c1e08125148209340f9822100be2b1c04282c90642144427980f280c302a405d80d30242044403084670236127c08e86ca836f036c0008bb700fe06d40f783230515044645d82a5036e0e8c08841218152018409080bb03b6093406780db036e00641d181d5179a12f462e827f014e1224243412188ce018405480bb01a607e41c9812083f306dc15783730d0d075615783730d9d06de06d8bb700fe2dc2069c061015202ec06d80cf134a057c069869082bf09940db8ca281a7057c1d481bb01a61b3a05dc0a900c2119c08d80bb148209345cb82af03aa29840178433067601fc0da8465194203f20eac0a90176018408d82af049a1a445208bcd097a255416489b11102088c0958285085902ee030811b0152119c05d8a6112ca07540edc2af0d210476017811c83ab00bc1d4849f02770abc03f8b7101fa047666983e28177119c1c980bb023a048624f86a50dae0dec389411d8176046c5bc86908177046c23380a9023a127c15780bb124e1a1a05dc11b01520184233868706da0e8449483730b5202ec186833f007a334c04480f708520b84095411d800206ec1d484cd11d6262c62b891307da09ba049c1b503f2024a08dc0a9055e1a52069c3a108b61cb415780d3099e101464d40a980c2119c0ed80a90236000461582b904ca0b045e689bb05120a540da8bfb08ca0474530411b88ce02a40ed8061024204ec0ea849f0d9622ec06780db054a117400c8267036a0a2c285811d02360efc1a541d588ce04ec5bc86868277033c06d827707ce33bc1f181d510522ebc44a803f093e15bc0f981b500b62edc17d8754824302a423381db00c2048436584670242259416382c113b6144c28885250649048653080010742249c5e58cef07c6328401f81210276127c61c846482772d9c421412187ae0ae2054c6cf03b6018418b88bb0002048406d8cef051e02a44e4813b14ee0bec19c843f94960d82054c0cf01b622ec38b81b5050e02a443f89b4851f0e84152843e82430a3c0ed8061062e119c090413b8002242c4e4801b14ee06d42ea813b15ee2e144d7443f922a1c645e1891f14ee05cc01a412187422f2c530807f125222ec6508121036a06e400d84651216117a090c287051603dc090813b14920a7c4f544218fd21ba218bc1bb162a075436742c780020ae20edc061058e0c5c23e81db073f10fc36541db80020c5c23e839f16e60ae46058265058228a428882891432046408d81db03e50c5e1cf815f16f210820afc1eb02be0c5c5db442187521a421cfc00108420e7a21fc76b0b890e7e23e839f0d0e1dac365439f98ae249c1788975152e11a42b5855f08f210fc0d6870309320e7c2fb83150c09126634c83150d4511f62338393093e1a7c389443f8cb2194421f85ee88432de40dd8b15084e050c3438c57124e33c4413885d14f10b1e030800108422dcc163442180c2000421086ce88f317ac31f843f0c6d10864938975058f18243338649073e1aa2147c061058e0a3c233849f00021082147c0cf01b600044d286cf07420a3c4fe82b885ab0e8c16a42c788ce0004163849f08431c1c33381ad0c910b1e030896500020ae451689db053e1b3c09dc3a10841018615b806081770b1c0dc84a1093101861e984790562119c34380d714c2018403f8895175e249c1d083e70276328405d89a10112119401f81b503d207bc128849e85ab142428281bb108a224c23e8b0680c3035c01e830300c1024e0da899f05aa024c45740bb81ea02ea250c121051911e623c82b10d0d11e61e980d710fa0004233892707420ac445484610d2211e424f87070dfa09cc326447990fa) (ReplayFast.packedGroup 6 0x3bc31580430c4a2a743138c0b0c3e0fcc19081d880b703bc31580430c4a2a7452083a104fa0fd430b403f822602c401f83a70846016c2de83e0807f044c0588a411816034424e8a3501a6035c15881d5030a0374508892503161024044815d007e05a206ec49d146a203c56a8cc881af044c52080b101a2127460581c30572276c5ff40d3979a0374160887081a3302c0a4832107e6010c35e81d90db902c602180b10846016c60688e30a26244c4e4898107b20c4c0e689ed01f60342058c0b1093a2c3c0d780d30f9e28d456681ed0036097c4e240b1808627b436f83a1179a02c416082b901ae11841a7411381de010c37081130bc6054c4c1411381de044c37586c107e6010c37083a90dce21940ec411381de044c21189130bc5044e07780430dc21bac069c3a108aa0ea40588ca112e22194134826500fe034c08941b7836e18b20e1c3fb03a506de0db80ef16221bba0d7c3a10aca0c041fc8a69124e0d3c0f680db035d06de02186e2834f188436781b70386127454e85d3034e077c43c868683bf1b2435c83f302ca076618a870e834f127451a81a7073d07561588c2683a702a40ca8c2301d2253a0e1c0ef0d9906de02186c6834f2b545db873281df03bc0e58623034e03bc0db81c30702072c2728255003a1c241c9870b13b22fac1f941c383962aaa0dbc0ef03962bea0d3c0ef0396188c07781cb09ca010c1c081a70b82095400e8709162e0e4a0d3c1cb09ca129c32081a70e0d03be077862301de2a340db86db10f21a220dbc0430da206dc1f981530d761b5418a870f10ca1b5a0dbc0430da21b1434486d70742099461440ef81de139412a801d070213940db83930e1106de3098aab1456139438689d918ca12920d7c339178103be1c081c303a6054c1c081d301de06bc3318657036e19320d7c0ef03aa1982077c38103a603bc37286c90d1e115415882650c0a32842ad86b281df0e040e981d503b2099416083f510f206bc0f084b913ca03cc22a80ee83b31a1c4c18c2683ab13940ea8691020f0994160810683ab0e040e9845510ca07540ec826505820fd4144850b035e078425c89e5122e0ff40ef41e188f613a20efc9e5122e0dbc66b41d983c212e434381d9081a077a0f0c38109d215dc341856113a5077e22a8b3d0e321fbc28b886910e20e8453641d9848210ea0eac63b062a18f4387863503ce0fca0e9c0430c8209040e98b790d19074e272849f0e261c3405187b51881070e1c08649107e15ec2af869505621efc30441bb8d2a1b3c37681b784ca115457940238fda07740e7874b0ffa008c4a88789042a201a0d5c32b079506960e981df0fc61cf44a880230fce084c3bf419b88aa1c620c1c3a1125e2d8c17f807f040905965ed8a9708e1034665c80d0826b1154650837312e201fa098c1c514f609f2093c2fd060a01fa091c30707760bfc5594121801e1a52021c0430197003c68a40438086163c065411d96e604d2065c0cb023a010c0908123056e184c31780b90352049a091c121056e047409080cb00862a6405c89d1154d0486021811d01960694091815f08ce184c31781a9047a048466a812793a2194a091c04313e6048c0218165154e031417b8127035604c20b2c043023a032c0d28c5b145504c615786168247010c08e80cb034a2a64098812319aa2a9c06282f704ea269a090c2550241049e13a846c82472a64233812281ab22c427d40cb81960adc0218467023a049c06581a513b229045e682c901aa2e2c606810d0866214a06acbcd059212f4157818303ee302c0868b3b12aa0b9c0538165066203541f98b2e83072f3416484bd0a1e10bc218836909461f6206ac3a106e60c6c0e18a788197060c1588127034a0474021818308ce27640658c0d0d0d032e52084bd1952143c5e682c90336149c06a80cb06820ff403f8c5c833729040cd41a580862aaa0cdc4bd1002143c65482e714fa226c19741838086049c4ec82b90ed62aaa098c2970c21049e098812702bf0abc3264131824e0abc0218c10824f049c02186130c5e06a4332823f04aa1c02093c46700862a64091c255003a048625387f0823b010c2e0409381261d2439d8738812707640e781dd0e81010e00080430b16024a08dc0891162275c654411984ce2dc205dc411066a319a058c267036a253461840938002010c05d80930232246461340938002010c05d8093023231c45208ba3143202241c8895501e5024e000804301e6000402181110162043c04980bb08ce04641d9807507ee127c19085728163000402180f30002010c613845b008606ec1328c8c812702ec0498043000214a42f240938176010c0498265023231c416082af0a220a2405880b310e60aaa07bc2430e5102ee05d80430002119c07b809304ca046416083f505622f345dc82d103f60ec208cc0010086179208bc2f50ada25fa088c6550532174207bc0bb022203da087c10f0bbd0446000804308ce127c2f285e3151a0e0438985d301e62fac1c9410f8532198207bc0430176119c24f83f90e29016e0dd849b06321ea44c384c31482286421584ff013a016a079c9e70cc502ee000804301262de42f240a98fea1732049c0010086309a046c39300db1a7c3884043808601862cf8b9d0b45010e0218001011a018443c8b790582144425c82af0a9e1acc329863900da)) (q (ReplayFast.packedGroup 6 0x2240de8a5a805f030c05e401f803a24b400b801f08a60234001802f016a188c05980ad140e0e4c03680b914ae2a9a05cc2df17ee2762056c453138e2cd417e801b01ea02b405e40b587e600be0018017003e114c4b8802f166902ce0018aaa805f114c017401f803a24b40018017011a007c31184a507e6059405989e9070202d412d8b350bce221c04c8c50816b1dbc3bc8023072502ce03980870736314c2f3876e807f01fc01f402385fa049c182803e803f007c25280230f9e006c03f80f517dd023600185c080db005c0b78393000601b459a80270d3e1ecc3fc875b04e60774309406d86162cd201fc01b01ea2b4c58a4023860e2cd200fc50512e22102001c01d125a00740018c25002f010c00e82af0d19000e00e8861003a076c00e8199003a000c00f80170fde0bc40118b4b007e01b4157868e80db007408982af062a1a0429e837d023900fe24882af07661a52011c003003a007c00b83f1007e082418382ff004601fc0da8b0b03ea1bb41f88bd5050e0a2c10d841d1072232201fc11908aa25c4011401f80da1b04036803f07e6007400b80030d760e0405986bf023211543f788f5138e049c17e801f0a16006c42d80b5020222ba036c03f00da0fcc04640b387261c42058c3150fee09cc33140a988aa271c00f406d807e007400b8b4b000601b4372809187e6024423a8bdb03b102461f98a9703b101b61f9811908aa1fbc47a89c705fa006c07a80ad02022c5201fc01d002e000c01f86c30d7e046422a87ef055e01b44b882ff01c604d407e403f802e000c5a5803f0d92060c372806d8fde01b447a403f8006007400b803f0dda02a458b8a3508e61f3c23b8bb70a0e0c1c5d7890901ea2c5458682c115c60adc66981970a3e0242054c01700062c5c34f8393169602a454b806d062a20c2054ca6908ea115c5db8ade80db11bc091403f823211543f78971005f0bfc64e4017808602c4017801702fd00be021801707261b8408186e3005e1af424f86dd062a20cc1728937048e1b1a00bc0dd003a0adc02186d10d7a1b841c0801707e600fc017806c807f127c01f8837062a1e9441a401780861b8c00b802f96f20ea4345401780861b8c00e8003093e1b7c01781190276005c22e406d8da6180c32f86b10702156a01fc6ad0bfe156c32d4003807e000c5a5810f0bc61fec088837d062a03cc3f7821105e214f40544003803a0adc036803f003a178c5a58c2301720fdc07485e518e20abc62c8bd5031e051c167841d18ee000c2bf822100be2294115808880073164638834d041e11541d9831101660e343b489470b7e172439f85b70216000c3ad84e70ec102e6036801d16962ff418085650e621fbc2f28c71055e125407b836306ba047c047836f089901b600e82b701720e4c1fc806c817300fc1fc856501d2065454680bf0386169c3d5403f80863002011c3f1198a21040be401d804600fc068810718e2007411d8afa803b00fc01180d301ae281c068810701722a9c0c6801d13d203bc5128b2309720de453784ed0a9903be01f8afa81af008c068810701ae034e01f85c081a300fc011810701a2106446385690b822c641ba8c9507de03e465383bc81a3008c0838c7101a200fc06987a314822e8c2e0808919aa0e440c88b23026203ba069c023020e034401f85c101a606c415c826505820fd414d82bb1805034e01f802301a2041c2e080d3141e2b5c503805713d2007412a84a506fa207c4ca878c81a7129415c8cb3058233cc1fa8511046a034a083c03f1555016e1f780f9033e068c02d40d38262129440584728157115457389f908ea005c47e403f807e008c05589191926309a01ec03d00360bf423a40ab81a206ec01fc0d1004600fc0558c71174629040448a190722289a055c0d1162200fe068815301a600fc01180d1015605a408382b10d2505a605580d3007e008c0c280d703160ac434781690d7233cc341418b85621a0206bc18d0562035c34341858156034c01f8023020e03420b4c3151a02047634d8cf30cfd041e15c8265058233cc083828908aa03d40a840ab807e034437786e90d8602ac089c3150d6e340435440fb86fa14f2055c3d30d9e02ac37640d3804600fc2f283f718b2174a01fc0d1004600fc24e8b0f146a1f3c66285e5093a28d406980f2807f03440a9802301a200fc07d83f10172316c2b28bd508d624dc364869b0d720c5431e86f900ae17e207dc0d1042203ca077c3f5057100fe01180d10bca0fc42b280b9007e1bbc304864908421aa41be80570df61e9437c40dd808602c206bcc59092a2c8a068c043004602c6371868d19e61b1a055c4550155026e2a983ce807f219c5ef811c8047008c311802301de1b6402186d1007e127451a80d30dad00fe36d802381de00fc0e580d701ba02c43328023181a2762011c03f0162037407780d10cca2a7433080d71816290431781cb0caa0c8418a85c1047a008c32983f3106a206c27a82530136284c2878757106210340d5402383960e8407d827d004607740e7825301361d0a07dc1cb074209f40d287e3084e1fb40eb808901361cf206ec0b10ccd035e058865681a3010c60f40b1852e00fa02dc35108ea23e405e403f81de010c01f865d0c26199424e8a350cce034c331403f834e03bc0db803f0c56016c606862880b7069c0db803f00b6) (ReplayFast.packedGroup 6 0x6b436f40ef855a02ca075c2af006a0cf404082eb129a01e2040c2ad139101e61038a55045900d615882a1053a0a8c20388a108120e841d6807906be0d841c58387071e15f4456830f0016009c075803502ee10a41f98769025a1c942d74079855e0ac41518407114210241d688ab07420a74433808100ca26bc005802b07160e1c07583f300f103ae2048505080e1c64288899d010610d2040c2a308120e84150808081c7000c325800f0cf90306021867080c714ac226405b80c6016a05ec00317f102ee16082650fa502c65208501091e1442048c3150bed022e47f80878826289411b851280eb05cc05e88b1122d017e1bb850d09c50156246879b13721d543bc844116c900be01788f503b500f60018226805f00bc15784550d2100be23a802f00be022c48e831100aa00f45a5892d152e0d9c178800100ea021c1f983f70252110c0c481e9011208d40dc82330a2a2a1a043c17b186a24b400080d3000614d405f80b102b101d623a8b4b01a600bc1ad891d125a000403a8451012101d649682f107e6113420680d3000614d460380be805f2d2c0458221000620f403a8475125a24740f4802f0b0614ac1fb8b3e805f2d2c0458221000601d401e82af06ce0adc5d98001010e02ec01789f6817702ec1178593059902ee28986ec810f08841b38087005e026e20986ec810f12444968087127e00d46234087883e02160008a8680eb000c48e8475011624b41f98221007a2d2c54b82b7176620f40f48075013a0e6a03ac00117f22d1405f8673062a0e04418403d88ea022c157892d06ce0bf448e89c7056e00040438075010a00f4110807f041a00540a188f9013630d405d819707e61da205dc2af010a021c110820d002a24b405d89ac80ff0cdc4268916807b038c23a835b0116087448e808500ea021c157836705fa271c15b80c10b06079401e82cb05a6065c224841d0d2900f603f8b0b158200f2060cb4b125a00040f48003010e072400a88f90182016a071c91d010a24b415782b700020fcc05d80dd800627da04dc9ab1769022e10f80dd0116026c000835f0692031a045c0dd0116245c0718c77055e166a071cb4b123a0004071892d00062d14048c091017d038e06e808b122e038c20f86ec81c7026c04580010a2a031e0018a868137022c23a88cf05e224745a58001018e05d40b581790006034c04d844d06f224b429a8cfd017d026e000809b07e61ef4543409b8002026a063c2af00062502045c003048a0adc5d98b4b0116086c26c408b88ea0bf406e824b119e091448e89c700020adc07180eb018e01ec0428bad0116142c0cb83f307f60eac1ea88f90255031e06e8245056e2ecc5a580c681d7092c12282b717662d2c00080eb09ba0abc5c989431192026a075c245010a2312071c24b048a0adc5d98b4b01c615043f2408b843e022a071c0dd048a0adc5d98b4b010a031e26e821b018d037612581e308ea091417e891d138e0adc5d98b4b0002014c1aa82af125a086c06e8d11066e12c419280e301de233c4a188c90a46113407540ef919e25242898b2b02ee03ae1f9809a81c70b2403f828681bb0adc5d98b4b01ba0dc468140dd855e014c12282b717662d2c34a8c7b0a1e0dbc0bc8c7681a7000c5a280d30002189a06bc1411195034e00182ee81a3000c62440638002018a062c5f1018a19b205fc0030caa0a4433740bd88022d4205cc3c101d502d63ed873506521f7200ec745003902ce00189f4815b26ac15540a98802061c226409b8266016a036cbcd00d9025e24e8475110e233c280406d80da0b7c1768471011b1274039c003001e27d2036c34514e20dc428a4063800616ca030c7450c31016e0018a588087010c33d805b055219f2021c4e50086018403140438cfa139402180638be2016e158866880872fac337833d17ee19dc007864b0336134422a814d0086016c3f783a1075e161c33688f907e62732030c67b0cea19f4007805b0c960e8433680c507720edc178854d065a19a202dc14d0cf6016c178891f067a166403084b900c6031c25a86750a860de4334835f028200ac4514063923e24540b984ab16521c9c28540618cd20ba4288405b923e24540b9833d0b3229941ce897b012e022433e84d3096608043344043829a012c33e403f835a06a432580010c2900be3f782fd0151008e0398071059500864c78a00803f01cc45e400380c2000a00ec6270c3e0d1c10540038196000a00bc00f0dc5000e00e82b70006005c046801f016606c457d401f8086005c04680031842016c00f8003002e007405983a513b1007e001808d007e2a9c56c880d062a010c61089e9094a11dc51a82f1004603ec5034017803a0adc00e892d002e007c5028017003e02b41f98003101a17040848623003a083c56c831515562904157802f0016005400c845904ce29a453680ed063e2ebc0a88caf10621fdc3d8814314fe0e0c13987c700da00843c9402f803e000c00b880d015a2b645558315154e0fcc2e08623003a00bc0318a0706f633fa031ca41038a109c58a84751212018c65a402f85e2008c1da802f0a8e03c404d40ad802e007c502803f8006005c01f845904ce328457d403f8006005c2e080ad05fe0c1c01f40ad8fde276200fc01d003e099c00180ad037e30cc4ec40ad803e005c51a8003094901b6133805f043a))) (q (q (ReplayFast.packedGroup 6 0x17e03080b2805f00bc0468041071600bc5918b2b144225b400e848a805f2ae40208a21140a0e2c00e807100d600bc032805f001a0dbc04780290d2901d6062864a805f00bc0484071940a0104510838b12da00741af833306de32fc038810d0a421402038ccb700820e2c510801d066628141af836f113a11bc014830505be0bac4b68ac505710106065804080db003c030c27101c60a4c31640418082011600e86ec8083010402d81890322010c5b580b2808700742d089008083016c0c48191031a111c22280c70712281400e85130a1e2f5449f88e709e623bc227403780062a12016c003150100765c9801d071600b4054801d0716115401b89d5008100de016809f003a11541c58ae9172621dc0008a3b093a203c5b5816105fa035404a82b902d6059c021402d88aa00741c58b93144200b401b8001049a28ec24e880f16d6094417e87d901aa148c55c8173012a0ae4021c4ad015900de0168455003a0e2c57489a9005a00741c5845515d22e4c03f803701122cac1298041803a115450d821b160500de00e838b06be0cf45108cb7006e01cc54a4037805a093c00e82fd060a11541c58b93078e026c55c8155015d00b600e8a210716114422a8ae917262d34513802d006e0fbc20d8c1d155900de00e838b0a0200b41af833d08aa11d460b89551442289c54a85e70c42024c0018b52805b007422a8475123a0e2c4aa8ab90a0228844b78a2715d20d6418884b5135e2544038802d152a00a468781a1121a0a1c02182930c2d00b604d814f05422d7a00ec0b1008a002c020896f006e11545a6832117262c4c23a89c3004e00ac18380610a02255455c802d019a0fdc00e402d806e01044b78455169a0c840228b130016270c0698475004e01844aa8ab900da00ac016800d17260294023807508990186022845508ea00ac0168027008225bc069800b1626270c23980b1001200dc5a6832109e601f459e8061013231a455c409980da011c15181ff0285018622a847508e601f42798b3d072201140168041162602c40048b4d088a25f444f8ab901de2d0c5a782790571011e0e88d050e35011647a849d012223d424e80b300c223d424e8047008a026442783db055a02aa034c29301c50186020806100d211044aa8ab90a02110c5c980b11596029445884150d9d02c647a849d01230acc059406d8bd202440e0406991ea2e4c03484f300da1132034c8f50082115428080b100c2115440989f9136a11d403482f9016e32ea034c45508ea2cf40d08cba80c311540208b4d172601a405a80610f3a25f43f58b3c80c301a447a80b50f3a1124279891700c2222c0c4805a80c301044b788f5093a02d422484f3167a254444f820100c102d6034804117261114054c50100db033402d406991ea0104225845109e6245c054806d157201a2054c179015101a6020896f11ea127422884f3167a25441c88069089600dc22a8b4d06422e4c05a8415011214b400e40b588aa02c603e8474815311545a68b3d187a24fa020c04111ea020624e80b2808323d4040800b055a0acc020408191ea00040548455172611d416f8a7306160acc65d80c8806f00dc04080a9922e13d447a408188aa00dc5788081172602c4404813f07d60abc0548a1904ad02c601b808108aa2b941c481fd097e2dac08a4037810211545a68037016a2b9422a8b93101204fc1518b08806f245c01b84f311e900de01b80b0816b00dc1c880b1944e02ca04dc14f0a1502061e38ab907a200de01b845508ea11cc15682b50102103c03e408188aa0ab42398b9315d20004159845102da032408d80558322016a01bc3ef00b500d615e8a2e80530abc0148c5f01de2c4c24e8a37101e1414283845900f22c7401b814114061024155833506ca05e467d4029806a015401480ee80ab0cf43b98be917a612cc06b813f098222c4657805c80530abc01482b100aa02042658a29012a32bc0038969149d02565bb8502810300a415780350562015450a87bb0102094412489af195e0e1c09f8095080e228421b4081855e00d4158802900aa28543dd84fd0a06020404a8b47195d025609f8a1d0ed902061c78523046e101c09f8cae80bf0d7c03589ae80ab126c01482af00aa0d7c1ae802b00be264c035c0951569017e014805506be0d74015895b055e126c01a88e314520c7402f830f109200641d6826308122a841ef841302b6219c50c83f30a02191405a85b70a1a0b5c3f9405f805201541ae8a2906be00ac4ad82af12ce0e841f382fb10ce102450c8141003606740f44055805200d415682af07160e3c27c84f305621bb45c88a29032e01544b483a1016232bc20482c3028224e411c81e50366017c1fc812b078210fa02fc343193d01561c58080805300d41568053066a0ce44e484010052002c1358a31015a017c0bc8a190a0232bc16186ec805300d415689c908020ac419c833500a60abc014849b04c2026c20a817902ee109415f82ab015a09b4035805506061e5c013812b00b50156212850709360c6c02a406b80a6126c19c850306ae0d540f683f300d5026e24d8aa914322e1a014ca0b055a272417584010672014c157850b135600a43be86ec8053026c5e58303005232dc0f6409b813602061f980f0806b00d419e833901d6020417582a101de126c285894d08c903c638286630c8a) (ReplayFast.packedGroup 6 0x13e08b802c803f001415b801e80771a4401cc007107a2ce423185d88027108c0314007800e003c61580b2800f018c01c807b000a01bc1ca84c309f600e403d800500de0e54261801308160c6c474804f12c22b34003803b07e61ffa01cc885007201f411480731856018c205802902920b2a03ec4c309fa126c0394079807a1872038c0030cf200f414886290002198a006c2f5001901b61d0806280d7100c0314069800628ca00bc0170cb9008e068800100450016002806280cf2c5c02d406381ba000401e862080c309ec1e64041813e065a018c0410041007e00784bd179a00c42878229045e255445f801f067a0f445294059801e02f202ac0c10cf1014e28983770a21012e0598001001e18b2024c4fd0a2222dc28740478086022448084fd04521442022c1730555010e2648cad119901061c0864e807b0a4c14b80e280732f3c4c340358ca217bc02b862e8047008c32e402f80a60fa2015c0030be1007600e8a74804f00a460a402580060162011c003139500860018672801302f4138800100d218aa002c00508261edc0ed8023000a289426b84130a262f944b580091452297401040098012003c15c4023800a2f9420987b704ba144c0048cf7005500860178b228013008c0028a2509ae104c3db851318b22f944b58aa3120e022c15880090a12100c5ab8bd706ca052c0448a5d124e0a0404e89fb0fa22b0a004c023000a25ac158890718b2104c0048021092a0d5c58040218012001448384130f6e0082004c2b108262a8c00484068047104c5b0800f000a31645128003004e02e401a803d054e039407480250742008c01c403d806a009c001800518b21214483802307420fda01ac0270006104c5b0800f048e101c074813d0295009e00184130a26009c203802b82e200aa013c00518b20494591896b08261edc0018a2509ae008c284802114ba28a43484023801e001451284d708261edc2898c5912d62d5c0b8858114ba21ac02140098006052a002ca25000a2c8c01a8413007a020c004871f09ba0f740134009807a28a4011805b12ee00145918035082631a451080410272002201ec96b000a2c8c02d8c93004600d42098513010e022404e80030596280c68c403586d62892011c005164628941b58413000a2c8c5b08023008a30bc0258035008e00f400780e8808f039c4da403d801e00d45128023000a2c8c022804b141a104c6178b610e6e0fc449a80ed0e3e028c0058c67177600f201ac045144a134c01180051646012c2098c2f09520a9c39b8bd112d633cc514889119b6003c3f78034808b00145918413008a28841c2808709ba2892022c005164628941b5804504b9010e0218a00808b00142098513010e28940b8832709b9010e3c383f11119008e2098513004605c409e80030b01008e20985130562010c00180228087104c2038a25000a021c591836b0082096419e89348083104c6348066807b088415c40058006289450b800512d61324017cc9500b5001650b805502d60014017896b082628943f5823701420dc41658449137e064c0078129006b127c3b380b2805f104c04f8c41142e0abc4a140058826001420381670a2600ae14f8580800b28940028371010e137402d819103121502013c4130096288426e401d8052037a006c37b06a625e44bf40098712104c428825d181e002400681670b750036209838904ba00242d884130712097400481710a2a13dc27980050612111c1798823102e0b5c3eb400985b22372002c01d008200bc002802b001a125c0228b2308261cdc4288cf7054e00241c484f301fe025c579825d0a2a24e414f817102ba04aa006c027000a24942018413005e00d400687cf160900d60028925004e100c208841508122c7401580350002309450c8a2709fa23cc11a89c5146a11dc535801a806b0104002802711be24942018003006a1104249810500b500d60028925004e100c208801d00d9009e4f0802680572ae4002801d005e2a0c15880411646104c4b5838918da33b2013c02f008200745388a0108990026002802f008200745918413001e316c4e4824706ca0362002c005093a017c046800580b611cc01a83f1005e2c1423b8009000e115c01a83f1000a00bc0208b2d0056009c1588ab902c631b40a54027806a114c017802b08ae0fc459683ef17b6007422c8027008204ac4ee803d1486011c3034035800a01042254027800a00bc0208035008611cc23b8507004e23541f8844a8087127402184f3109e025c012850704f20202021c0050082113201ac005008200d424e8049089900d6002804100c611da002c06b093a0074002841f0996010c01a8a26808701ac00e8005083a107c03840358b4223ca002cab9006a01ac24e80610086001403c406180c201ec21c4079893a28d400e802f184a01e4000804102e605e40bb82b90556141c03e8470800b01ac24e8a35003a309403c8035008600040208b0f0f9e1144002807702e605e405682b880fb030c097805a806b010c035849d146a000400e841b082e106455c8c2500f201f451384fd072201fc04484c7010a0d440a2803507a102160358419010901fe00e85a080fb01ac00e8417083601c62d08a18808701ac24e84410a06094427d801d00e2107c0214071893a13ec1bb806d940a2272035c06d0165018654a800510bd)) (q (ReplayFast.packedGroup 5 0x103401386670c9a004c32a80050052152400c8021087a0ed42ae856305e2155c29c87ef079a0b6c011827b000600fc4a940298036057c32680130caa18bc00a840d0a6e155416d800300c201d2013c01b002a103400c854b0041001600781810009003600685ee8037000c1588a67056204843264001804e0004003805e800b00140104011801e00a2005c00f00520014158802b000e003c005862f017a00d4010803104820042005c2b1001600ac0348033005a006c01181ad00ae090410c401b80e20014158802b000e003c00d4033800e0162016c00f005900ae00782af005319340018a66803f194c0008078802f005c00f4013855a00540098666804f001c063401b9596000c05e802100160a4403481810036090437988570ded009601e862d0002031a00dc63100ae19aa00ac01500330014333401582be17bc01081810c9a009c014862f0b2a199c3318007004a007405e8017003201ac1208505002a12d4257823104060c9437f805d003500a62f7802102be18bc32881570a5e1464333800719ce02f2013c02102be18bc09b86670cc6001c05e8241004a194401a837f0023004438489950ded009600e840700c5007e2048062803b0cf40314019827e018a00bc14100c500561d680628023001c460800f0bde00d40c083e500820e643bd400d80020092005c2910055001e00180070562007a003c03d0006007c0318029002200340058007001e184c24e8016801b003c328400b801e001400880210006007c0318029001600d40064011800e004424e804a80230014001801f00c600a4005800f004628244bf856b0a8a008414880690eba00aa005c003055e007a003c0070006007a003c2af002a009c0078a9300e6010c2818251000e257401980390852018a003c073000e0054005850901c207ba005c073004e1f640058225002a003c021850312ba094450c8039058a0112005ca35004e140c039801115260014003800f04a200e4215800b01a6008c010804f017d002e00580270fb20ac4032800f003200741af40398a1e144c1628900802b009c3ec800714822e74160826513fe014c15f8503143200e400a83f510de2ee413e83ff017500e61608053004e1f644ff82bf173a140c50c8a41000e07141fa40278006009c003803915261764135803b058a2e3c5dc403b800e176400881c71756011a013c02700ee00ec27b804880772cec0384027952601ec01d80a3004d00ee01d8caf000a01ba03dc005007632bc04e806f92022ac4287403b973a003c4ae402783e201ca00fc00500e600ec03884bd12c2007c3438027185e302c2148a19014e07a200fc01f00e1) (q (ReplayFast.packedGroup 2 0x2d8c0678071000e0014028804d19c222d42c8849f042d00164d58c5c8007001c00582b100020fc4038895f000629845e589ab18ba007400b40038782033c06d8c5d178209ac01740018002002400180370009000e001800b000a0a4402a4005803e006c0068005001e1a54156800580e2006c0af80150c5e) (ReplayFast.packedGroup 1 0xcb0002002c06340018002019c012801100b60abc000806d0016000400183c50686))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18079 : (runProg 6 (evenMask 217) (s18079,get4 s18079 0) p18079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h60 h61 h64 h82 h94 h96 h100 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s18079 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7586 u52 52),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1064,Z2336,(R (R Z5045 u60 60) u124 124)⟩,⟨(R u71 Z329 71),Z1379,Z2646,(R (R (R Z5549 u29 29) u60 60) u124 124)⟩,⟨Z541,Z1755,(R (R Z2928 u118 118) u128 128),(R (R u61 Z6359 61) u82 82)⟩,⟨(R u32 Z774 32),(R u36 Z2047 36),Z3866,(R (R Z6955 u44 44) u82 82)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7728 u44 44) u52 52),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1125 u82 82) u118 118),Z2438,(R (R (R Z5170 u45 45) u60 60) u124 124)⟩,⟨(R u71 Z369 71),(R u94 Z1478 94),(R Z2714 u124 124),(R (R Z5741 u60 60) u124 124)⟩,⟨Z581,(R Z1816 u100 100),Z3357,Z6732⟩,⟨(R u65 Z854 65),(R u121 Z2115 121),(R (R (R Z4716 u53 53) u60 60) u124 124),(R Z7064 u44 44)⟩⟩,⟨⟨Z188,(R u32 Z1197 32),Z2485,(R (R Z5301 u60 60) u124 124)⟩,⟨Z453,Z1592,Z2855,(R (R Z5814 u60 60) u124 124)⟩,⟨Z644,Z1914,Z3658,Z6807⟩,⟨Z961,Z2177,(R (R Z4811 u60 60) u124 124),Z7302⟩⟩,⟨⟨Z291,(R u121 Z1270 121),(R u121 Z2550 121),(R (R Z5410 u60 60) u124 124)⟩,⟨Z485,(R u65 Z1694 65),Z2876,(R (R Z5860 u60 60) u124 124)⟩,⟨(R u94 Z692 94),(R (R Z1975 u110 110) u118 118),Z3763,(R Z6880 u44 44)⟩,⟨Z1002,(R Z2236 u123 123),(R (R (R Z4899 u53 53) u60 60) u124 124),(R Z7490 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7639 u44 44),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1073,(R (R Z2346 u110 110) u125 125),(R (R (R Z5056 u60 60) u63 63) u124 124)⟩,⟨(R u71 Z333 71),(R (R Z1390 u92 92) u123 123),Z2655,(R (R (R Z5570 u29 29) u60 60) u124 124)⟩,⟨Z546,(R Z1759 u100 100),(R u121 Z2963 121),(R u61 Z6515 61)⟩,⟨Z791,Z2064,Z3984,Z6985⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7804 u44 44),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1163 71),Z2443,(R (R (R Z5188 u53 53) u60 60) u124 124)⟩,⟨(R u65 Z415 65),Z1487,Z2757,(R (R (R Z5752 u60 60) u63 63) u124 124)⟩,⟨Z590,(R u36 Z1825 36),Z3422,(R Z6760 u44 44)⟩,⟨Z877,(R u121 Z2123 121),Z4746,Z7077⟩⟩,⟨⟨(R Z192 u100 100),Z1215,(R (R Z2501 u110 110) u128 128),(R (R (R Z5312 u60 60) u63 63) u124 124)⟩,⟨Z466,Z1598,Z2859,(R (R (R Z5830 u45 45) u60 60) u124 124)⟩,⟨Z650,Z1922,Z3708,Z6831⟩,⟨Z969,(R (R Z2188 u110 110) u122 122),Z4856,(R (R Z7407 u44 44) u82 82)⟩⟩,⟨⟨Z296,(R u121 Z1277 121),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R Z5429 u29 29) u60 60) u124 124)⟩,⟨Z489,(R u65 Z1701 65),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z5868 u60 60) u63 63) u124 124)⟩,⟨(R u71 Z736 71),(R u71 Z2012 71),Z3778,(R Z6897 u44 44)⟩,⟨(R (R Z1017 u82 82) u92 92),(R Z2241 u123 123),(R (R Z4919 u60 60) u124 124),(R (R Z7508 u44 44) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7705,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1077,Z2429,(R (R Z5071 u60 60) u124 124)⟩,⟨(R u71 Z361 71),(R u32 (R u28 Z1395 28) 32),(R Z2663 u123 123),(R (R (R (R Z5582 u29 29) u53 53) u60 60) u124 124)⟩,⟨(R u28 Z554 28),Z1763,(R (R (R Z3259 u123 123) u125 125) u128 128),(R u61 (R Z6675 u44 44) 61)⟩,⟨Z802,Z2076,(R (R Z4248 u60 60) u124 124),(R Z7014 u52 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7823 u44 44),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1171 71),Z2449,(R (R Z5220 u60 60) u124 124)⟩,⟨(R u65 Z424 65),(R u126 (R u94 Z1536 94) 126),(R (R Z2767 u118 118) u125 125),(R Z5778 u63 63)⟩,⟨(R Z596 u92 92),Z1871,Z3505,Z6786⟩,⟨Z938,Z2131,Z4761,(R Z7154 u44 44)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1227,(R (R Z2506 u110 110) u128 128),(R (R Z5371 u60 60) u124 124)⟩,⟨Z473,(R Z1603 u96 96),Z2865,(R (R Z5841 u60 60) u124 124)⟩,⟨Z654,(R (R Z1945 u46 46) u54 54),Z3715,(R Z6837 u52 52)⟩,⟨Z973,Z2216,(R (R Z4874 u60 60) u124 124),Z7461⟩⟩,⟨⟨(R u71 Z320 71),Z1288,(R (R Z2607 u118 118) u122 122),(R (R (R Z5486 u45 45) u60 60) u124 124)⟩,⟨Z493,Z1712,(R (R (R Z2904 u52 52) u54 54) u64 64),(R u61 Z6031 61)⟩,⟨(R u71 Z745 71),(R u71 Z2019 71),Z3787,Z6927⟩,⟨(R Z1021 u92 92),Z2281,(R (R Z4964 u60 60) u124 124),(R (R Z7520 u52 52) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7713,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1102 u30 30) u54 54),Z2433,(R (R Z5114 u29 29) u63 63)⟩,⟨(R u71 Z365 71),(R u32 (R u28 Z1406 28) 32),Z2696,(R (R Z5723 u60 60) u124 124)⟩,⟨Z573,Z1808,Z3335,Z6715⟩,⟨(R Z810 u96 96),Z2080,(R (R Z4364 u60 60) u124 124),(R Z7049 u44 44)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1177,Z2453,(R (R Z5275 u60 60) u124 124)⟩,⟨(R u65 Z431 65),(R (R u94 Z1547 94) u96 96),Z2825,(R (R (R Z5794 u45 45) u60 60) u124 124)⟩,⟨Z629,Z1902,Z3619,(R Z6793 u82 82)⟩,⟨Z948,(R (R (R Z2161 u41 41) u46 46) u58 58),Z4781,(R Z7268 u44 44)⟩⟩,⟨⟨Z268,(R Z1232 u96 96),(R u121 Z2542 121),(R (R Z5401 u60 60) u124 124)⟩,⟨Z480,(R u32 (R u28 Z1623 28) 32),Z2872,(R (R Z5850 u60 60) u124 124)⟩,⟨(R (R Z678 u30 30) u46 46),Z1957,Z3756,(R Z6867 u52 52)⟩,⟨(R u28 Z981 28),Z2222,(R (R Z4887 u60 60) u124 124),Z7469⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z5504 u53 53) u60 60) u124 124)⟩,⟨Z529,Z1729,Z2923,(R u61 Z6075 61)⟩,⟨(R u71 Z751 71),Z2030,Z3829,Z6939⟩,⟨Z1054,(R (R Z2293 u100 100) u124 124),(R (R (R Z5034 u45 45) u60 60) u124 124),(R (R Z7557 u44 44) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7608 u44 44),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1067,(R (R Z2342 u110 110) u125 125),(R Z5046 u63 63)⟩,⟨(R u71 Z330 71),Z1381,Z2649,(R (R (R Z5557 u29 29) u60 60) u124 124)⟩,⟨Z543,Z1756,(R (R Z2930 u118 118) u128 128),(R (R u61 Z6375 61) u82 82)⟩,⟨(R u32 Z777 32),(R u36 Z2048 36),Z3868,(R (R Z6957 u52 52) u82 82)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7774 u52 52),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1135 7),Z2439,(R (R Z5176 u60 60) u124 124)⟩,⟨(R u71 Z370 71),(R u94 Z1481 94),(R (R Z2716 u100 100) u124 124),(R (R Z5745 u60 60) u124 124)⟩,⟨Z583,Z1817,Z3375,Z6733⟩,⟨(R u65 Z856 65),(R u121 Z2117 121),(R (R (R Z4732 u60 60) u63 63) u124 124),(R Z7068 u82 82)⟩⟩,⟨⟨(R Z189 u100 100),(R u32 Z1200 32),Z2487,(R (R Z5305 u60 60) u124 124)⟩,⟨Z456,Z1594,Z2856,(R (R (R Z5816 u60 60) u63 63) u124 124)⟩,⟨Z646,Z1919,Z3672,Z6811⟩,⟨Z964,(R (R Z2183 u110 110) u122 122),(R (R (R Z4824 u29 29) u60 60) u124 124),(R Z7303 u44 44)⟩⟩,⟨⟨Z292,(R u121 Z1271 121),(R u121 Z2551 121),(R (R (R Z5413 u53 53) u60 60) u124 124)⟩,⟨Z486,(R u65 Z1695 65),Z2877,(R (R (R Z5862 u60 60) u63 63) u124 124)⟩,⟨(R Z700 u110 110),(R (R Z1976 u110 110) u118 118),Z3764,(R Z6887 u82 82)⟩,⟨Z1003,(R Z2238 u123 123),(R (R Z4901 u60 60) u124 124),(R Z7494 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7641 u52 52),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1074,(R Z2347 u125 125),Z5062⟩,⟨Z334,(R (R Z1391 u92 92) u123 123),Z2658,(R (R Z5573 u29 29) u53 53)⟩,⟨(R u28 Z549 28),(R Z1760 u100 100),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R u61 (R Z6519 u44 44) 61)⟩,⟨Z795,Z2070,(R (R Z4044 u60 60) u124 124),(R Z6988 u44 44)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7808 u44 44),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1165 71),Z2444,(R (R Z5190 u60 60) u124 124)⟩,⟨(R u65 Z418 65),(R Z1499 u125 125),Z2758,(R (R Z5759 u60 60) u124 124)⟩,⟨(R Z593 u92 92),(R u36 Z1831 36),Z3428,(R Z6762 u52 52)⟩,⟨Z879,(R u121 Z2125 121),Z4748,(R Z7078 u44 44)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1220,(R (R Z2503 u110 110) u128 128),(R (R Z5325 u60 60) u124 124)⟩,⟨Z467,(R Z1600 u96 96),Z2860,(R (R (R (R Z5833 u45 45) u53 53) u60 60) u124 124)⟩,⟨Z651,Z1923,Z3710,Z6832⟩,⟨Z970,(R (R (R Z2210 u41 41) u44 44) u59 59),(R (R Z4857 u60 60) u124 124),(R Z7430 u44 44)⟩⟩,⟨⟨Z297,(R u121 Z1279 121),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R Z5462 u60 60) u124 124)⟩,⟨Z490,(R u65 Z1703 65),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z5869 u53 53) u60 60) u124 124)⟩,⟨(R u71 Z739 71),(R u71 Z2013 71),Z3782,(R Z6918 u82 82)⟩,⟨(R (R Z1018 u82 82) u92 92),Z2269,(R (R Z4935 u60 60) u124 124),(R (R Z7510 u52 52) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7707,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1079,Z2430,(R (R Z5086 u60 60) u124 124)⟩,⟨(R u71 Z362 71),(R u32 (R u28 Z1399 28) 32),(R Z2664 u123 123),(R (R (R Z5584 u29 29) u60 60) u124 124)⟩,⟨(R u28 Z558 28),(R Z1764 u100 100),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u61 (R Z6683 u52 52) 61)⟩,⟨(R Z805 u96 96),(R Z2077 u100 100),(R (R Z4306 u60 60) u124 124),(R Z7018 u44 44)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z7825 u52 52),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1172 71),Z2450,(R (R Z5231 u29 29) u53 53)⟩,⟨(R u65 Z427 65),(R u126 (R u94 Z1544 94) 126),(R (R Z2769 u118 118) u125 125),(R (R Z5781 u60 60) u124 124)⟩,⟨(R Z597 u92 92),Z1898,Z3534,Z6788⟩,⟨Z944,Z2136,(R (R Z4766 u60 60) u124 124),(R Z7163 u44 44)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z1229 u96 96),(R u121 Z2535 121),(R (R Z5380 u60 60) u124 124)⟩,⟨Z476,(R u32 (R u28 Z1611 28) 32),Z2866,(R Z5842 u63 63)⟩,⟨Z657,(R (R Z1950 u46 46) u54 54),Z3716,(R Z6859 u44 44)⟩,⟨(R u28 Z975 28),Z2217,(R (R (R Z4881 u45 45) u60 60) u124 124),Z7463⟩⟩,⟨⟨(R u71 Z321 71),(R u28 Z1302 28),(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R Z5492 u60 60) u124 124)⟩,⟨Z514,(R u36 Z1723 36),Z2910,(R u61 Z6043 61)⟩,⟨(R u71 Z746 71),(R u71 Z2021 71),Z3826,(R Z6928 u44 44)⟩,⟨(R (R Z1022 u82 82) u92 92),(R (R Z2289 u100 100) u124 124),(R (R (R Z4977 u29 29) u60 60) u124 124),(R (R Z7535 u44 44) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7714 u44 44),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u94 Z1104 94),Z2434,(R (R Z5146 u60 60) u124 124)⟩,⟨(R u71 Z366 71),(R u32 (R u28 Z1411 28) 32),Z2699,(R (R (R Z5730 u45 45) u60 60) u124 124)⟩,⟨Z574,(R Z1813 u100 100),Z3351,Z6716⟩,⟨(R u65 Z849 65),(R Z2081 u100 100),(R (R Z4408 u29 29) u53 53),(R Z7054 u82 82)⟩⟩,⟨⟨Z162,Z1182,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5283 u60 60) u124 124)⟩,⟨Z436,Z1553,Z2852,(R (R Z5800 u60 60) u124 124)⟩,⟨Z632,Z1903,Z3620,(R Z6795 u82 82)⟩,⟨Z952,Z2164,(R (R Z4782 u60 60) u124 124),(R Z7293 u82 82)⟩⟩,⟨⟨Z270,(R Z1233 u96 96),(R u121 Z2544 121),Z5403⟩,⟨Z481,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2873,(R (R (R Z5852 u60 60) u63 63) u124 124)⟩,⟨Z680,Z1963,Z3759,(R Z6874 u44 44)⟩,⟨Z982,Z2228,Z4889,(R Z7470 u44 44)⟩⟩,⟨⟨(R u71 Z326 71),(R u28 Z1347 28),(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R Z5506 u60 60) u124 124)⟩,⟨Z535,Z1743,(R (R Z2925 u118 118) u128 128),(R u61 Z6083 61)⟩,⟨Z758,(R u36 Z2041 36),Z3831,Z6941⟩,⟨Z1056,(R (R Z2294 u100 100) u124 124),Z5037,(R (R (R Z7562 u44 44) u52 52) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z7614 u44 44),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1070,(R (R Z2344 u110 110) u125 125),(R (R Z5049 u60 60) u124 124)⟩,⟨(R u71 Z331 71),Z1384,Z2651,(R (R (R Z5562 u29 29) u45 45) u53 53)⟩,⟨Z544,Z1757,(R u121 Z2961 121),(R (R u61 (R Z6387 u44 44) 61) u82 82)⟩,⟨Z785,Z2058,Z3875,(R Z6978 u44 44)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7799 u44 44),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1158 71),Z2440,(R (R Z5181 u60 60) u124 124)⟩,⟨Z386,Z1484,(R (R Z2717 u100 100) u124 124),(R (R (R Z5748 u53 53) u60 60) u124 124)⟩,⟨Z585,(R u36 Z1819 36),Z3413,(R Z6744 u44 44)⟩,⟨(R Z859 u82 82),(R u121 Z2119 121),Z4733,Z7069⟩⟩,⟨⟨(R Z190 u100 100),Z1209,Z2489,(R (R (R Z5308 u53 53) u60 60) u124 124)⟩,⟨Z459,Z1595,Z2857,(R (R (R Z5821 u45 45) u60 60) u124 124)⟩,⟨Z647,Z1920,Z3677,(R Z6814 u44 44)⟩,⟨Z966,(R (R Z2185 u110 110) u122 122),Z4849,(R Z7375 u52 52)⟩⟩,⟨⟨Z294,(R u121 Z1274 121),Z2556,(R (R Z5415 u60 60) u124 124)⟩,⟨Z487,(R u65 Z1698 65),Z2878,(R (R (R Z5864 u53 53) u60 60) u124 124)⟩,⟨(R u7 Z710 7),(R u71 Z2007 71),Z3775,Z6888⟩,⟨Z1006,(R Z2239 u123 123),(R (R (R Z4903 u60 60) u63 63) u124 124),(R (R Z7499 u52 52) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7656 u44 44),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1075,Z2401,Z5063⟩,⟨(R u7 Z335 7),(R (R Z1392 u92 92) u123 123),(R Z2660 u123 123),(R (R (R Z5575 u29 29) u60 60) u124 124)⟩,⟨Z551,(R Z1761 u100 100),Z3257,(R u61 (R Z6527 u52 52) 61)⟩,⟨Z797,Z2071,Z4124,(R Z6990 u52 52)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7810 u52 52),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1167 71),Z2446,(R (R (R Z5192 u60 60) u63 63) u124 124)⟩,⟨(R u65 Z421 65),(R u126 (R u94 Z1533 94) 126),Z2761,Z5774⟩,⟨Z594,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3454,Z6764⟩,⟨Z882,(R u121 Z2126 121),(R (R Z4749 u60 60) u124 124),Z7113⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1221,(R (R Z2504 u110 110) u128 128),(R (R (R Z5338 u29 29) u60 60) u124 124)⟩,⟨Z469,(R Z1601 u96 96),Z2862,(R (R (R Z5835 u45 45) u60 60) u124 124)⟩,⟨Z652,Z1924,Z3712,Z6834⟩,⟨Z971,(R (R (R Z2212 u41 41) u44 44) u59 59),(R (R Z4866 u60 60) u124 124),(R Z7440 u44 44)⟩⟩,⟨⟨Z298,(R u121 Z1280 121),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5471 u60 60) u124 124)⟩,⟨Z491,(R u65 Z1704 65),(R (R Z2902 u54 54) u64 64),(R (R (R (R Z5871 u53 53) u60 60) u63 63) u124 124)⟩,⟨(R u71 Z740 71),(R u71 Z2016 71),Z3783,Z6919⟩,⟨(R Z1019 u82 82),Z2272,Z4945,(R Z7515 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7708 u44 44),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1082,Z2431,(R (R Z5100 u60 60) u124 124)⟩,⟨(R u71 Z363 71),(R u32 (R u28 Z1400 28) 32),(R Z2665 u123 123),(R (R (R (R Z5586 u29 29) u60 60) u63 63) u124 124)⟩,⟨(R u28 Z560 28),(R u36 Z1773 36),(R (R Z3261 u125 125) u128 128),(R u61 (R (R Z6695 u44 44) u52 52) 61)⟩,⟨(R Z807 u96 96),(R Z2078 u100 100),(R (R Z4308 u60 60) u124 124),(R Z7027 u44 44)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z7828 u44 44) u52 52),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1174 71),Z2451,(R (R (R Z5233 u29 29) u60 60) u124 124)⟩,⟨(R u65 Z428 65),(R u126 (R u94 Z1545 94) 126),(R (R Z2770 u118 118) u125 125),(R (R Z5786 u60 60) u124 124)⟩,⟨(R Z598 u92 92),Z1899,Z3570,(R Z6789 u44 44)⟩,⟨Z945,(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),Z4773,(R Z7198 u44 44)⟩⟩,⟨⟨Z247,(R Z1230 u96 96),(R u121 Z2538 121),(R (R Z5388 u60 60) u124 124)⟩,⟨Z477,(R u32 (R u28 Z1612 28) 32),Z2868,(R (R Z5845 u60 60) u124 124)⟩,⟨Z663,Z1951,Z3718,(R Z6861 u52 52)⟩,⟨Z976,Z2219,Z4884,(R Z7464 u44 44)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z1313 u25 25) u30 30) u58 58),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R Z5497 u60 60) u124 124)⟩,⟨Z522,(R u36 Z1724 36),Z2911,(R (R u61 Z6047 61) u82 82)⟩,⟨(R u71 Z748 71),(R u71 Z2022 71),Z3827,(R Z6932 u82 82)⟩,⟨Z1050,(R Z2291 u124 124),(R (R Z5019 u60 60) u124 124),(R (R Z7542 u44 44) u82 82)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7723 u44 44),Z35,Z35⟩,(R u94 Z1110 94),Z2435,(R (R Z5155 u60 60) u124 124)⟩,⟨(R u71 Z367 71),(R u94 Z1475 94),Z2705,Z5732⟩,⟨Z576,(R Z1814 u100 100),Z3352,(R Z6727 u44 44)⟩,⟨(R u65 Z851 65),(R Z2082 u100 100),(R (R (R Z4414 u29 29) u60 60) u124 124),Z7055⟩⟩,⟨⟨Z181,(R u32 Z1193 32),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z5290 u45 45) u60 60) u124 124)⟩,⟨Z440,Z1590,Z2853,(R (R Z5805 u60 60) u124 124)⟩,⟨Z635,Z1905,Z3653,(R Z6799 u82 82)⟩,⟨Z954,Z2166,Z4792,Z7294⟩⟩,⟨⟨Z286,(R Z1234 u96 96),(R u121 Z2547 121),(R (R Z5406 u60 60) u124 124)⟩,⟨Z482,(R u65 Z1689 65),Z2874,(R (R Z5855 u60 60) u124 124)⟩,⟨(R u94 Z684 94),(R (R Z1971 u110 110) u118 118),Z3760,(R Z6876 u52 52)⟩,⟨(R u28 Z984 28),Z2230,(R (R Z4892 u60 60) u124 124),(R Z7479 u44 44)⟩⟩,⟨⟨(R u71 Z327 71),(R u28 Z1349 28),Z2640,(R (R (R Z5508 u60 60) u63 63) u124 124)⟩,⟨Z538,Z1744,(R (R Z2926 u118 118) u128 128),(R u61 (R Z6163 u52 52) 61)⟩,⟨(R u32 Z770 32),(R u36 Z2042 36),Z3854,(R Z6942 u44 44)⟩,⟨Z1058,Z2332,(R (R Z5040 u60 60) u124 124),Z7581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7636,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1072,(R (R Z2345 u110 110) u125 125),(R (R (R Z5052 u53 53) u60 60) u124 124)⟩,⟨(R u71 Z332 71),(R (R Z1389 u92 92) u123 123),Z2652,(R (R (R (R Z5564 u29 29) u45 45) u60 60) u124 124)⟩,⟨Z545,Z1758,(R u121 Z2962 121),(R (R u61 (R Z6395 u52 52) 61) u82 82)⟩,⟨Z788,Z2059,Z3881,(R Z6980 u52 52)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7801 u52 52),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1161 71),Z2441,(R (R Z5185 u60 60) u124 124)⟩,⟨(R u1 Z392 1),Z1485,(R (R Z2718 u100 100) u124 124),(R (R Z5750 u60 60) u124 124)⟩,⟨Z587,(R u36 Z1822 36),Z3415,Z6749⟩,⟨Z875,(R u121 Z2121 121),Z4735,Z7075⟩⟩,⟨⟨(R Z191 u100 100),Z1212,Z2498,(R (R Z5310 u60 60) u124 124)⟩,⟨Z461,Z1597,Z2858,(R (R (R Z5826 u45 45) u60 60) u124 124)⟩,⟨Z649,Z1921,Z3707,(R Z6816 u52 52)⟩,⟨Z968,(R (R Z2187 u110 110) u122 122),Z4852,(R Z7379 u44 44)⟩⟩,⟨⟨Z295,(R u121 Z1276 121),Z2560,(R (R (R Z5417 u60 60) u63 63) u124 124)⟩,⟨Z488,(R u65 Z1700 65),Z2888,(R (R Z5866 u60 60) u124 124)⟩,⟨(R u71 Z733 71),(R u71 Z2010 71),Z3776,Z6894⟩,⟨Z1015,(R Z2240 u123 123),Z4914,(R Z7505 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7701 u44 44),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1076,Z2428,(R Z5069 u53 53)⟩,⟨(R u7 Z339 7),(R Z1393 u123 123),(R Z2661 u123 123),(R (R (R Z5579 u29 29) u60 60) u124 124)⟩,⟨(R u28 Z552 28),(R Z1762 u100 100),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u61 (R Z6639 u44 44) 61)⟩,⟨Z799,Z2072,(R (R Z4184 u60 60) u124 124),(R Z7012 u44 44)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z7813 u44 44) u52 52),(R Z87 u82 82),(R Z87 u82 82)⟩,(R u71 Z1169 71),Z2448,(R (R Z5206 u60 60) u124 124)⟩,⟨(R u65 Z422 65),(R u126 (R u94 Z1535 94) 126),(R (R Z2766 u118 118) u125 125),(R (R Z5777 u60 60) u124 124)⟩,⟨(R Z595 u92 92),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3455,Z6785⟩,⟨Z917,(R u121 Z2128 121),(R Z4750 u63 63),(R Z7150 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1224,(R Z2505 u128 128),Z5370⟩,⟨Z470,(R Z1602 u96 96),Z2864,(R (R (R (R Z5837 u45 45) u60 60) u63 63) u124 124)⟩,⟨Z653,Z1928,Z3713,(R Z6835 u44 44)⟩,⟨(R u28 Z972 28),(R (R (R Z2213 u41 41) u44 44) u59 59),Z4870,(R Z7457 u44 44)⟩⟩,⟨⟨(R u71 Z318 71),Z1282,Z2589,(R (R Z5479 u60 60) u124 124)⟩,⟨Z492,Z1706,(R (R Z2903 u52 52) u64 64),(R (R (R Z5872 u60 60) u63 63) u124 124)⟩,⟨(R u71 Z742 71),(R u71 Z2018 71),Z3784,Z6925⟩,⟨(R (R Z1020 u82 82) u92 92),Z2275,(R (R Z4950 u60 60) u124 124),(R (R Z7518 u44 44) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7710 u52 52),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1088,Z2432,(R (R (R Z5113 u29 29) u60 60) u124 124)⟩,⟨(R u71 Z364 71),(R u32 (R u28 Z1405 28) 32),Z2693,(R (R Z5715 u60 60) u124 124)⟩,⟨(R u28 Z563 28),Z1805,(R (R Z3263 u123 123) u125 125),Z6713⟩,⟨(R Z808 u96 96),(R Z2079 u100 100),(R (R Z4362 u60 60) u124 124),Z7038⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z7844 u44 44) u52 52),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1175 71),Z2452,(R (R Z5266 u60 60) u124 124)⟩,⟨(R u65 Z430 65),(R u126 (R u94 Z1546 94) 126),(R Z2771 u125 125),(R (R (R Z5788 u60 60) u63 63) u124 124)⟩,⟨Z599,Z1900,Z3615,(R Z6791 u52 52)⟩,⟨Z947,(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),Z4778,(R Z7200 u52 52)⟩⟩,⟨⟨Z267,Z1231,(R u121 Z2541 121),(R (R (R Z5395 u45 45) u60 60) u124 124)⟩,⟨Z479,(R u32 Z1614 32),Z2869,(R (R (R Z5848 u53 53) u60 60) u124 124)⟩,⟨(R (R Z676 u30 30) u46 46),Z1954,Z3719,(R Z6865 u44 44)⟩,⟨(R u28 Z978 28),Z2220,Z4886,(R Z7466 u52 52)⟩⟩,⟨⟨(R u71 Z324 71),(R u94 Z1320 94),(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R Z5501 u60 60) u124 124)⟩,⟨Z525,(R u36 Z1726 36),Z2914,(R u61 Z6059 61)⟩,⟨(R u71 Z749 71),(R u71 Z2023 71),Z3828,Z6933⟩,⟨Z1053,(R (R Z2292 u100 100) u124 124),(R (R Z5027 u60 60) u124 124),(R (R Z7548 u44 44) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7725 u52 52),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u94 Z1116 94),Z2437,(R (R Z5163 u60 60) u124 124)⟩,⟨(R u71 Z368 71),(R u94 Z1476 94),(R (R Z2713 u100 100) u124 124),(R (R Z5736 u60 60) u124 124)⟩,⟨Z577,(R Z1815 u100 100),Z3353,Z6731⟩,⟨(R u65 Z853 65),(R u121 Z2112 121),(R (R (R Z4416 u29 29) u60 60) u124 124),Z7061⟩⟩,⟨⟨Z184,Z1195,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z5296 u60 60) u124 124)⟩,⟨Z452,Z1591,Z2854,(R (R (R Z5812 u53 53) u60 60) u124 124)⟩,⟨Z641,Z1911,Z3654,(R (R Z6802 u44 44) u82 82)⟩,⟨Z958,Z2171,(R (R Z4797 u60 60) u124 124),Z7300⟩⟩,⟨⟨Z289,(R u121 Z1265 121),(R u121 Z2548 121),(R Z5407 u63 63)⟩,⟨Z484,(R u65 Z1692 65),Z2875,(R (R (R Z5858 u53 53) u60 60) u124 124)⟩,⟨Z689,(R (R Z1974 u110 110) u118 118),Z3762,(R (R Z6879 u44 44) u52 52)⟩,⟨(R u28 Z987 28),Z2233,(R (R Z4896 u60 60) u124 124),(R (R Z7484 u44 44) u52 52)⟩⟩,⟨⟨(R u71 Z328 71),Z1378,Z2643,(R (R (R Z5540 u29 29) u60 60) u124 124)⟩,⟨Z540,Z1746,(R Z2927 u118 118),(R u61 Z6307 61)⟩,⟨Z771,Z2044,Z3861,(R Z6952 u82 82)⟩,⟨Z1062,Z2334,Z5042,(R Z7584 u44 44)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18079 ok18079)
