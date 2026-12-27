import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s36414 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918820095219302428) (lf 7010456379322219577356) (lf 155653)) (node (lf 3825606693) (lf 954848891365916700) (lf 7305739406784581795878) (lf 3825606693)) (node (lf 12248998395249496195084) (lf 954865384040333370) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1080995317645164718) (lf 1130534358420930582) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 80999653353768227677749252) (lf 116557561364534) (lf 747682203089190932) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 900814490588217388) (lf 891820485338775620) (lf 16040583343)) (node (lf 121510599237829) (lf 9150666034429723279432) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905708437688) (lf 138000521297968) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5838921751) (lf 1026937269984591883) (lf 6272631657866327261206) (lf 5838921751)) (node (lf 1126004372998013082) (lf 900818888634728500) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1558297154224275482) (lf 117654187360342) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260711) (lf 828744803935518742) (lf 3260711) (lf 3260711))) (node (node (lf 6375858207) (lf 136348502573176) (lf 7305703374689027883040) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 109959619084342) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808136231) (lf 9150666050922397696102) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 882806691161735224) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335431) (lf 900814492802809900) (lf 7231862344203410636812) (lf 1335431)) (node (lf 6862972516324592599178) (lf 1080949679992864796) (lf 909818391173873702) (lf 6862972516324592599178)) (node (lf 1695823) (lf 1080966172667281466) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 1130494776672829472) (lf 974947) (lf 974947))) (node (node (lf 1187979) (lf 900822189384204346) (lf 792723697592205332) (lf 1187979)) (node (lf 3959873587) (lf 963864884297777196) (lf 999910174259544138) (lf 3959873587)) (node (lf 119311441748167) (lf 1080976068271882316) (lf 119311441748167) (lf 119311441748167)) (node (lf 1040497) (lf 138001997496390) (lf 1040497) (lf 1040497))) (node (node (lf 5973155873) (lf 1080981565829988363) (lf 7231916392896497319958) (lf 5973155873)) (node (lf 12416589985) (lf 954862085505450036) (lf 12416589985) (lf 12416589985)) (node (lf 105785658223678075989245982) (lf 8855473100950141190230) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244337) (lf 747685508200841248) (lf 3244337) (lf 3244337))) (node (node (lf 10805813393) (lf 810733698457960476) (lf 6494001601647080685604) (lf 10805813393)) (node (lf 7896134315035445444742) (lf 117653784674358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 138001058431032) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408225) (lf 107761266982980) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 98965375074356) (lf 8191120057635816423436) (lf 9463472261)) (node (lf 95119232770189) (lf 7379508371979579588652) (lf 8781532978078582079530) (lf 95119232770189)) (node (lf 16040845519) (lf 8486421118188385828936) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 1130514568150859812) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 918844284475113544) (lf 792726996127137812) (lf 2214731789)) (node (lf 134152768102578) (lf 1080958476085887020) (lf 134152768102578) (lf 134152768102578)) (node (lf 9076798002144061472918) (lf 112158642618444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3383707) (lf 693631317556019212) (lf 3383707) (lf 3383707))) (node (node (lf 102815008776339) (lf 125351037239307) (lf 891795196571336726) (lf 102815008776339)) (node (lf 15235342531) (lf 1035926877187604532) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 126450951569498) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 90169080938532) (lf 3506491) (lf 3506491))) (node (node (lf 3557138469) (lf 963856087936057372) (lf 792723699739787300) (lf 3557138469)) (node (lf 12101532535098123534404) (lf 131948912312374) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7047258185) (lf 1130494775330652172) (lf 7047258185) (lf 7047258185)) (node (lf 3506539) (lf 999917873659625560) (lf 3506539) (lf 3506539)))) (node (node (node (lf 900799099506311300) (lf 1035926879402246196) (lf 8781559983183671934988) (lf 900799099506311300)) (node (lf 7449485359) (lf 94565113970732) (lf 882806689014251576) (lf 7449485359)) (node (lf 6107603027) (lf 1035937872303882312) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 1130534359494672422) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812127763) (lf 954875276826345483) (lf 972888576092618772) (lf 1812127763)) (node (lf 8120639543) (lf 954862082686631988) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 1035944469373648980) (lf 8120901717) (lf 8120901717)) (node (lf 3293463) (lf 91268592222228) (lf 3293463) (lf 3293463))) (node (node (lf 121506840682637) (lf 1080989262411497483) (lf 6272631660065350516762) (lf 121506840682637)) (node (lf 125907840311491) (lf 900822184887795766) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603336999258325028) (lf 131948912394336) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195211) (lf 792727002032767018) (lf 3195211) (lf 3195211))) (node (node (lf 1026919682631049348) (lf 7822320292945868685340) (lf 7969885242734605287460) (lf 1026919682631049348)) (node (lf 58829979607107) (lf 7527172404258653405242) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 138001460477972) (lf 15906480301) (lf 15906480301)) (node (lf 3408249) (lf 76971182817292) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548875) (lf 963856091493089308) (lf 6051252709085342334988) (lf 548875)) (node (lf 10920940896786848202788) (lf 8486466129995403804700) (lf 8191183122324250886182) (lf 10920940896786848202788)) (node (lf 130305886871749) (lf 8855401027962940342330) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856913457) (lf 1130496975293464602) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95118293082253) (lf 9060483126) (lf 972862187813158932) (lf 95118293082253)) (node (lf 11216124826914795126800) (lf 918828888426643500) (lf 972885278631592004) (lf 11216124826914795126800)) (node (lf 1098999269653364932) (lf 954875277631717452) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056379) (lf 138001058168888) (lf 2056379) (lf 2056379))) (node (node (lf 963857191810515078) (lf 116557293273172) (lf 7969732112650693017622) (lf 963857191810515078)) (node (lf 34638576148527) (lf 918833286070501428) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832803997) (lf 1117010363385856086) (lf 14832803997) (lf 14832803997)) (node (lf 3457321) (lf 82472499544086) (lf 3457321) (lf 3457321))) (node (node (lf 14966595743) (lf 774704901438930972) (lf 828750297735561248) (lf 14966595743)) (node (lf 56630687899719) (lf 112156629106742) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 131949851967594) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424599) (lf 999900281473581112) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597579) (lf 94567328858156) (lf 7969732107153134878732) (lf 1597579)) (node (lf 837765199679471754) (lf 9150611967044938924060) (lf 91266445082662) (lf 837765199679471754)) (node (lf 7449747535) (lf 1026922978078392378) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 1130512368859136032) (lf 811059) (lf 811059))) (node (node (lf 1695889) (lf 963872580610506763) (lf 891802890870751252) (lf 1695889)) (node (lf 12550824099) (lf 963864885371519020) (lf 118754235842640) (lf 12550824099)) (node (lf 122610110881943) (lf 112157300359244) (lf 122610110881943) (lf 122610110881943)) (node (lf 925793) (lf 138002265931850) (lf 925793) (lf 925793))) (node (node (lf 1261056277933719574) (lf 6443188235) (lf 828744800177422358) (lf 1261056277933719574)) (node (lf 104465954111648) (lf 8486466143189543338036) (lf 104465954111648) (lf 104465954111648)) (node (lf 14966964382) (lf 9150666042126304673878) (lf 14966964382) (lf 14966964382)) (node (lf 3391797) (lf 891800696276959264) (lf 3391797) (lf 3391797))) (node (node (lf 2885984291) (lf 7822230220953321111580) (lf 7969741127546529169444) (lf 2885984291)) (node (lf 8486466157489704943750) (lf 117654858416182) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274597) (lf 138002266390602) (lf 7047274597) (lf 7047274597)) (node (lf 3391845) (lf 1071964472581406788) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221601413) (lf 918833289358835764) (lf 792710507210866700) (lf 13221601413)) (node (lf 130304007577765) (lf 810742497369554988) (lf 999892582744703018) (lf 130304007577765)) (node (lf 62127843418185) (lf 954873078608461896) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859763) (lf 1130525563267301412) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 109960223211592) (lf 882806686598234132) (lf 5436088337)) (node (lf 34638441930775) (lf 9150611975841031946284) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106603593) (lf 963886874530332756) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260685) (lf 765688911594078220) (lf 3260685) (lf 3260685))) (node (node (lf 837755303000948874) (lf 131950455947360) (lf 909809595080851478) (lf 837755303000948874)) (node (lf 42336097181763) (lf 98964503003188) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504023779) (lf 8456585306) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 1071946880395362340) (lf 3350935) (lf 3350935))) (node (node (lf 99517413499043) (lf 1080949679992520732) (lf 7453313358275015016484) (lf 99517413499043)) (node (lf 110514274869385) (lf 125351439925302) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121032777) (lf 1130514566540247052) (lf 8121032777) (lf 8121032777)) (node (lf 3285391) (lf 130851011412072) (lf 3285391) (lf 3285391)))) (node (node (node (lf 109960827576452) (lf 1080962875944468532) (lf 720658405899026452) (lf 109960827576452)) (node (lf 4228243495) (lf 7379535393577343860780) (lf 909828285167910968) (lf 4228243495)) (node (lf 14295916691) (lf 109959619280968) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 1130511270018580522) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 112159514951756) (lf 999917870841004052) (lf 12013756563)) (node (lf 991289) (lf 98963160481844) (lf 991289) (lf 991289)) (node (lf 8120901705) (lf 116556689047636) (lf 8120901705) (lf 8120901705)) (node (lf 3162395) (lf 107761266884628) (lf 3162395) (lf 3162395))) (node (node (lf 120956816408716) (lf 1117019160485757030) (lf 8191183115727181119514) (lf 120956816408716)) (node (lf 112713432342661) (lf 102260621656118) (lf 112713432342661) (lf 112713432342661)) (node (lf 125909316706469) (lf 131949851967584) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391821) (lf 909820592344612906) (lf 3391821) (lf 3391821))) (node (node (lf 88859811120685952352403462) (lf 8855337961075482624028) (lf 999889283538616356) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 9150485882748046737466) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574827) (lf 1130491477466808342) (lf 69826572574827) (lf 69826572574827)) (node (lf 3506553) (lf 1071933684510261260) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026906486276390940) (lf 7010483400919983849484) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 85768350154780) (lf 8191210143922015158310) (lf 1400875)) (node (lf 121509793800333) (lf 1035930175722438714) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454063665) (lf 1130511268944838682) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112710479093893) (lf 126453166161974) (lf 765699900402040852) (lf 112710479093893)) (node (lf 11879686289) (lf 918828890439909420) (lf 8781560015069509140550) (lf 11879686289)) (node (lf 52232775720983) (lf 963882476886474828) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941725) (lf 1130514569895690302) (lf 1941725) (lf 1941725))) (node (node (lf 3825393685) (lf 117653784674315) (lf 7231871356900223533078) (lf 3825393685)) (node (lf 11732412989545260630046) (lf 918833288486420532) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034775) (lf 117654858498134) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 720660611901685786) (lf 3309867) (lf 3309867))) (node (node (lf 12819095703) (lf 7822194192156302082076) (lf 8191264183819008819232) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 112158642372662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 16845438996) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440987) (lf 909831587460890686) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7158066364012550996100) (lf 1026915282369413164) (lf 6789149493632830849036) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 1035913684658733084) (lf 999890383721447462) (lf 24741897609229)) (node (lf 6375989319) (lf 1080966172667363386) (lf 6375989319) (lf 6375989319)) (node (lf 2056437) (lf 1130534359092019232) (lf 2056437) (lf 2056437))) (node (node (lf 1302663) (lf 102261024309255) (lf 999889283538255892) (lf 1302663)) (node (lf 31339638464533) (lf 94564443177004) (lf 999917871512141912) (lf 31339638464533)) (node (lf 122609976631495) (lf 8486529206778466173004) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227907) (lf 1130534361910591562) (lf 3227907) (lf 3227907))) (node (node (lf 50031738740763) (lf 126453166162010) (lf 8781478923887937257494) (lf 50031738740763)) (node (lf 5033730115) (lf 98962489688116) (lf 5033730115) (lf 5033730115)) (node (lf 6510338137) (lf 126450683084890) (lf 6510338137) (lf 6510338137)) (node (lf 3522869) (lf 87970057879584) (lf 3522869) (lf 3522869))) (node (node (lf 12013838499) (lf 8412526031313100505116) (lf 7231889378995314442276) (lf 12013838499)) (node (lf 57729259987013) (lf 6443188278) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755017) (lf 16845439080) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539301) (lf 999907978054975558) (lf 3539301) (lf 3539301)))) (node (node (node (lf 319495) (lf 963869285632622644) (lf 828739302619283468) (lf 319495)) (node (lf 1062946280693907620) (lf 810742499382820908) (lf 8191327243009885143088) (lf 1062946280693907620)) (node (lf 53331750363153) (lf 963880277863219272) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007269) (lf 1103483074916057126) (lf 2007269) (lf 2007269))) (node (node (lf 11879456909) (lf 109960223260744) (lf 101162049536020) (lf 11879456909)) (node (lf 93696104730989123407855638) (lf 1035922480751755308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882121) (lf 8855401042256591503444) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211535) (lf 909804099670196236) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 136347495694347) (lf 999881587628425238) (lf 18143888236557)) (node (lf 55531042054213) (lf 1026919679543509044) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 125351439925344) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 855775197792813094) (lf 3227973) (lf 3227973))) (node (node (lf 125906229502117) (lf 7527109337371195686940) (lf 7969849213937586257956) (lf 125906229502117)) (node (lf 972888033719779464) (lf 126450951569462) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1630363545428901930) (lf 137998775795732) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359091) (lf 747674506507747340) (lf 3359091) (lf 3359091)))) (node (node (node (lf 614411) (lf 102258474139655) (lf 792716001010696212) (lf 614411)) (node (lf 11879702695) (lf 837764095133827116) (lf 999900279326097464) (lf 11879702695)) (node (lf 1744981) (lf 1026930674659786824) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 1130525563669954602) (lf 16577781975) (lf 16577781975))) (node (node (lf 5704491029) (lf 1080976068271767563) (lf 130849266532372) (lf 5704491029)) (node (lf 34638576050203) (lf 7379535397975390371892) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762026697) (lf 1035944469642133588) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293467) (lf 122054918258708) (lf 3293467) (lf 3293467))) (node (node (lf 2214846487) (lf 126453166358630) (lf 8191093047033168429088) (lf 2214846487)) (node (lf 125908377247941) (lf 102261695397942) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099004218327990436) (lf 1035953267077333092) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178833) (lf 855780695350951984) (lf 3178833) (lf 3178833))) (node (node (lf 126455515504774) (lf 918820093004709916) (lf 1071946878650482724) (lf 126455515504774)) (node (lf 112163810721930) (lf 8486421110491804434490) (lf 112163810721930) (lf 112163810721930)) (node (lf 110621361578709332299202606) (lf 1130500273559961622) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3416479) (lf 7231799293808627335180) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 1116978478823964700) (lf 7969714092754625363980) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 85770363420700) (lf 891803991053746214) (lf 90068884478223274941366282)) (node (lf 1062962225558880396) (lf 102263037837370) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507124990128) (lf 1130525562596212762) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7527046280383705464964) (lf 131950724382774) (lf 972865486348091412) (lf 7527046280383705464964)) (node (lf 1080961229026328720) (lf 8486457131592242069548) (lf 1071965570347958342) (lf 1080961229026328720)) (node (lf 103367511432038939215151126) (lf 9150548943038434689100) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523604031) (lf 138001460822078) (lf 8523604031) (lf 8523604031))) (node (node (lf 5973155863) (lf 1026938371845161046) (lf 8191102048734865047574) (lf 5973155863)) (node (lf 105015844126878) (lf 8412670159695316156468) (lf 105015844126878) (lf 105015844126878)) (node (lf 69825364451415) (lf 8486529212276024311894) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457325) (lf 84671522799642) (lf 3457325) (lf 3457325))) (node (node (lf 1318945) (lf 8412490002516081475612) (lf 8191327234213792120864) (lf 1318945)) (node (lf 127008023060679) (lf 1035944469373550646) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108016365720846502) (lf 137999716253732) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211615) (lf 104462732296254) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630618117) (lf 94566456066059) (lf 7305676342096147333132) (lf 4630618117)) (node (lf 1351104630041640972) (lf 1080949680932519964) (lf 7453277332776530870314) (lf 1351104630041640972)) (node (lf 14966972619) (lf 7896125307828606435400) (lf 14966972619) (lf 14966972619)) (node (lf 2056439) (lf 1103483074781839396) (lf 2056439) (lf 2056439))) (node (node (lf 1695903) (lf 102263910383674) (lf 855775192826560532) (lf 1695903)) (node (lf 1387137825643986964) (lf 94566456442924) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061571270) (lf 8855473095452583051340) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3350935) (lf 138003608305758) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897410068490) (lf 136348770959450) (lf 7453367393773962166294) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 1080962874132348980) (lf 14161584323) (lf 14161584323)) (node (lf 6510338081) (lf 8456503386) (lf 6510338081) (lf 6510338081)) (node (lf 3522871) (lf 828752500516913188) (lf 3522871) (lf 3522871))) (node (node (lf 15235080355) (lf 810733703289798684) (lf 765702103586127908) (lf 15235080355)) (node (lf 48933703852101) (lf 8456454198) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454227529) (lf 1130485979237498892) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359083) (lf 111059802062922) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1368199) (lf 98962489376779) (lf 8781532961585907662860) (lf 1368199)) (node (lf 1433647) (lf 94564040228908) (lf 7969849224932702535736) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 1080973869248626760) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523817079) (lf 1130514568285077542) (lf 8523817079) (lf 8523817079))) (node (node (lf 792721505079361672) (lf 109958276907019) (lf 107757508788244) (lf 792721505079361672)) (node (lf 3825655861) (lf 1080958477025542188) (lf 3825655861) (lf 3825655861)) (node (lf 66526963769429) (lf 1026937269984641108) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326223) (lf 82472499068948) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305586188) (lf 8456503307) (lf 6272613645666841002010) (lf 1279039888305586188)) (node (lf 97926681115943860034904068) (lf 98964503085108) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731139264549) (lf 126450951569504) (lf 57731139264549) (lf 57731139264549)) (node (lf 3260743) (lf 972868788104658982) (lf 3260743) (lf 3260743))) (node (node (lf 1026919682631049378) (lf 837755299040804892) (lf 7969876235535350530084) (lf 1026919682631049378)) (node (lf 1663051) (lf 136347495776310) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 137999849668628) (lf 16175177933) (lf 16175177933)) (node (lf 3506547) (lf 855760899175251980) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1663115) (lf 109955995058187) (lf 972859988789870612) (lf 1663115)) (node (lf 12819226795) (lf 7527172396562072010796) (lf 909831583702794302) (lf 12819226795)) (node (lf 1531270608053633044) (lf 1035937873914544200) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 66527500640313) (lf 1130507971886301232) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237015) (lf 116554273030155) (lf 8191048005539336503318) (lf 1237015)) (node (lf 105015911276715) (lf 837768493851426868) (lf 105015911276715) (lf 105015911276715)) (node (lf 136354006221000) (lf 116556689129556) (lf 136354006221000) (lf 136354006221000)) (node (lf 3522845) (lf 720658412878430230) (lf 3522845) (lf 3522845))) (node (node (lf 4228112411) (lf 9060728938) (lf 7969741125347505913888) (lf 4228112411)) (node (lf 8412670172896167502018) (lf 918844280247222326) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029942616135) (lf 1080989263351119972) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375445) (lf 972874285662797872) (lf 3375445) (lf 3375445))) (node (node (lf 7046750245) (lf 8412670146501176623132) (lf 792724799251415078) (lf 7046750245)) (node (lf 44535388921869) (lf 954865382027067450) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957436235982) (lf 1130514567211335702) (lf 131957436235982) (lf 131957436235982)) (node (lf 85765531074571) (lf 675616916899020812) (lf 85765531074571) (lf 85765531074571)))))) (node (node (node (node (node (lf 286725) (lf 954848888546885643) (lf 7453178237092054122508) (lf 286725)) (node (lf 7046832165) (lf 963856088204754972) (lf 7453313359374526644262) (lf 7046832165)) (node (lf 1495239061920104460) (lf 963872580879171642) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407076245678) (lf 1130491477735243802) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000833945388945089052676) (lf 117656804573238) (lf 765696601867108372) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 9150485875051465343020) (lf 909834882237677636) (lf 8781505959783715651750)) (node (lf 9003002018649834406084) (lf 1080973870188331080) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521802424) (lf 1130534360165761072) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84023517546408279781031942) (lf 1035944471588290644) (lf 6789140491931134230550) (lf 84023517546408279781031942)) (node (lf 1126002723126591642) (lf 900818889976905780) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1558297154224209946) (lf 1026938369496268886) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309863) (lf 882787999464062998) (lf 3309863) (lf 3309863))) (node (node (lf 10805829787) (lf 136347898544139) (lf 792721500716531744) (lf 10805829787)) (node (lf 8412670172896167501956) (lf 954875276826345526) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563847118798918) (lf 1080990362862747750) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539285) (lf 891813890416492600) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597575) (lf 918828887084204043) (lf 7305649320498383061004) (lf 1597575)) (node (lf 783720904639398026) (lf 1116978477548699676) (lf 8781559997477323096102) (lf 783720904639398026)) (node (lf 5436465227) (lf 1116994970223116346) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 1130496975696117792) (lf 974931) (lf 974931))) (node (node (lf 1187975) (lf 918836587893719098) (lf 828752495148040212) (lf 1187975)) (node (lf 12550840499) (lf 963864884700430380) (lf 111057654382666) (lf 12550840499)) (node (lf 119311441748119) (lf 112158642487372) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040481) (lf 1130525565549002822) (lf 1040481) (lf 1040481))) (node (node (lf 1261038684136980500) (lf 117656804900950) (lf 7305703369191469744150) (lf 1261038684136980500)) (node (lf 12752191664) (lf 963869282344288308) (lf 12752191664) (lf 12752191664)) (node (lf 14967029966) (lf 1035945570495938646) (lf 14967029966) (lf 14967029966)) (node (lf 3309873) (lf 792721504474628128) (lf 3309873) (lf 3309873))) (node (node (lf 88521290514576) (lf 6862999529118679597084) (lf 6789149506826970382372) (lf 88521290514576)) (node (lf 8486430125394151096454) (lf 117654187327542) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243941) (lf 138001461084222) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440993) (lf 972885280779075652) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074084997) (lf 837768496066019380) (lf 765688909446594572) (lf 11074084997)) (node (lf 130303739125925) (lf 7822230229749414133804) (lf 909820588586516522) (lf 130303739125925)) (node (lf 1071978770998051014) (lf 9150503904843137646664) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056403) (lf 134701180911652) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 954873081225707592) (lf 828755793682972692) (lf 3288473613)) (node (lf 134152566751396) (lf 1116987273641721900) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076798001593970114710) (lf 9150666036628746534988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 720652915320291340) (lf 3178765) (lf 3178765))) (node (node (lf 6862900449933387776138) (lf 126452897726560) (lf 909809593470238742) (lf 6862900449933387776138)) (node (lf 14161633475) (lf 98963160825908) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 1080990361923141722) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 972867688593031204) (lf 3522875) (lf 3522875))) (node (node (lf 6778363941) (lf 85768349859868) (lf 7969786163542802956324) (lf 6778363941)) (node (lf 12101532535098593321030) (lf 136347495694390) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 66528037642313) (lf 1130496974353940492) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539307) (lf 118756383457368) (lf 3539307) (lf 3539307)))) (node (node (node (lf 900799099506311300) (lf 98963160465419) (lf 76972793921548) (lf 900799099506311300)) (node (lf 3154468903) (lf 1080958476085542956) (lf 8781532985775163473976) (lf 3154468903)) (node (lf 6107619411) (lf 109958277103688) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 1130500274902138922) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 963882479772155980) (lf 111057654333460) (lf 10403111059)) (node (lf 466997) (lf 963869282075590708) (lf 466997) (lf 466997)) (node (lf 66526963769417) (lf 116555346870356) (lf 66526963769417) (lf 66526963769417)) (node (lf 3408153) (lf 96766150443028) (lf 3408153) (lf 3408153))) (node (node (lf 87971467575436) (lf 125352782102539) (lf 6493992588950267789338) (lf 87971467575436)) (node (lf 125908377182403) (lf 918836583665713206) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727093284) (lf 136347495776352) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3260747) (lf 855777396816068650) (lf 3260747) (lf 3260747))) (node (node (lf 1368103) (lf 900805693824106524) (lf 891802893152731172) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 7822320309438543102010) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080994217999302828) (lf 138003608223764) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3424633) (lf 972854491231715340) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286739) (lf 85767946993675) (lf 6125039685380314759180) (lf 286739)) (node (lf 1333122668064718884) (lf 8855401011470265925660) (lf 828753597881057318) (lf 1333122668064718884)) (node (lf 112713566560397) (lf 9150548933142830039098) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211025) (lf 1130500273828397082) (lf 7584211025) (lf 7584211025))) (node (node (lf 112710479126669) (lf 6442893323) (lf 84669374873620) (lf 112710479126669)) (node (lf 11879702701) (lf 8412634126500250615852) (lf 909835981749305414) (lf 11879702701)) (node (lf 1098999269854716100) (lf 8855392030659290234956) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2056429) (lf 1130534360702631992) (lf 2056429) (lf 2056429))) (node (node (lf 117657878806662) (lf 116556688949259) (lf 8191093041535610290198) (lf 117657878806662)) (node (lf 69823216705591) (lf 918833286473154612) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832738461) (lf 117656200626262) (lf 14832738461) (lf 14832738461)) (node (lf 3522857) (lf 972859992011636758) (lf 3522857) (lf 3522857))) (node (node (lf 10671579287) (lf 6862963500321660567580) (lf 828750299346173984) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 1035940071326974006) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526567) (lf 136347898544234) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490135) (lf 101164197412920) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335443) (lf 94564442800139) (lf 8191093036038052151308) (lf 1335443)) (node (lf 1417261) (lf 1026906485403975708) (lf 1071947978161913894) (lf 1417261)) (node (lf 5302214727) (lf 1035930175990972474) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 1130514567882424352) (lf 679987) (lf 679987))) (node (node (lf 1302667) (lf 963872584167505978) (lf 909817289648668692) (lf 1302667)) (node (lf 12550824083) (lf 8855401020266358947884) (lf 1071975465952673872) (lf 12550824083)) (node (lf 135804250415303) (lf 1080976068271931468) (lf 135804250415303) (lf 135804250415303)) (node (lf 3187075) (lf 1130522267282505802) (lf 3187075) (lf 3187075))) (node (node (lf 1261056277933719572) (lf 9328918618) (lf 7969822184643240591382) (lf 1261056277933719572)) (node (lf 12349472928) (lf 8855401024664405458996) (lf 12349472928) (lf 12349472928)) (node (lf 122609909481630) (lf 1080981566769725526) (lf 122609909481630) (lf 122609909481630)) (node (lf 3424565) (lf 87970057682976) (lf 3424565) (lf 3424565))) (node (node (lf 2886000675) (lf 7896017197248293535772) (lf 8191102056431446442020) (lf 2886000675)) (node (lf 1646665) (lf 1080981565829988406) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 16845439056) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424613) (lf 909835985507401798) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221798021) (lf 954862082686615563) (lf 8781442889593360089100) (lf 13221798021)) (node (lf 130304007577741) (lf 8486313016404165951532) (lf 828759095439196208) (lf 130304007577741)) (node (lf 44535388905489) (lf 9150539933640156676168) (lf 44535388905489) (lf 44535388905489)) (node (lf 1728691) (lf 1130534359360454692) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 109957203165195) (lf 891813885987192852) (lf 5436219409)) (node (lf 31339772698647) (lf 1026915281496997932) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882133) (lf 963886874932985940) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 792710509358350348) (lf 3293453) (lf 3293453))) (node (node (lf 837756402512576650) (lf 131948912312331) (lf 82470352060438) (lf 837756402512576650)) (node (lf 46734412161093) (lf 1026919678201331764) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 131949851967578) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 765703205245239334) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565667) (lf 1116978477548355612) (lf 8191183121224739258404) (lf 125905692565667)) (node (lf 119310502125705) (lf 1080989262411497526) (lf 119310502125705) (lf 119310502125705)) (node (lf 61030076604459) (lf 137998105182220) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309935) (lf 675616911396077580) (lf 3309935) (lf 3309935)))) (node (node (node (lf 106507) (lf 1116991672695062580) (lf 738672804676943892) (lf 106507)) (node (lf 7449468967) (lf 7527109346167288709164) (lf 101162049732664) (lf 7449468967)) (node (lf 14430134467) (lf 8486529204579442917448) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 1130512369530224682) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 1026932871938015243) (lf 118754235842580) (lf 14161240211)) (node (lf 16711622837) (lf 1080962874132054068) (lf 16711622837) (lf 16711622837)) (node (lf 119311441764553) (lf 8855464092651374805076) (lf 119311441764553) (lf 119311441764553)) (node (lf 3195163) (lf 108860778528788) (lf 3195163) (lf 3195163))) (node (node (lf 120957017759884) (lf 1117019160754192486) (lf 6125057710773940551712) (lf 120957017759884)) (node (lf 125908377215173) (lf 102261024309302) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497435301) (lf 136347898544224) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440973) (lf 972870987127914538) (lf 3440973) (lf 3440973))) (node (node (lf 95668720124038) (lf 9150485866255372320796) (lf 90166933454884) (lf 95668720124038)) (node (lf 927853687049044106) (lf 900822188511789114) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826572574823) (lf 1130493676490096662) (lf 69826572574823) (lf 69826572574823)) (node (lf 3539321) (lf 6051207673089068548108) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1106053) (lf 1035913685262712860) (lf 7231844329804901122060) (lf 1106053)) (node (lf 58827831877675) (lf 1035913683048022044) (lf 855775195645329446) (lf 58827831877675)) (node (lf 130305886822541) (lf 102261695660090) (lf 130305886822541) (lf 130305886822541)) (node (lf 7583965233) (lf 1130512368456482842) (lf 7583965233) (lf 7583965233))) (node (node (lf 112711552966797) (lf 9060565046) (lf 828750296124751892) (lf 112711552966797)) (node (lf 16174686381) (lf 7896161321232462676012) (lf 972886377069412422) (lf 16174686381)) (node (lf 48934106488855) (lf 8412679180088710447180) (lf 48934106488855) (lf 48934106488855)) (node (lf 137455329968348) (lf 138001460625470) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 5972877333) (lf 117656804655190) (lf 7305658333195195957270) (lf 5972877333)) (node (lf 11732696719070564040734) (lf 7896161325630509187124) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825498701915) (lf 1080981565830070358) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326251) (lf 792718205939744794) (lf 3326251) (lf 3326251))) (node (node (lf 14966579351) (lf 7895981168451274506268) (lf 909815092638990368) (lf 14966579351)) (node (lf 113812943986883) (lf 116554273030198) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143297191) (lf 137998776729622) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473755) (lf 104462732099646) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1089541) (lf 94565113888779) (lf 7453232280287582666764) (lf 1089541)) (node (lf 26941055082509) (lf 1080949679992946716) (lf 8781650069469870669862) (lf 26941055082509)) (node (lf 7449731143) (lf 102263037968442) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 1130494776941264932) (lf 2007267) (lf 2007267))) (node (node (lf 1433735) (lf 102263910301754) (lf 90166933094420) (lf 1433735)) (node (lf 1387139475112869924) (lf 1035922479141044268) (lf 8781650096957661364312) (lf 1387139475112869924)) (node (lf 135804653068487) (lf 8855464088253328293964) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260675) (lf 138003608223824) (lf 3260675) (lf 3260675))) (node (node (lf 50031738707987) (lf 7114276871) (lf 7969849206241004863510) (lf 50031738707987)) (node (lf 5033746499) (lf 1026919677798596660) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 7114326106) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359031) (lf 747687707224096804) (lf 3359031) (lf 3359031))) (node (node (lf 15235063971) (lf 8486313007608072929308) (lf 7453250307880231714852) (lf 15235063971)) (node (lf 48933703852103) (lf 125351037190198) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121032807) (lf 138004682309742) (lf 8121032807) (lf 8121032807)) (node (lf 3359079) (lf 108860778807366) (lf 3359079) (lf 3359079)))) (node (node (node (lf 581639) (lf 98962086723595) (lf 828739304229896204) (lf 581639)) (node (lf 1062946280693907596) (lf 900814488306368556) (lf 972874283515314224) (lf 1062946280693907596)) (node (lf 101553310987325458780586000) (lf 9150548940839411433544) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007253) (lf 1130504672680280102) (lf 2007253) (lf 2007253))) (node (node (lf 10805715081) (lf 1026930675263766600) (lf 1071957873766367252) (lf 10805715081)) (node (lf 93696104703966975552176150) (lf 1080958476085968940) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401673) (lf 9150548947436481200212) (lf 5973401673) (lf 5973401673)) (node (lf 3244303) (lf 76974941405196) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 136348770959456) (lf 1071939182069088278) (lf 15944730714125)) (node (lf 55531042086981) (lf 1035926877456089140) (lf 55531042086981) (lf 55531042086981)) (node (lf 1035953273856082082) (lf 1080989262411497568) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162439) (lf 891803994811842598) (lf 3162439) (lf 3162439))) (node (node (lf 125905692565637) (lf 7822257242551085383708) (lf 7305793448880598712356) (lf 125905692565637)) (node (lf 110514207752328) (lf 1080990361923141686) (lf 110514207752328) (lf 110514207752328)) (node (lf 1630361895557480490) (lf 137999044263956) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391859) (lf 765688905285664780) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1155211) (lf 102258474139659) (lf 828744798566531092) (lf 1155211)) (node (lf 12819243183) (lf 8412553061706957799468) (lf 8781650079365475319864) (lf 12819243183)) (node (lf 48933972254741) (lf 1035937872572366920) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 138000118644778) (lf 2039929) (lf 2039929))) (node (node (lf 5704687637) (lf 1117004867103031372) (lf 5903651740395191353366) (lf 5704687637)) (node (lf 1414164371814629418) (lf 7822257255745224917044) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 119311374647496) (lf 8855473099850629562452) (lf 119311374647496) (lf 119311374647496)) (node (lf 3326235) (lf 9127657492) (lf 3326235) (lf 3326235))) (node (node (lf 4228128799) (lf 131948912394251) (lf 738678306798600224) (lf 4228128799)) (node (lf 117111747289221) (lf 1080966172666970166) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074083391570215076) (lf 1117018059967381604) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211601) (lf 891809492369981488) (lf 3211601) (lf 3211601))) (node (node (lf 1035923583015338118) (lf 918820094346887196) (lf 6789167522324991524902) (lf 1035923583015338118)) (node (lf 113263322349706) (lf 918836585679126586) (lf 113263322349706) (lf 113263322349706)) (node (lf 110621361574202983892762670) (lf 1130504671606538262) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3383707) (lf 7453160222693544607756) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 810742494416699403) (lf 6125057699778824273932) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 1026906483659112476) (lf 7969885243834116915238) (lf 90068884532267569981440010)) (node (lf 1062970472097464460) (lf 1026922976333529146) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507124990128) (lf 137999044902938) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7527046286980976582794) (lf 9060728886) (lf 87967909806100) (lf 7527046286980976582794)) (node (lf 1466419) (lf 8855392013067104190508) (lf 972886378143219782) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 963882478899740748) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826438225983) (lf 1130534361105285182) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3825475605) (lf 1035945571099918422) (lf 747680008495218710) (lf 3825475605)) (node (lf 12819308721) (lf 8486457135990288580660) (lf 12819308721) (lf 12819308721)) (node (lf 52232909938719) (lf 1026938369899003990) (lf 52232909938719) (lf 52232909938719)) (node (lf 3506477) (lf 972862191034892314) (lf 3506477) (lf 3506477))) (node (node (lf 6509830173) (lf 8855211860285916020764) (lf 972865487422292000) (lf 6509830173)) (node (lf 118211393151171) (lf 116555346772022) (lf 118211393151171) (lf 118211393151171)) (node (lf 1071983720075411622) (lf 137999850471462) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3277151) (lf 1071961174046523454) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483200005) (lf 94567329153068) (lf 7453250294686092181516) (lf 2483200005)) (node (lf 1351106279510409228) (lf 1116978477951549468) (lf 792726998274670634) (lf 1351106279510409228)) (node (lf 16040714443) (lf 918844281186779208) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 1130504672546062372) (lf 2023651) (lf 2023651))) (node (node (lf 1695919) (lf 1080966172666970123) (lf 91264834125844) (lf 1695919)) (node (lf 1387139475112755220) (lf 1026915279752134700) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 8191327264458147414166) (lf 9150621000632472748108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3449251) (lf 1130534363252768862) (lf 3449251) (lf 3449251))) (node (node (lf 87421711769747) (lf 8456454151) (lf 882787995705966614) (lf 87421711769747)) (node (lf 15235326147) (lf 1116991671688183860) (lf 15235326147) (lf 15235326147)) (node (lf 6510288977) (lf 1035953265466703962) (lf 6510288977) (lf 6510288977)) (node (lf 3359035) (lf 855774098281185316) (lf 3359035) (lf 3359035))) (node (node (lf 12013887651) (lf 837755296490635292) (lf 6789194542823244169252) (lf 12013887651)) (node (lf 57729796874309) (lf 125351037239350) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161893) (lf 1130488178260787212) (lf 7584161893) (lf 7584161893)) (node (lf 3391851) (lf 118756383326288) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1630343) (lf 98965375418420) (lf 891789699013197836) (lf 1630343)) (node (lf 3288719403) (lf 94564442882092) (lf 8191210153817619808312) (lf 3288719403)) (node (lf 101553901350691461164236816) (lf 1117002666804461640) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121147495) (lf 137999850012710) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 109960491778120) (lf 972885277557686292) (lf 1204243)) (node (lf 66524279136309) (lf 1116987274044571692) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510288981) (lf 1080980466318393428) (lf 6510288981) (lf 6510288981)) (node (lf 3227925) (lf 84671522357268) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397517) (lf 9329164384) (lf 7010483408616565243930) (lf 88521223397517)) (node (lf 117111478853827) (lf 9150666023434607001652) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139018789) (lf 1080990361923141728) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293511) (lf 999890385868931110) (lf 3293511) (lf 3293511))) (node (node (lf 1026915284114751620) (lf 837755299711893532) (lf 8191237164420267802660) (lf 1026915284114751620)) (node (lf 50033081294923) (lf 8456585270) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177901) (lf 138000118136852) (lf 16175177901) (lf 16175177901)) (node (lf 3539315) (lf 882782497342128140) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1155085) (lf 112159514787894) (lf 999881586956746772) (lf 1155085)) (node (lf 16040452267) (lf 7822320301741961707564) (lf 972881980096708670) (lf 16040452267)) (node (lf 1531272257522401300) (lf 1080973869248757832) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 13872496543862660726840) (lf 1130514568956166192) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5838659603) (lf 116557561413716) (lf 693636812966674454) (lf 5838659603)) (node (lf 105015911211163) (lf 7822320306140008218676) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354006204616) (lf 9150666041026793046100) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244321) (lf 738672811387944982) (lf 3244321) (lf 3244321))) (node (node (lf 6375596059) (lf 8456585227) (lf 747685506053357600) (lf 6375596059)) (node (lf 7822338331541218279556) (lf 109957605818422) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029942616103) (lf 1117018060370149476) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391829) (lf 999895883427070000) (lf 3391829) (lf 3391829))) (node (node (lf 3825606695) (lf 8486457122796149047324) (lf 792724800862027814) (lf 3825606695)) (node (lf 42336231399437) (lf 8486457139288823463994) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957436235950) (lf 137998776270870) (lf 131957436235950) (lf 131957436235950)) (node (lf 85771235541020) (lf 6051225687487578062860) (lf 85771235541020) (lf 85771235541020)))))) (node (node (node (node (node (lf 548869) (lf 954848892238331932) (lf 693631313797922828) (lf 548869)) (node (lf 7046897701) (lf 963856088607408156) (lf 828753596270444582) (lf 7046897701)) (node (lf 1495237412451287052) (lf 963872581281824826) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974385) (lf 1130493676758532122) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017446539126980612) (lf 6040240139) (lf 855768595756695572) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 900814491930394668) (lf 972885277557784644) (lf 1450033)) (node (lf 1098999269854716114) (lf 1117002667207360584) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1121531563521802424) (lf 1130507972423172152) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 118208171532435) (lf 116555346771979) (lf 7010501420816051503126) (lf 118208171532435)) (node (lf 9224227823600260169882) (lf 7822338320538517733428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1558295504352788506) (lf 1035945568885227606) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375401) (lf 891795198718820374) (lf 3375401) (lf 3375401))) (node (node (lf 10805829783) (lf 136348771008632) (lf 7969786161343779700768) (lf 10805829783)) (node (lf 1630279) (lf 963882476215304246) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 1117019159881777254) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359063) (lf 101164197216312) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1204363) (lf 954857688331354156) (lf 7453223273088327909388) (lf 1204363)) (node (lf 837765199746654346) (lf 85770363469852) (lf 972868784883367974) (lf 837765199746654346)) (node (lf 5436465223) (lf 102263037886522) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 1130500274231050272) (lf 974899) (lf 974899))) (node (node (lf 1302673) (lf 954865381221548043) (lf 855774093314916372) (lf 1302673)) (node (lf 12148170915) (lf 8412679162496524402732) (lf 999910174930747466) (lf 12148170915)) (node (lf 122610110881991) (lf 1026932871938179148) (lf 122610110881991) (lf 122610110881991)) (node (lf 991345) (lf 138001997692998) (lf 991345) (lf 991345))) (node (node (lf 10330573028833030750228) (lf 117656200593419) (lf 792716003158392854) (lf 10330573028833030750228)) (node (lf 12752191648) (lf 963869282746941492) (lf 12752191648) (lf 12752191648)) (node (lf 122609909481630) (lf 1080981565830152278) (lf 122609909481630) (lf 122609909481630)) (node (lf 3326257) (lf 828750301493657632) (lf 3326257) (lf 3326257))) (node (node (lf 1335331) (lf 7379508363183486566428) (lf 7010510435711887654948) (lf 1335331)) (node (lf 8486466154191170060422) (lf 1026938369496236086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755045) (lf 138001863737412) (lf 66527500755045) (lf 66527500755045)) (node (lf 3514795) (lf 999906878543347780) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 900818890580885556) (lf 7453277316283856453644) (lf 13221568645)) (node (lf 130303739125901) (lf 7896017206044386557996) (lf 8191264189316566958122) (lf 130303739125901)) (node (lf 44535523156041) (lf 918844283602698312) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056371) (lf 137999715794980) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 954873077803057163) (lf 93463857414164) (lf 5435957261)) (node (lf 134152768102564) (lf 94566456492076) (lf 134152768102564) (lf 134152768102564)) (node (lf 1777753) (lf 1080976069211586636) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 738667313829806092) (lf 3195149) (lf 3195149))) (node (node (lf 711654513434574986) (lf 126450683084811) (lf 7969903249436533407766) (lf 711654513434574986)) (node (lf 15235375299) (lf 1080962874132398132) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 126452293746778) (lf 7181475939) (lf 7181475939)) (node (lf 3244351) (lf 999889286357303332) (lf 3244351) (lf 3244351))) (node (node (lf 6778429477) (lf 1035913683047727132) (lf 792723701350400036) (lf 6778429477)) (node (lf 12101532535098593321028) (lf 8456503350) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 8121098345) (lf 1130500272888872972) (lf 8121098345) (lf 8121098345)) (node (lf 3162479) (lf 1071975467697684568) (lf 3162479) (lf 3162479)))) (node (node (node (lf 109960357789828) (lf 98965375500340) (lf 1071933684510949388) (lf 109960357789828)) (node (lf 4228243499) (lf 1116987273641377836) (lf 891813888269008952) (lf 4228243499)) (node (lf 14430150867) (lf 1080973869248675912) (lf 14430150867) (lf 14430150867)) (node (lf 8523800631) (lf 1130504672948715562) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 112156226453515) (lf 118753162035220) (lf 12013723795)) (node (lf 8120639541) (lf 98962489393204) (lf 8120639541) (lf 8120639541)) (node (lf 6510288969) (lf 1080980466318442580) (lf 6510288969) (lf 6510288969)) (node (lf 3490073) (lf 101164197019668) (lf 3490073) (lf 3490073))) (node (node (lf 120957017759898) (lf 126453166194790) (lf 6789149501329412243482) (lf 120957017759898)) (node (lf 117111747322053) (lf 954865381221548086) (lf 117111747322053) (lf 117111747322053)) (node (lf 130307497681093) (lf 8456585312) (lf 130307497681093) (lf 130307497681093)) (node (lf 3342667) (lf 882798994580340778) (lf 3342667) (lf 3342667))) (node (node (lf 3691372583) (lf 8412616103305648078876) (lf 8191264186018032074788) (lf 3691372583)) (node (lf 99740291179273090748661770) (lf 900822186498523194) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 138004682096660) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 999876089398591500) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 85771235835932) (lf 6272613637970259607564) (lf 548883)) (node (lf 1333122668064800806) (lf 9150548916650155622428) (lf 8781478932684030279718) (lf 1333122668064800806)) (node (lf 121509793849485) (lf 102261024571450) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584210993) (lf 1130504671874973722) (lf 7584210993) (lf 7584210993))) (node (node (lf 112711552868493) (lf 9328918582) (lf 738678302235164692) (lf 112711552868493)) (node (lf 132503030849709) (lf 8855355984270085161004) (lf 8191264204709729747014) (lf 132503030849709)) (node (lf 1761367) (lf 954875279644983372) (lf 1761367) (lf 1761367)) (node (lf 2056413) (lf 1130511271360757822) (lf 2056413) (lf 2056413))) (node (node (lf 117658348609670) (lf 116557561708628) (lf 738672809240461334) (lf 117658348609670)) (node (lf 69823216705583) (lf 918833287144243252) (lf 69823216705583) (lf 69823216705583)) (node (lf 121510263619740) (lf 1026938369496318038) (lf 121510263619740) (lf 121510263619740)) (node (lf 3195179) (lf 999881589775908886) (lf 3195179) (lf 3195179))) (node (node (lf 12819095707) (lf 7379472334386467536924) (lf 909815091028377632) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 1080976068271767606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 1117024657439916144) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359067) (lf 1071957875511640120) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597587) (lf 94567328907308) (lf 738667311682322444) (lf 1597587)) (node (lf 26941055131685) (lf 1035913683316555804) (lf 8191327237512327004198) (lf 26941055131685)) (node (lf 6375989323) (lf 8855473085556978401338) (lf 6375989323) (lf 6375989323)) (node (lf 1666396739890462770) (lf 137999447359520) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433739) (lf 102260621656075) (lf 90165322481684) (lf 1433739)) (node (lf 837768498751226002) (lf 9150548925446248644652) (lf 122052770775120) (lf 837768498751226002)) (node (lf 119311441649815) (lf 1117004865827766348) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195139) (lf 1130525565817438282) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 125351037190155) (lf 8191183113528157863958) (lf 1269787)) (node (lf 1597507) (lf 9150548929844295155764) (lf 1597507) (lf 1597507)) (node (lf 122609909481630) (lf 1117010363788755030) (lf 122609909481630) (lf 122609909481630)) (node (lf 3473717) (lf 972865489569775648) (lf 3473717) (lf 3473717))) (node (node (lf 11208532131) (lf 810733700873879580) (lf 747687705076613156) (lf 11208532131)) (node (lf 44535120453701) (lf 1117010363385823286) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454243913) (lf 138003205914712) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457381) (lf 108860778610758) (lf 3457381) (lf 3457381)))) (node (node (node (lf 882795696314450053) (lf 954862086377865268) (lf 7231952416195958210572) (lf 882795696314450053)) (node (lf 130303739076749) (lf 8855247897879028072492) (lf 972874282441506864) (lf 130303739076749)) (node (lf 62128917192781) (lf 954873080621727816) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224480056518695862450) (lf 1130496976098770982) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9731940489) (lf 109960491647048) (lf 101160438923284) (lf 9731940489)) (node (lf 34638307581975) (lf 1035922479409578028) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401685) (lf 8412679184486756958292) (lf 5973401685) (lf 5973401685)) (node (lf 3326221) (lf 882782501905924108) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 131950724382816) (lf 8191327228716233981974) (lf 1286173)) (node (lf 55530505183301) (lf 8855464075059188760628) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 136347898544218) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 792724803009511462) (lf 3178821) (lf 3178821))) (node (node (lf 125906229436579) (lf 85770363125788) (lf 828752498369429540) (lf 125906229436579)) (node (lf 119310502109321) (lf 1117018059967332406) (lf 119310502109321) (lf 119310502109321)) (node (lf 1630363545429098570) (lf 1130525561656688652) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3342703) (lf 720652908340871180) (lf 3342703) (lf 3342703)))) (node (node (node (lf 221195) (lf 98965107228724) (lf 747680004065902612) (lf 221195)) (node (lf 7449600047) (lf 7822257251347178405932) (lf 1071957873766563896) (lf 7449600047)) (node (lf 14430134419) (lf 8855464086054305038408) (lf 14430134419) (lf 14430134419)) (node (lf 16712130791) (lf 1130514568553513002) (lf 16712130791) (lf 16712130791))) (node (node (lf 945853788618670227) (lf 1035940073541779532) (lf 1071975465952673812) (lf 945853788618670227)) (node (lf 16644513972) (lf 1116991671687888948) (lf 16644513972) (lf 16644513972)) (node (lf 136903762043093) (lf 9150611997831264501844) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244315) (lf 9127460884) (lf 3244315) (lf 3244315))) (node (node (lf 1302559) (lf 126452897923174) (lf 6493992592248802672672) (lf 1302559)) (node (lf 117111478853765) (lf 1026922976333217846) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820260036) (lf 8855473108646722584676) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3457357) (lf 93467616018474) (lf 3457357) (lf 3457357))) (node (node (lf 1035923583015338118) (lf 900805695837372444) (lf 8191327236412815376420) (lf 1035923583015338118)) (node (lf 927853687049044106) (lf 918836584605384762) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438324327) (lf 1130494776001740822) (lf 69826438324327) (lf 69826438324327)) (node (lf 3187075) (lf 6124994649384040972300) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 1035913685531148316) (lf 7453205258689818394636) (lf 1138821)) (node (lf 58827831894059) (lf 85769021243420) (lf 7969876236634862157862) (lf 58827831894059)) (node (lf 1062970472097464516) (lf 1080966172667232314) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192107185) (lf 1130514567479771162) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6346382602072256233604) (lf 7113981963) (lf 855771894291628052) (lf 6346382602072256233604)) (node (lf 132503030833297) (lf 954857685445673004) (lf 999907975236288582) (lf 132503030833297)) (node (lf 52232641372183) (lf 8486466156383682871372) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523735135) (lf 1130522266477199422) (lf 8523735135) (lf 8523735135))) (node (node (lf 3825475607) (lf 117654187327499) (lf 747680006884605974) (lf 3825475607)) (node (lf 12819325103) (lf 954862083089530932) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701911) (lf 1117010363385905238) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375405) (lf 882790198487318554) (lf 3375405) (lf 3375405))) (node (node (lf 14966841503) (lf 774704903854850076) (lf 999887084515360800) (lf 14966841503)) (node (lf 118211393167559) (lf 116554675683382) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805189808295) (lf 137999045165082) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490139) (lf 972881982244192318) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 1080958476085461003) (lf 747674510937079820) (lf 1409392645)) (node (lf 1351106279510458404) (lf 85770363551772) (lf 1071947978162110502) (lf 1351106279510458404)) (node (lf 7449862223) (lf 1080966173606936634) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 1130496975964553252) (lf 2007251) (lf 2007251))) (node (node (lf 1695879) (lf 1035930178205564986) (lf 765703198936973332) (lf 1695879)) (node (lf 1387139475112869908) (lf 94565114265644) (lf 1071975465952804952) (lf 1387139475112869908)) (node (lf 122609976533143) (lf 9150611993433217990732) (lf 122609976533143) (lf 122609976533143)) (node (lf 3285391) (lf 138004682096720) (lf 3285391) (lf 3285391))) (node (node (lf 85231410240267290920763402) (lf 7114276875) (lf 8191210135125922136086) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 1035926877187555380) (lf 13356277955) (lf 13356277955)) (node (lf 6510338129) (lf 131948912312410) (lf 6510338129) (lf 6510338129)) (node (lf 3408183) (lf 765702105733611556) (lf 3408183) (lf 3408183))) (node (node (lf 11476983971) (lf 8855247889082935050268) (lf 765702101975515172) (lf 11476983971)) (node (lf 57729796874311) (lf 126450683035702) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274569) (lf 134699569807372) (lf 7047274569) (lf 7047274569)) (node (lf 3424615) (lf 1071965572093034566) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1122439) (lf 98965375369268) (lf 8781478918390379118604) (lf 1122439)) (node (lf 1062944631225090188) (lf 954857684640120876) (lf 8781623053369664536624) (lf 1062944631225090188)) (node (lf 101553901283135817486237712) (lf 963880279876485192) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007221) (lf 1130507971215212582) (lf 2007221) (lf 2007221))) (node (node (lf 11879456905) (lf 1035937874518523976) (lf 972881979022753812) (lf 11879456905)) (node (lf 1515577) (lf 94566456573996) (lf 1515577) (lf 1515577)) (node (lf 8120901719) (lf 963886876946251860) (lf 8120901719) (lf 8120901719)) (node (lf 3260687) (lf 972854494453497868) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 8456503303) (lf 6051252716781923729434) (lf 18143888187405)) (node (lf 97926090784102505085681668) (lf 8855473082258443518004) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1117018059967332448) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 909818393321357350) (lf 3211591) (lf 3211591))) (node (node (lf 125906229436549) (lf 7896044218846057807900) (lf 7453367401470543560740) (lf 125906229436549)) (node (lf 118760746303624) (lf 126452293746742) (lf 118760746303624) (lf 118760746303624)) (node (lf 13355938164155175485482) (lf 137999446966292) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3424627) (lf 792710503452540940) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1269899) (lf 102263909990454) (lf 891795194289242132) (lf 1269899)) (node (lf 16040468655) (lf 837764095804915756) (lf 1071957873766760504) (lf 16040468655)) (node (lf 1531272257522516036) (lf 8855473093253559795784) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121032793) (lf 1130534359763107882) (lf 8121032793) (lf 8121032793))) (node (node (lf 46732801187861) (lf 112158642372619) (lf 6051225692985136201750) (lf 46732801187861)) (node (lf 1414164371814629402) (lf 7896044232040197341236) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136354006221012) (lf 1035944470984310868) (lf 136354006221012) (lf 136354006221012)) (node (lf 3440925) (lf 130851011411988) (lf 3440925) (lf 3440925))) (node (node (lf 6375612447) (lf 136347495776267) (lf 6494001599448057430048) (lf 6375612447)) (node (lf 125907840311429) (lf 1116994970222805046) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099008066820014244) (lf 125352782151780) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3244369) (lf 909823890879496240) (lf 3244369) (lf 3244369))) (node (node (lf 3288653861) (lf 7896161312436369653788) (lf 765703203097755686) (lf 3288653861)) (node (lf 1679437) (lf 9150503897146556252218) (lf 1679437) (lf 1679437)) (node (lf 132507192058063) (lf 1130507970141470742) (lf 132507192058063) (lf 132507192058063)) (node (lf 3539327) (lf 675616915288408076) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138823) (lf 810742500255236140) (lf 6272631652368769122316) (lf 1138823)) (node (lf 102816082665643) (lf 1035913683048071196) (lf 8191246172719034187814) (lf 102816082665643)) (node (lf 8707854107422429315212) (lf 1035930175722487866) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175186096) (lf 1130534358689366042) (lf 16175186096) (lf 16175186096))) (node (node (lf 7527046286980775231620) (lf 8456159243) (lf 747687700647411732) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 9150539918246993887276) (lf 999907975907491910) (lf 3691421747)) (node (lf 103367511432038939215052822) (lf 112156629221452) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14093884494345342271550) (lf 1130514570298343492) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 5972959253) (lf 1035945571368353878) (lf 8781397859094644441110) (lf 5972959253)) (node (lf 12819308705) (lf 8855392017465150701620) (lf 12819308705) (lf 12819308705)) (node (lf 105784551419033653416149022) (lf 8855464093750886432854) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522861) (lf 84671522996250) (lf 3522861) (lf 3522861))) (node (node (lf 10625756950164884652048) (lf 9150359765465805717532) (lf 999887085186564128) (lf 10625756950164884652048)) (node (lf 127008023044291) (lf 1080980466318344246) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108012517094375590) (lf 138000118906922) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3318163) (lf 891820487486259268) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 98965106638900) (lf 765688907835981836) (lf 4630683653)) (node (lf 97318390292645) (lf 810742494550982700) (lf 7969786166841337839658) (lf 97318390292645)) (node (lf 14966972615) (lf 918844281589432392) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 1130507971080994852) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574581133446) (lf 1116994971498381370) (lf 972868784883023892) (lf 7600842271574581133446)) (node (lf 101716973740197) (lf 1035922479141093420) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 1035940072937799756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 138004682096744) (lf 3514795) (lf 3514795))) (node (node (lf 102815008792731) (lf 9060728922) (lf 882787997316579350) (lf 102815008792731)) (node (lf 13624729795) (lf 98964502954036) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 1080989262411497562) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440955) (lf 891802895300214820) (lf 3440955) (lf 3440955))) (node (node (lf 15235113123) (lf 918820090991263772) (lf 7231916400593078714404) (lf 15235113123)) (node (lf 57730333745221) (lf 126450683084854) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738633) (lf 1130491476795719692) (lf 66527500738633) (lf 66527500738633)) (node (lf 3441003) (lf 122054918258768) (lf 3441003) (lf 3441003)))) (node (node (node (lf 110510650499205) (lf 1026919677798285323) (lf 8191264172823892541452) (lf 110510650499205)) (node (lf 3288719399) (lf 1026915279751790636) (lf 7453367412465659838520) (lf 3288719399)) (node (lf 1728595) (lf 109959619231816) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 1130525563401519142) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 1080973869248479243) (lf 972886377069330452) (lf 1543675923)) (node (lf 466999) (lf 837768490630168628) (lf 466999) (lf 466999)) (node (lf 66526426865737) (lf 116556688998484) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 87970057289748) (lf 3227927) (lf 3227927))) (node (node (lf 121506840682651) (lf 1035953267949748324) (lf 720660608143589402) (lf 121506840682651)) (node (lf 125907571876035) (lf 1080962875072053300) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603338648727339076) (lf 1117019159478976608) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3424585) (lf 91268592762918) (lf 3424585) (lf 3424585))) (node (node (lf 1026919682161262724) (lf 8855274910680699322396) (lf 882795693897973796) (lf 1026919682161262724)) (node (lf 58829979623499) (lf 131949851967542) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 138000520839188) (lf 15906676941) (lf 15906676941)) (node (lf 3252619) (lf 891789696731086860) (lf 3252619) (lf 3252619)))) (node (node (node (lf 24740152582149) (lf 116557292929078) (lf 82470351585300) (lf 24740152582149)) (node (lf 12819226791) (lf 900814489917128748) (lf 891820483728162884) (lf 12819226791)) (node (lf 121510599237843) (lf 1117002666804592712) (lf 121510599237843) (lf 121510599237843)) (node (lf 136905775325369) (lf 138000521101360) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3691241495) (lf 116557293027412) (lf 7010483406417541988374) (lf 3691241495)) (node (lf 1126004372998078634) (lf 900818887963639860) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 52232909840411) (lf 1080980467258097748) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 747680010642702358) (lf 3277089) (lf 3277089))) (node (node (lf 4228112407) (lf 9329164394) (lf 7453250305681208459296) (lf 4228112407)) (node (lf 8412634141899923931268) (lf 1035937872303685686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 1117019159479009382) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424597) (lf 96766150901808) (lf 3424597) (lf 3424597))) (node (node (lf 7046832167) (lf 8855392004271011168284) (lf 7010591501604692099110) (lf 7046832167)) (node (lf 44535388872717) (lf 8855392020763685584954) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080995317645164718) (lf 1130525562327777302) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 837755301926486044) (lf 6125012663782550487052) (lf 837755301926486044) (lf 837755301926486044)))))) (node (node (node (node (node (lf 548871) (lf 963856087935844363) (lf 7969687071156861091852) (lf 548871)) (node (lf 7046897713) (lf 8412679153700431380508) (lf 7969822193439333613606) (lf 7046897713)) (node (lf 121509793849541) (lf 8486466146488078221370) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856913489) (lf 1130494776270176282) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81000834017453136398098442) (lf 9328869430) (lf 84667764260884) (lf 81000834017453136398098442)) (node (lf 7583703085) (lf 918828888023990316) (lf 107759119499332) (lf 7583703085)) (node (lf 1098997070630109380) (lf 954875277229064268) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905573990584) (lf 1130525564609478712) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 86871553228934) (lf 1080980466318344203) (lf 7305649325995941199894) (lf 86871553228934)) (node (lf 1564735) (lf 7896125296833490157620) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1080981565830021206) (lf 14832804045) (lf 14832804045)) (node (lf 3408169) (lf 909809597228335126) (lf 3408169) (lf 3408169))) (node (node (lf 12819112095) (lf 6641602571436743295004) (lf 792721502327144480) (lf 12819112095)) (node (lf 47833655337027) (lf 112156226453558) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214755541699262988326) (lf 1117024657037197418) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408215) (lf 972878683709308984) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335435) (lf 94564040146951) (lf 738667310071709708) (lf 1335435)) (node (lf 837764100167843978) (lf 8855464061865049227292) (lf 999890383050244134) (lf 837764100167843978)) (node (lf 6376005711) (lf 9150611983537613340730) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 1130507970812559392) (lf 811091) (lf 811091))) (node (node (lf 1433745) (lf 954865384912748602) (lf 882795691481792532) (lf 1433745)) (node (lf 12148170899) (lf 8486466138791496826924) (lf 1071967769371410506) (lf 12148170899)) (node (lf 135804653084887) (lf 1035940071327137868) (lf 135804653084887) (lf 135804653084887)) (node (lf 991329) (lf 1130534361642156102) (lf 991329) (lf 991329))) (node (node (lf 1261056277933637652) (lf 117657073336406) (lf 7969786155846221561878) (lf 1261056277933637652)) (node (lf 12752126112) (lf 8412679166894570913844) (lf 12752126112) (lf 12752126112)) (node (lf 14967029918) (lf 117656200757334) (lf 14967029918) (lf 14967029918)) (node (lf 3375413) (lf 882793497022201888) (lf 3375413) (lf 3375413))) (node (node (lf 2617548835) (lf 7527082315773431414812) (lf 7231871364596804927524) (lf 2617548835)) (node (lf 8486466157489772093574) (lf 1035945568885194806) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273498697) (lf 138001997955142) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375461) (lf 107761267179588) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074117765) (lf 918833285130780683) (lf 7969786150348663422988) (lf 11074117765)) (node (lf 97318390243469) (lf 810742496966901804) (lf 909820590197129258) (lf 97318390243469)) (node (lf 53331750395977) (lf 7896161336625625464904) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 1103503965503078436) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 963880280480464968) (lf 972874282441244692) (lf 3288604689)) (node (lf 34638441930791) (lf 8855464070661142249516) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348821) (lf 1117004866230616140) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 747674513084563468) (lf 3244301) (lf 3244301))) (node (node (lf 837756402579759242) (lf 7114326027) (lf 8191264178321450680342) (lf 837756402579759242)) (node (lf 1613893) (lf 1116991671688233012) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 131948912394330) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 90169081135140) (lf 3309887) (lf 3309887))) (node (node (lf 55528894341157) (lf 85769020948508) (lf 7010591500505180471332) (lf 55528894341157)) (node (lf 119310502125765) (lf 1035953265466703926) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584161865) (lf 1130507969470382092) (lf 7584161865) (lf 7584161865)) (node (lf 3211631) (lf 122054918340702) (lf 3211631) (lf 3211631)))) (node (node (node (lf 109960827576454) (lf 1080962874132037643) (lf 693636807732150292) (lf 109960827576454)) (node (lf 7449468971) (lf 94566456148012) (lf 8781541992974418231352) (lf 7449468971)) (node (lf 14295916739) (lf 1117002666804510792) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 1130507971483648042) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 112159514902604) (lf 6979977236) (lf 14161207443)) (node (lf 8120639541) (lf 1026919677798301748) (lf 8120639541) (lf 8120639541)) (node (lf 8120967257) (lf 1117009263874277460) (lf 8120967257) (lf 8120967257)) (node (lf 3522841) (lf 104462731952148) (lf 3522841) (lf 3522841))) (node (node (lf 990879889489084556) (lf 1080990363466727526) (lf 8191102050933888303130) (lf 990879889489084556)) (node (lf 125907840344261) (lf 963872580610506806) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307497681061) (lf 1117024657037197408) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375437) (lf 891806193835098154) (lf 3375437) (lf 3375437))) (node (node (lf 6912663591) (lf 8486403079600620503068) (lf 909817291662245924) (lf 6912663591)) (node (lf 99740291233317385855918090) (lf 8486403096093294919738) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929895) (lf 1130488178931875862) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473785) (lf 76972793430028) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548899) (lf 85771235885084) (lf 6493974566855176880140) (lf 548899)) (node (lf 1333122668064800804) (lf 963856090620674076) (lf 7969849215037097885734) (lf 1333122668064800804)) (node (lf 130305886871693) (lf 1026922976333479994) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856716849) (lf 1130507970409906202) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 95118293049477) (lf 126452897726518) (lf 747685501624123412) (lf 95118293049477)) (node (lf 16174686383) (lf 9150503889449974857772) (lf 909835983359918150) (lf 16174686383)) (node (lf 52232775721031) (lf 963882476483821644) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007277) (lf 1130512370872401982) (lf 2007277) (lf 2007277))) (node (node (lf 2214780949) (lf 117656804606038) (lf 6789149499130388987926) (lf 2214780949)) (node (lf 69823216705567) (lf 9150503893848021368884) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826911) (lf 1035945568885276758) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 82472499740694) (lf 3260715) (lf 3260715))) (node (node (lf 14966579355) (lf 7527046286976412385308) (lf 7969903254934091546656) (lf 14966579355)) (node (lf 98531217821735768226848774) (lf 1117004865827602486) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 137998105640972) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391835) (lf 891817188951375934) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597603) (lf 1026915279751708683) (lf 8781388846397831544844) (lf 1597603)) (node (lf 26941055131661) (lf 8855473069064303984668) (lf 972868785957175334) (lf 26941055131661)) (node (lf 7449731147) (lf 1035930177333149754) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 1130525562998865952) (lf 2023669) (lf 2023669))) (node (node (lf 1695883) (lf 102263910252602) (lf 972867685371379732) (lf 1695883)) (node (lf 1482805) (lf 963864886713696300) (lf 130849266532432) (lf 1482805)) (node (lf 135804250415255) (lf 112158642536524) (lf 135804250415255) (lf 135804250415255)) (node (lf 3219847) (lf 138002266128458) (lf 3219847) (lf 3219847))) (node (node (lf 50031738724379) (lf 126452897726554) (lf 828744801788035094) (lf 50031738724379)) (node (lf 4765294659) (lf 963869284760207412) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 125351037239386) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506485) (lf 999887087334047776) (lf 3506485) (lf 3506485))) (node (node (lf 11476967587) (lf 810733701276532764) (lf 7010528450110397169700) (lf 11476967587)) (node (lf 48933166964805) (lf 117656200593462) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161895) (lf 138003608567902) (lf 7584161895) (lf 7584161895)) (node (lf 3506533) (lf 972886380290703430) (lf 3506533) (lf 3506533)))) (node (node (node (lf 188423) (lf 963869282075574283) (lf 7453313345080875483148) (lf 188423)) (node (lf 792728653582860428) (lf 9150395803058917769260) (lf 96764003221552) (lf 792728653582860428)) (node (lf 62128917192777) (lf 963880277460566088) (lf 62128917192777) (lf 62128917192777)) (node (lf 2040053) (lf 1130500274633703462) (lf 2040053) (lf 2040053))) (node (node (lf 10805715085) (lf 109957605818375) (lf 999900278654697492) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 8855473077860397006892) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288983) (lf 8486466160781729382484) (lf 6510288983) (lf 6510288983)) (node (lf 3162383) (lf 891789701160681484) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 136348502524000) (lf 972859989864153110) (lf 18143888236565)) (node (lf 42336097181701) (lf 9150611980239078457396) (lf 42336097181701) (lf 42336097181701)) (node (lf 15504007363) (lf 1035953265466703968) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 828753600028540966) (lf 3195205) (lf 3195205))) (node (node (lf 99517413499013) (lf 7379535384781250838556) (lf 7231979450987862016036) (lf 99517413499013)) (node (lf 118760746303684) (lf 125352782102582) (lf 118760746303684) (lf 118760746303684)) (node (lf 1630363545429098538) (lf 1130534357749841932) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3482023) (lf 738667307118788620) (lf 3482023) (lf 3482023)))) (node (node (node (lf 352267) (lf 98964502642699) (lf 765694402843820052) (lf 352267)) (node (lf 11879702699) (lf 837764094731173932) (lf 972878681561825336) (lf 11879702699)) (node (lf 963886882651390098) (lf 9150611991234194735176) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16712130775) (lf 138000118448170) (lf 16712130775) (lf 16712130775))) (node (node (lf 3557007381) (lf 112157300195339) (lf 122052770775060) (lf 3557007381)) (node (lf 1531963) (lf 98964502659124) (lf 1531963) (lf 1531963)) (node (lf 136903762043081) (lf 1026937271729553492) (lf 136903762043081) (lf 136903762043081)) (node (lf 3277083) (lf 118756383326228) (lf 3277083) (lf 3277083))) (node (node (lf 2214846491) (lf 126452293746699) (lf 6789140497428692369440) (lf 2214846491)) (node (lf 125907571875973) (lf 1035930175722176566) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099008066820260004) (lf 9150621013826612281444) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490125) (lf 828759097586679856) (lf 3490125) (lf 3490125))) (node (node (lf 126455045701766) (lf 8412634117704157593628) (lf 972867686445547556) (lf 126455045701766)) (node (lf 113263389532298) (lf 918836585008037946) (lf 113263389532298) (lf 113263389532298)) (node (lf 110620845065368920025317422) (lf 1130496975025029142) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3219847) (lf 6493929530858903093260) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 1080949681804935196) (lf 720652911562194956) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 1080949679992815644) (lf 7453376409769309945894) (lf 90067113590792198824411146)) (node (lf 990904631520952460) (lf 1116994970223067194) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175186156) (lf 137999044706330) (lf 16175186156) (lf 16175186156))) (node (node (lf 7526974222789667537028) (lf 9329000502) (lf 87966299193364) (lf 7526974222789667537028)) (node (lf 16174686353) (lf 8412670155297269645356) (lf 108858631127110) (lf 16174686353)) (node (lf 103367511432038939215151174) (lf 8855401037858544992332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523735103) (lf 1130525565012131902) (lf 8523735103) (lf 8523735103))) (node (node (lf 5972959255) (lf 117657073090646) (lf 7969741119849947774998) (lf 5972959255)) (node (lf 12819325087) (lf 954862083492184116) (lf 12819325087) (lf 12819325087)) (node (lf 52232909938767) (lf 117656200675414) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440941) (lf 891797397742075930) (lf 3440941) (lf 3440941))) (node (node (lf 8191210140627843104918) (lf 774704904257503260) (lf 87967910199328) (lf 8191210140627843104918)) (node (lf 127007486189767) (lf 1026937269984591926) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720846534) (lf 137999447818272) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539291) (lf 999903580008464446) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483134469) (lf 1116987274916986924) (lf 7231889365801174908940) (lf 2483134469)) (node (lf 1351106279510458380) (lf 9150666010240467468316) (lf 7231916403891613597738) (lf 1351106279510458380)) (node (lf 13893198023) (lf 1116994970625966138) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 1130500274499485732) (lf 2007219) (lf 2007219))) (node (node (lf 1433759) (lf 102263641948218) (lf 828753594659684372) (lf 1433759)) (node (lf 11363446580124630417428) (lf 1116987273641672748) (lf 1071978764487688286) (lf 11363446580124630417428)) (node (lf 135804116066455) (lf 1026932873683042380) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 1130525566756962392) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 131948912263179) (lf 8781505945485701529622) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 98963160776756) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 136347495694426) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424567) (lf 792723703497883684) (lf 3424567) (lf 3424567))) (node (node (lf 12013854883) (lf 9150395794262824747036) (lf 7969759141945038684196) (lf 12013854883)) (node (lf 57730333745223) (lf 7114276918) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642341) (lf 137998104690700) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457383) (lf 111059801866314) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1237127) (lf 98965106982964) (lf 7453340366678639755276) (lf 1237127)) (node (lf 1062946280693858444) (lf 963864884029079596) (lf 1071953475720249392) (lf 1062946280693858444)) (node (lf 101553901350691461298487312) (lf 109957605965896) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023543) (lf 1130512369261789222) (lf 2023543) (lf 2023543))) (node (node (lf 11879587985) (lf 1035937874786959432) (lf 909834881834975252) (lf 11879587985)) (node (lf 3825655861) (lf 9150666019036560490540) (lf 3825655861) (lf 3825655861)) (node (lf 53332287332425) (lf 116554675732564) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293455) (lf 76974941601804) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305635348) (lf 9060728928) (lf 6125039693076896153626) (lf 1279039888305635348)) (node (lf 97926681079912863791333380) (lf 1035926878798266420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139264581) (lf 125352782102624) (lf 57731139264581) (lf 57731139264581)) (node (lf 3227975) (lf 91268592566310) (lf 3227975) (lf 3227975))) (node (node (lf 810742502000967812) (lf 837755298638151708) (lf 882795692287361060) (lf 810742502000967812)) (node (lf 118760746287240) (lf 131948912394294) (lf 118760746287240) (lf 118760746287240)) (node (lf 16175177957) (lf 137999715434516) (lf 16175177957) (lf 16175177957)) (node (lf 3473779) (lf 828739301008375820) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1400971) (lf 109960223064118) (lf 909809593067159572) (lf 1400971)) (node (lf 11745452199) (lf 8855274919476792344620) (lf 7969876249829001691198) (lf 11745452199)) (node (lf 1531272257522515988) (lf 9150620998433449492552) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121032761) (lf 1130504673351368752) (lf 8121032761) (lf 8121032761))) (node (node (lf 83418980840616371454885892) (lf 963886874261880843) (lf 7010456384819777716246) (lf 83418980840616371454885892)) (node (lf 1414162721943142426) (lf 837768493180338228) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1117012018962530504) (lf 1080980466318524500) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3490077) (lf 693636815114158102) (lf 3490077) (lf 3490077))) (node (node (lf 2080595991) (lf 136348770959466) (lf 6789149504627947126816) (lf 2080595991)) (node (lf 125908377182341) (lf 102263037575222) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 9150666049822886068324) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 96766150705200) (lf 3342673) (lf 3342673))) (node (node (lf 3825524773) (lf 954848888949997596) (lf 6789194543922755797030) (lf 3825524773)) (node (lf 44535388921925) (lf 918836587021303866) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192058031) (lf 1130512368188047382) (lf 132507192058031) (lf 132507192058031)) (node (lf 810733704162213916) (lf 8191029985643268849676) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 1204359) (lf 837764092583575559) (lf 7010501415318493364236) (lf 1204359)) (node (lf 102815948431523) (lf 85769021292572) (lf 891803992664358950) (lf 102815948431523)) (node (lf 1062970472097415308) (lf 102261695709242) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175169712) (lf 1130493677161185312) (lf 16175169712) (lf 16175169712))) (node (node (lf 81605370723245044590002182) (lf 9329164342) (lf 765702099425329172) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 954857687458938924) (lf 8781650087062056714310) (lf 3959857203)) (node (lf 122610110882003) (lf 1026932871938129996) (lf 122610110882003) (lf 122610110882003)) (node (lf 1040505) (lf 1130514570432561222) (lf 1040505) (lf 1040505))) (node (node (lf 5973155861) (lf 117654858416139) (lf 8191120063133374562326) (lf 5973155861)) (node (lf 12819243169) (lf 9150539922645040398388) (lf 12819243169) (lf 12819243169)) (node (lf 105785658228184424664121374) (lf 1026938371241181270) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178801) (lf 738678308946083872) (lf 3178801) (lf 3178801))) (node (node (lf 10805829789) (lf 774704906270769180) (lf 6272640672762163413028) (lf 10805829789)) (node (lf 127008023109831) (lf 116556688949302) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108016365720617126) (lf 138000521560112) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375457) (lf 909834885995774020) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 98959670804491) (lf 7969759128750899150860) (lf 4630814725)) (node (lf 97318390292621) (lf 6862999537914772619308) (lf 792726999885283370) (lf 97318390292621)) (node (lf 16040714439) (lf 8412634141893413404744) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 1130511269615927332) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 102263910547514) (lf 91266444738580) (lf 1187857)) (node (lf 1098979476296319140) (lf 94565114314796) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076770979996205891734) (lf 1117004865827848268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 76974940913676) (lf 3547567) (lf 3547567))) (node (node (lf 102814874558611) (lf 9329164378) (lf 8191246163922941165590) (lf 102814874558611)) (node (lf 14161600707) (lf 1026919677798645812) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738332016672) (lf 125352782102618) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3473723) (lf 909817293809729572) (lf 3473723) (lf 3473723))) (node (node (lf 1351717) (lf 954848888547098652) (lf 7453277329477995986980) (lf 1351717)) (node (lf 57730333810761) (lf 7114326070) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032805) (lf 1130493675819008012) (lf 8121032805) (lf 8121032805)) (node (lf 3457387) (lf 9127657552) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79174032212100) (lf 1026919680415924276) (lf 909804097522712588) (lf 79174032212100)) (node (lf 4228259887) (lf 1035922479140749356) (lf 882806687403638840) (lf 4228259887)) (node (lf 5839167571) (lf 1026930672914923592) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 137999850209318) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 109960223506504) (lf 111056043720724) (lf 1812111379)) (node (lf 8120639543) (lf 900818886352879668) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 1026937269984690260) (lf 5973385289) (lf 5973385289)) (node (lf 3277079) (lf 90169080578068) (lf 3277079) (lf 3277079))) (node (node (lf 121506572230797) (lf 125351439925259) (lf 7969714100451206758426) (lf 121506572230797)) (node (lf 117111747289283) (lf 1116991672091082804) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727339044) (lf 126452293746784) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3490121) (lf 1071947979906990118) (lf 3490121) (lf 3490121))) (node (node (lf 8412526040113556504708) (lf 7527172387765978988572) (lf 8781532974780047196196) (lf 8412526040113556504708)) (node (lf 58829979639883) (lf 136347898544182) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 138001057775636) (lf 15906676909) (lf 15906676909)) (node (lf 3375481) (lf 909804095509004300) (lf 3375481) (lf 3375481)))) (node (node (node (lf 42334217805837) (lf 116553870131211) (lf 738675003700232212) (lf 42334217805837)) (node (lf 16040452263) (lf 8486403088396713525292) (lf 7969885260326791331908) (lf 16040452263)) (node (lf 119311307530437) (lf 109959619362888) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905708437720) (lf 1130525564072607792) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5838725143) (lf 116557561462868) (lf 6125057705276382412822) (lf 5838725143)) (node (lf 1126004372998078618) (lf 8486403092794760036404) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1558297154224275530) (lf 1117009264277127252) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227943) (lf 792716006916489238) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 131949851967499) (lf 7231916398394055458848) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 1117002666804314166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 56631493189671) (lf 126452293779558) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473749) (lf 1071953477465129008) (lf 3473749) (lf 3473749))) (node (node (lf 7046897703) (lf 9150539909450900865052) (lf 7231952430489609371686) (lf 7046897703)) (node (lf 1495239061920104516) (lf 9150539925943575281722) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131957436039342) (lf 137998776467478) (lf 131957436039342) (lf 131957436039342)) (node (lf 900805696709787676) (lf 6272586616372495335436) (lf 900805696709787676) (lf 900805696709787676)))))))
set_option maxRecDepth 524288 in
private def p36414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xccc24a839095a701d49b84acf959e2b4c2f68ad8a70b32c47514e258d12389271bc0d3104d1c8e06584290e451ade35b809e8d5f4e9c2148daa800f078400386af270938960c383189be3123429146af95424dfc13e80590d1a1a2418e9365063207ac05580b902da06540c68019005e06940d6816707e637c43578e251c16371471b8e631cfe39ec0a884fd04622652357c04f275a4e84357822d045e36fa9d0c04f274239029d6c68d02ce370c71a8e091c4639b4738823302a213f44ca4df1832202ac9bf8df11bdd001e13e805926be001a9c2d3852757061c19553a98dba1f7436953a784c24e8c6d58723813e183c35bc6d705121adc39153a580da01bc70453a3819636aa9cec0412733016402f4007800e4e3e13e83e780b207aa003c68b04fa01cc9cb825103c20064015802f26d64e1405280b902da06540c38099012a0fcc1fa814d000e06449cc400780564dac0d280190d1609f49cb825100b201bc133939d009e001c9d08e0b1cfe39ec070843509fa172c1f3938f026d1bbe3e486eea74308b4357805f1b511abe133806f085e172c55a82190e1a1abc368809f018e380c27e8e2e800f38dc7028e1f1c92390407080c7000d4e1613e9384a73f367c1008da0a73b1a2c13e939704a21a2418c8df180564dac01780b9032a06441f98df11bd6379c6fc8dfd045a172c27e8ab4a7334e646f7539b819e0caa9ccce231cc638247388e6d018e098403680e1000f10d427e8006a72f1a240da8228a72b071468641e183c24d946d9804125c14e4e0ad938aa71b01549b2805e83c30784550831f1c620c6c9c64aa18d161a24129825700ee09e4550538184ae2a860d7822883c34dfc73a81e127020c7c741822f1b9e033c9bf8e7527020c7c74181e1045e373c1168e4b26ce2a829c8c7ed0ea51d8e37586b58fde1b42003c1370dd61bbc35786b50da21d8c04f800707c54e3e37787c90ec54e069c08e31271b3a2c08d8de4a7171a249c4c075028d4e1e344831904e60caa9c0d38100aa36ca9c0d38106363a0a9c0d37f1cea07841168e4b045e373c9c08db2a70b1a2418c5381808e4dee066805ea6d706349a94aa1808e017c6d941e18d1207849b38319014e2a820f0c1e126f64e02550c27d04e6398474181f51b66392c413c04300bd078641381e126fe39d43218639032a06440c681871d76380470e80e126d63ac46588ea70986125455053838fe61f429c0c6430c7206540c8818d1d76380470e84fd1d6232c475384c3092a2aba9bfc68926df01dc9b752f580f24bd29bec6b70e054dee3218639032a06440c68ebb1c3a146428984fd1d6232c42618aa2a6f3010402f47bb8fe21eea9bbc27306314dc63449370a6df09e411241e18d1205b49b7831883b3076400c81e0a6eb0f34032537380ea4dc29b7c16d015a02ec9b7868902fe05ec7008e1d26e3038c0a5536f8a523aea9b5ce1d1c624db49b5806d0d1213f455a8a6f042a04dc37586af0da2027c0648eb4a6db053c6f2536b886210b49b4cea719623ac29b3c689016202cc18c53658d124d8e05280a706314d8602c827d26bf06b40f5535d8322041a032c05500c94d6e34586410c62010c0228572a6b31a7c5425357803600bc0eb535581a6017a9a9c68926a301d40a5534f887a14a29a6c6410c72166239cc65306ca141c24146bf8d7e1ce299ed33d0e7506e60db81b90c994d2e32784f10cfd4d260978156a68f1f84394c7f10e514d163338389092d4d0e97d8030a683011c0ed533f8c9e119427684848e671fcc399533d8fe61c9a99dc46108ed1f5608082d08f1b1f5431646f58dea1df63f2877c8dcb193c34046bd8d7a1b92360c6c10f1a13fa99cc779266f1fcc3c65335825e0bda999c64f0cfd1aee3c484ff0d761e42998c62d0f221f943ea532f8ef21e163f98784a65b1a2417f83010552088a995cabb0d462b2a994c6f50e571f943955327852e0a3c05e5325837a09ec11153238cd6133c990c10109314c7e320863325954c7613c8220a63709dc11153198a0e17741b88414a62f19442b6869109054c5622f8474a627005c016837aa62306c40d78302a61f0bfc1818077035e09e41114cbb80aa035402f43eb867a0faa658c079086e0cf41f945b799624c3c2d185b719754c3e66185a5197132c665a8cb30b5632c2986d30d1f760ed47d7530da60a3efc1db8fac86071a24181530b814a02a42945309896a1492983c0a90172068a982c3bf07663eca981c05b074619c41d053018f921b7a97fc2a3057d4bf605780b500614bee0d881b30c994be602d843707414bde03c8daf25eb10e41f952f38cde148a978c05b0cfe19b433783a8a5df17642f08ac6a5db185c30f827525d7110405e52e98c76191c25e52e783121492342c66d0d094b96069818503454b8e06992e180aa017a96fc0d300aa4b761e680608d0f193c34352db8d1230ca96cc05501aa018a96bc45325ab1d4c969c7ed0ee1130613a860087d701e421b83ea8977130431e84baa5a336a427e8dae8a4f06240d145238a4e02e4291463588d611b43258635057e4b3e0ea81cd00614b3632186352597142c34952c984f60892963c7e10f531fc43d452c587ba1412961c0eb02894b06323863d0b3a165c95fc27f03d54af62338469006107ce0da827703e54aee288846309fd4ae6224844f1959) (ReplayFast.packedGroup 6 0x3f417a8bdb061e0c345db88951b2a3644569818326a64e4c6c980db1b1e2efc08885131b4236bc19085290a46367c210848d01864ea257cc2f501fa034c574c69d0d1a18c4322864300be010c022935b058612245e48ae9173607140798dd692f3225c07e82f50d3a0c1c3468689064e380c6cb80d5116f017c00b804102d60522449cba90616349a39dcd93022e365a34ec9790616224a21ac27126bd0bd634492db0d46307a07ec68905ea2dc416e80fd2806383c7428de1021e10d41908e26886b503c73c40fd85ea1a2421a8af916e20b7434e818d063209f413980fd270e505473b81f51c7503f634482f516e210d416e8af9116e03f434ec6890d1a38346e9831d02ca03bc4ed44358c62191416086310c8a0b0ca0986310c8a0b0c34482f516e222dc74042f58d121a7444982f526ca1cec18e831b271a2b4c0c6936b0632005c140805f1b26365c0b8810f086a3b8a9c6c31b271a0a049e6538d976e2f6c3448319032a501c70c473b8d3a18c432293f505ea1a7434482e31c1a0634a04831901764f2a17ac69d05ea4fdc1718e8485eb500c34e82f515d2502c59b42f585aa1a7431886410d160a7c17a873b0fe61c9c15981bf038a15bc5e4469d8d3a4e349c382dd1d094e1e3449387063e061c18c827d282e4fc47055417830e0c7c318864526d64e4c160802b002e2a840eb541585ba394a9c3d36706564e1c139818d032238346f382cb26be381a9e6ce0b1b2a4f3421a540f80ea1a2414283270306052c0a3801f002e068402f8da2a71b1a749c69412a81b091c0b5538d8d3a4d9c740c0fd27191a76318864505861a7259bc6450c620b0a34ec2dd0d391fd63518b428f1f1fc43c7469da81a199415086310c821a2c34f869d05ea1cec39e87f30fca1c9c39b82b3059e07140fc81f50fea15bc6b947f58c6218e43408e9906363a0234ed40d0cca0a84320863905ea1cf43a187e50e961cdc3fa82cf03c6079c59b8b530d3a17942cc4b37966e144c5a1540d854218c4320868b281e362c16f941516b20bd439d87f30e4e5032a0ac9790c621914a0882c3271a03f4a09d40328173784a0580431b4503f65698689063606349b593650632005c140805f1b2603f421a8d9ea71b383c6ca80432719504631886450581503e15082dd0c62191434482f50e761fcc393940f1d0a38340c68319058209f41398b591ca639dc0fa82b2a81f18c4320868b05d62d64a06c2b3037e07142b78d74a817043c71392e31b4550265db8bdb280f144c5df47e38fca1f8aa02c6d7013d500e7078ad31be91dee3f8877aa8030a7c15a53ff8452399a9fec60f186129863448a7515aa0c2c53053fb853e0aca9fcc0750d12089c112802b016e4d4a9fbc6310c8a4fd61608ae8a7a71a9c6b24ad383162b4a9d5ce090b963852744c2852756001c74481fb040e397a744c2852756001c9e98e5303fa3a229f8ce0703f638329f7d2d11b294eae344828106324f4c14293aaa7c7096c12e8e4ca7b3110429453d3a7a60a149ec93e305024fbc18e868d0c721a24321816527e201649b2831903e207ac05581950b26006426180951b7a267c4ca89891326040428c8dfca7e337b49ed8e20a7df1a240c88318a7c70a149ec82810d124f860c683189bab03349dd4dbd9b7a37546db814f1b7537560aa81511ba536f66ea8e0302a636f29e9d3ed27a60a0418e828527c6005c02193e126ba07d49f2cdd7021e37aa9f1c0550d16017c054861f0bfd4d7602b935ca7a72b340b693ed00aa4f349a9801726aa2b349f693cd02da4d4c00b80750d12051c02a868d27a54f3602a816d271a005c18e810727994f4e9bd816aa79b4f346f3816f1bd12b3614284348d57027c35a870c886b07849ec805104c24f8c06393ef086a2b34038809f0d9e1aac36193d300660104021804515424dfc9e481f51b7e38fc1fd8084a7934f949e48dc2a7a74e349f74acda7de4f645668cb127a52b3602a93d9000e0784346868b0c8218e42d0861b159a4f4c03c83f307de006c19b937b083d4f4e0fe8eae959b0154346868b015202bc02f801b0082010c0228aa1083e0fc475293d3159910d62108429085e10d421993f11d464fce0ca8528a7e332c475453efa7b24fb60fe8db0a7d739b46588e6aa7c74f640f093e3063a365a9f4c0c31b1d4f4e9e98e40a7cf07d46cc53e5846608bc71a53e3863a0154028826127c2017c0668aa11b7a38b49bf806b0e4608bc71153e1808607d470f53dfa6f236f29eecda91962369a9ecc1e1000e1a249ee805703220c7418c80ad017609e4726810715a6381c710868d005a0fcc6ec81651cb2053c2e58a1509fa4f629eec0071bda4f6c18e8e20a7b7043c6ec53d98a5239729d4c04f013e4ea408153d78196027a9eac7f30e753a962bd85811d494f4e115822d26fe39b29e8c0b906314f3e0638d96a79b05c40bb8e02a79714a474353c9845a36fa9e3cbdb17ae17ac5e853c59cb2160474f53c38fde1b129e0cea1159e3aca9c1c62d27061e9a984c04701292b3e21e9308959b2b3456885e9159d4efe0b78151013e020c9dec6cf0fda1b0a9ddc073008202529dcc689185e17a461553b780ae01849dac68d276701040b453b1885e10cc74f46b9813e1ae436c53af8da6027a9d6c09f071a1b4c9d3c7dd0ead4e8602880531cad4dc621c852c95b3)) (q (ReplayFast.packedGroup 6 0x17a41378d431cce0a341098ab2a8d70a4c112540982a25022a34c2f10d323062a33c7ef0ec1519603b826f01790fbe03c83eea8c70bc44575461884e108c9c2545f8d1201dc11282950179517606b81a2a8b71a6c29054599c9a38ec6e054579cc251562be8ebca8a71d543ab87ef0fba1d8436983e3013e0fe413194519b8e38ec733540b87f232729dcc0b5021204e60bc80bb015e01b4344802b01b608a409c813705e2502a1f9c07907e52fce3028689186617ac5f94c2d97e630cc2f58c3097e71a249dc8c2c97e31a34345807b07f2106c3448bf317ee17b45f8544f859a51362e58b70a89710f4750544980b209c405e543b9d523ad42e5943aa88f39d471d8dcea837190431c941aa8770e1432086390d1250ec72d539784fe4e5a9e0d3c11bf551060bc806d2881511621e84411d4d506e13a941aa887510c74f84231d41510e21584251d51393e12f82691c9d510607082cd275150fe2bc8c2aa87b397475d86410c721a24751943b8b4250e62c08c2a9c7709bc71d54379cae15e472f5425a84a0fcaa1ac5e90bd64ee40978a2c9d37078474d543380b207c2a18ca39146a179c518542f891a0432a16ceb10c8218e434485a1278a30baa15cea90d1238ac29b8c24a8531dc422a54278a6e22caa12c0230179508e1168e88a843034430f539b81a24e6aa0fc689283b01dc13d8229005e10ec1f9541b8b3a180aa0ccc030a2a303228fc6d50f921e6c7338e231ce239d434d851f0a6e39ba36cc6d9013d003e1788689001d504e6fe84fd1bf14da675d84fd26d11ac63ee86b0a71b4e34a095417a72e3a8c2138ea0a82b3a3c74b8cb109fa3a429f5d3eb09fa39c2a09ce6704ce3a6aa07c0b9014a02ac346868b012a026c00d804907e61052a05ce23029e376a9d5c0fd275638721f4c5cb07d1502634d84fd14314e36132938ca80f14dc6e853cda79a3a5c0c38e2e801f172c34b8c32801b0994178800d001e04e41f0821aa80712549d453b1a7623a9c2158eb0a7ff3a5c0c98df4a7ef1b3c04f53f58d16187a135d3f504d609b472a53f59cc209a474d5385a70a3ab29f8ce671cda1a6c27e8d44a7cb172c60953db9c02190431c8689043630ac38685a10fde32c43688df9085e027a9e6c189032a389a9e5c57b1d311f4e3f887d30c59389674b8e251c5d0c461788310a77b02dc0558689034a06ac9ff53978b26180a9c6c26d1ce94e1e29b8458a6bf060c19353478d1209cc9f046b58022027c35a86aca6131b5c10b87118f3a1c4296dc2750c053a067408e1c94c306bc53052d380ae064c25481089d030bc473a474782f201b43a347518fba1d4273bc1af04a538ee0398689047e08923a3c311026a1d1c3ce86f09bff4d1c9fd4deba77a027a6efc047048237760d781d69ba71b4404f476385e2027c3b181349ba3027c22c92d30d9d2f2613a861695f3398c1788e78828f01dc0a34ae986ba4b3a530c68900ee08f4113497b85e2085a4bcc6a718d1209e23185110a011b2e2888d56886b016421a46b980de085a34ec5f50d16185a2f9c68b0d12095c12a83db84de08a20a3c689028d0c3e3bb87490d990c26388879d0d950bd603980d1048e4c220f5c6b90eed051e0da8277045103f634686310c8a03f418382f50d3a0c3c0cc8327028e374c0b281eb061628d46de80d101de2d646ca8827058507ae07e8307061e066419381470d1a05944e38dbd01a20bd45748d94828f03f4183830f03320c9c17a868d0d1201d40f583db031e051c0b580d106122ba46c8430981fa0bd4187810f06110f6e07e82f5061e0c240f59409021e378a184c1eb17b62edc5698309031e501c6fe430995a629820f5cad300ea0c1c0cc83270d3a18c43228309061625ec1ed8af9016e02e40c78dfd12f237b40f89397086a07ac2bb8def058637ac01781a516b207041f98ad5043237e4149870d085a17fc3f785f31c0125e656983db15f202941858075060e0664193868d0d122f240a4816b112a2b4c023869d12f12f260528ad31ba201d400b813b112a28d40aa8db9048e025257ccad307b6298603a830703320c9c34e868d0d12051c9a9816b002e03444bcc05f1b2522566f581f91bfd224e13881ea87b72b4c16693db06160c1c0cc8327064a0b5434e86310c8a10d41618b5907b629840e093e487b71a7421a82cd06160a8414282931b120f6c6ba81c50b760acc10487c78e5a1c263e7870887b718c4320868b0add0c3e07e82f50d3a0c1c34686310c8a1a241878309061635244be897b11260c9c7018ad31bd20b34710827103e24e5c21a81eb0aee388c1618e1f005600bc0d28b59038205240a58ad5043205ac05c829301261c341f985ff19821fbc7158e3107b617ce3e385f2912703f417a869d0d16224c6e98ad303064d4c9c98dd1005636dc16482cd1bbe376419081eb04ee377444a8dda91270bd407e830b12fa1a74344889315a6060c9a99393028e00ac00b81a100be0b744bc83211b4125e66c9868b059a363c6cf8d9b03d609dc6ce889584a608bc530489385ea03f4185868d0c62190c44a8bc919f2121457c889312f204040c28de6979303f417a830b112a03cc5ac82eb17374f4c6c54af98d1a18c43228643091213b417682c300964b8c6ca497981fa0bd434e810d112604046f348958c6219141608e0d05ae2d62187c97915f2) (q (ReplayFast.packedGroup 6 0x24bc02d8385087e4d3c13a868d0d1623a406a80bd00e6106c5b38e91282a3a4c4738dc696cf1a241788875115e22e4451941307ba0b3472c492f8c7251ec9d286432742506ca458421098623a44978e911caa3a3c74b8df51d260ccc24a84fd17420b2c74281e70722514c1909490925f190c31c948b0986506c34482f1125e300ca098c131cb23a7c75682cd092a2d9a601c68916d2300c19081011bda0b1c6f94c138c8618e4261868d0d161a24a0984fd1cba3a8c1668b7116ce0f742498b631d6e106c20a804125bd24be3218639098610849d08c13282624bc0708e591d3e3ab4a4a940298271a245b494191cba0b346fe492f88421a2427e94131cba38bca3780e1059a03245b5809f0da21fbc375819b026923a63448d9b1b26368c9f794708a3f09d4346868b1b3a399c7368e4d1bde015406a82cd0a3e10fc05e8073112e221c3ccc41b07ba21ea28fcdef0c72190ca458e6b098639c424a84fd1741018628f8061275604e43cc851f00c24eac474892f159e0e146098e91282a3a6c2e58e8b9d2e389c74985371a65304e567838527560bc4745800f18264e12745cacf070a4da43a34c3382a2373a3a3c7471d751e6602b8798925f18e432085a10272035402b868918663a4472a8e8f1d3624bc2c085cb1bcb30ac0978a2d276a017a619c2f118663ac4a16869b0a523ab2619c5290a3b0bc4344851d0b9630cc34d943c8a3b18e432085a11d4e3aec27e851c8e8f1d1c75a48e980c2147c47493f10271378e2e58c2c983339841638e8a91d3147c0308443159e23a47488eb105e21a5ca1648e98c72018432093a50a3e04e42218acf0b424e842878421015251ec34488e91caa3a3ca488e9b0666160404f85cb0da651dc61587dd025e1d5c516838d07564eda474c0f905e223a4a1d93c091d30bc49d0800f084238c4064809f0da21fbc375936d1bca04d2221c443070a23a47488ead1d620bc4609c69b285523a64748e971823003c75d48e989fa512c3a38e271d3614dc2e58d328e8f1a241789475181a14dc718451d8d120bc4a3a9457182104e632086390d12366c6d18da91b660bc42e58c1327de2b3c2d094391b4d018628f805704ea04e406b851d2836180c05e8acf002a01843a38d9480c3035c02b9427073201823a3c68927de518c6d1451d8272015c28e87991b29147622081390a3e015ca3d86310c8a1a24474851d1d2e397417883211d0e041c16380db0e8e378c16080ef15b923a602b8da90f333064083451d887e4e8421081390a3e015ca3d93a511d21fbc36887550f32027c972851ca84f015c0848c19802e4d5228ec4fd087e4e8421080570d12368c6d58da705e20ccc60c9427285e1472a13c515292523a627e843f0842015c3b088e9291a3a4c747833307c60fe4a478dc691d313f434494691b4504e613a805728f61a34345942701fa38546ca8e171c0603540648139283602f4567807328fa386420d83dd0a6e23a2a13c2750a3e015ca4b941b159e509c6d780d5017a00546d7805700bd509e567838504ea015c344949927de505427e80d505e23aa471594270179526613a805729320bc46d18e931c4e035429b892b0179526613a80570d1222bc6069419017a12b406a8dad0a5e36aaa4bc51f28f6110409c9491292a523471780c928dd525675480c91c55524e228838aa9233a4c0648e26a91b13f43449468a8db365c0648daa8a3f147c6ce93f180ae4b969aa93b525c94ee63038bd28a4339d432086391cd61684a3f93f08a3f39b4a468e75085e39340288d9d01aa382402b947b274a388c290851f013e03049bc8dc28a3f39d42178e4d00a21b4c3ee87570a3e2b3c2968e6b091a0ccca3f83908a3f39d42178e7109fa147a290ce231cda39d42178e4d00a251ec290809f019239ba290ce75085e39340288d9d01aa1b4c3ee87570a4251b4199947f1cde0e341d583ad1cd201a602280688a431b543e4879b0da21fbc375842f1cce1a6c27e93b90a4152366ce80d500ae09d4a46941b0c0602f400a802500c20e64084548d9cda39bc2118e4d00a23674a3d93a5088210fca46809f018a370ca47c04126f552367368e6b0666382473884fd084636749d286d10fde1d841f183f707f239a46e1804526f551eea3d826504c63952a3dd47b1ccd04e621f93a108424e9404f86d10fde1bac22080a900ae04e4a468d94827302a402b81391b46523602f8017020d04e60548057020e005c09c805f27dd4ee624693b8a9171104a0d5489884210ac9cb8e8ea90f183c22a5481a9023802a42ce7b1cc6172c7415483829600ac44954818b9637baa3fce750b023932a3ec68d0d1601d403980791b76106c4738e14a8f709a47265403859a500aa3cc17d030237f45698e18a8ef395474d86410c72168474785811a8151ce1178a6ea8e30bc41668b689a8f1a6c2c08d449a87352c6a385ed1a85512ea2594711cde51cc74993e528eb1a24178869b183151ce75a9471887e3a82a37c4411d654f963448ea31ce23aec65882f127ca3ab2473c3f911cd0fa619983e8a8331a24a0c8c18a8db39c421e8e6a9bcb037c6f24ab382f205ec74b42158a6e0852186ce2704ca388a10ac689181a34e46998215061a399a498ce211cba14dc69c8d330bda34c2497ce9b1caa190431c8689070a16042d0892f126235046088d45017a) (ReplayFast.packedGroup 6 0xcd425683a080fb018405c80b70bfe02ac344946b00fa0184135806d02da029405880ab0d1a1a2ca3d851d031221c44e282f10dae37b46cd8e5b1c42013c07080410846032404f86d10fde1bac09a814d16ce025a36bc189014a02c436b82cd26f2364a36bc1ab00a202dc05c86030aee05b4346868b0d1214845b88b6903d210541ef870300921e7436b809f28da0f2496c49c5814a02c49bc8d9c90e31a3434586890836059c4e282f10a42284c1668e5b1c4221c46e04a138d1237a46fd88711b7127167378e231c9a370c6f783f902a20b344de451d80fa09ac1c28061032e1474376c0b9016e17fc0cf8293281d1476346868b0dda106c28e82f10a420b349b6451d9cde39346e193eb07f20b345c3407d80c202dc05280b101561a240c281930a3a298471d82290032017c0368d9b1b1e36bc6d58d9728da36640288269085a0fe403e451d80c2064c0c2826b070a147444a82f10f3202940589378912b1a247378e2327d639c429b8bb11a720c2c606451d83261a340c280b9016e180c1c280a501621a2c20d81670a3a0bc43cc889509fa50641cc8066912b1a246e68e2f1d6621c60a883f913a11e6634493ef1b5e36ac6cb86b18a6e3032290c68916e22da41ee8b62862306ac0f486ff0fba1d14188451d9cde388c6e193eb1ce214dca05426b80da01840b680b92742506c9d8826b0a3a3a4472a8e9b1d1e4ef419985810a4237d407086b10b96399ca288a611c7a00dc00886ad0fde1b443aa809f15b203049e646b18c72395405c941b1d363a3c2c086410b421a343449477185613f40978e97145a06240b245219caa02e4a0d8e9b1d1e160431c86410b421a3407c818527fe389c27e94770b96399ca288e3b02a2059c509451d8c72018405c941b0c82168405b80ab0d12147472c8eb1278a2f4405c941b1d624f1431c86410b421a340c281931d5a1a6ca168d4505e204bc7368a311c76059a28ec0610172506c31c86410b424e8403680b701561a3434488710a3a062429087990422298471d82250452059c11581a5138a225472b8ded1c425164719833301c2054401b80c100221ac40404895859a22524e2c9c5286e3a944e2c68916de2ed409789c48f3318e432085a10d121e645c58e571c9a397c17885cb287d148631c86410b421a343448e611c023a9c1668ebd0afa2dbc5da8e81025e38ec0b389c48a3b018405c941b014a02dc05880ab0d12147437085210a5a08a25e8cdf9059a2dbc5e88bd505e217a4736946b17a52e2e1668df705e237ba3ccc6890f320bc4a264acf9b3a0bc4609487180c202e4a0d80b701561a240c986e10a3a1b7c290c5211ce101f601b93be80c301844388d9480c301844388da280c301b403e868900c201dc1378225045638ec530817910e22b3a1f0c68b0c2e1a3420d86ed17161c3c1f082cd1a86396c3038e5e8e1f1c3c9e385ed0bce2f725c5ce61059a3ad4a23936907f22e1a567c51f1b5121c603080770d1209bc36fc6df0451147e6d9842f1b36014428f470f976a2f441ee8b8a8dbf035436f46e18c7219042d08d9b1b66369c9f78d471b5d01f6344806100ee09bc11486e1015201f436f8d9480fb0184370843f01521a2403b826f045201f436f8da28dc31a2403b826f04520084a2f85fe80fb01b403e806100ee09bc3448225045638ec53093a128861b84a0d80a90d1201dc13786df04511c0600886b18d621b1a376c68b0d1a106c34494131bf636e41fc8bed19460c2c5c346e18a3e36a236fc0210a5b006402f451f9b3636ac6cc8d8f04d200dc1fc80c5088737ac04240618c8218e4344806100fa4eac0bc817715663a4472a8e671d3637d456785cb0b423a3ca3b8581026230aa03ec4431c1e05f4a3c807d1bcd110e0bc8177156637d403ecacf29150186a3d93a500c2147c9d58c031bca01f47488e551d3637d42e5852d05963a1419084430a521b761c294151d15110e21e84428a5b03840d58051070a2edca0a843d0a5a123408186df0f921c049e581e880fb51ec34482f100fa39646fc8eb100a206ac07082cd16ee2dc434d85ed1d5a07a421e852d0e0612343ce86e1020501f6a3d838505e2304c06a807d25ca0b340078e008d670f849f29475064230621f0c4fd28260b3472e407d85e21a24438887516d22dc41ef84fd2902172c1f080e11cc23aeca2281ab0a5a1234a2081030dbe1b743e487dd0d661c3c3768011042e04d4019807d0456053404a8dce9bcb300c28f93ab0c72190434485a11be6368c7488e551d1e3a6c02a80d50b02172c6f294769be718e428f86410b42300c9d580610d120bc46f98e591bf23ac49e282cd16dd37ce601851f27560184a3d93a505e237f46f986390c8216846fb8ded26db0b241908e529bef1a241668df71c025204a1c4dfd85e237cc6fe92e5801e39826fed3a103560b346fb8de91bf63804a40858101924f6a6f9c6390c8216843448b7116de172c73094551d4d304e3448d9b1b26513c6d94c038a3e4eac0308e671c9a37bc73a82cd0f320e149a7892e96cf10541e48062925f39c49f588e78d362ee23ccce750c8218e473585a128fe1a5c5ea451f80c21a3434582750a3e03f47078e151b2a381c6f38e1700aa035416688e7087e02f4039879928f9239e7038de7059a18e4321948b1c26130c70c84950d322eba28fc0610a3e)))) (q (q (ReplayFast.packedGroup 6 0x368c06a8e27028e01640f88e9329223a3c10a80530666027c36887ef0ec20f8c1fb8e8d008a017a006c061028e003473682f11b5203547568e2b00b21a24754853700be01049da8dbd13b10036030800d06220354138814700b21a343208639042e059c36b83850b2e14b40f6421781aa4e72070c6ab04350036030814701c2051c186844503e2085c1ef800c861b09941868e711cde13f410a444584e21084215941687bf035402c83df1c5a03049bc8dca87bf035402c80c9018a4f7a10bc68900a639ac7518ea11c520bc429b88b083e310fc9cb400d80fa2acc0a393a50c6219043458689013e1b443f7870d04d618142b7800d1d6639bc72284fd042d003632086310d1615bc04f86d30fba1d5c36887ef0e1a1bac36787ed0ee2051c1ef844504e2051c02c8e711d7200340f885770b263a8c1da838c888b1a2427e8445042f0bc40d482170386303a222ce231ce614dc9c385c11a5d0f7e3448e351c92387c17884fd0d6109ae03e80d504e2051c02c868b05324de412a40e19b3a0bc43cc406184d603840308e071c1636541f081f51c090a0e03b92c881c30184070826b1caa39e46d183e103ea38f209cc0550086018a070c06104d616dc03080e104d604e40bc806d088a0a0c1ef86af00aa523c1f080d300aa01dc34586890dbd1abe03b86891b360144357822b044e06bc9f342839c9e1114345861b0d120a0c2f983e104a21acc7268e331cb60bc4116860f14ed1ace2f983e100aa05e4036948f00a24f2439181f51c8917ce3448d9d1b560bc42e593fc85070a0c345861b0312190431c86891b3e521457c805501a622e461880bd17e610f42d044459b661114741413984d6018409c85b79b52396473d83e103ea390209cc06104d6038409c85b70d66366c72e805509fa1a6c49d948f0be51ace2db80510be61acc37093ef1b5e1a6c381818500b601dc34686310c8a1a243218107021a00ac25682271b2212141208cdd058603cc59e45f3885e0f7c03b8e4f02f201b434586890a3a02cc05380b70be60f8436fc2570a5a089a36ac5e71a8917ce9f78daf27d2027c36a87c90f36516c246810d0e0516de1ef8db3088b0f842db43df80ee1a246cf80d307c20f7c00c80410be6089a1efd2e11b3d04e609c806104d6038434580a5030a067c222870307c209449dd413981c209ac1ef81390d661c0a09cc26b01c2018444a86df02710f7e030826b103e0f7c44ac6df1b39207e36f8d9e8b6f39840fa8e4a8a3b01dc345868927020892070c68b00c2038403b827b0d12089411481af04ae008400c851d26f61a2413d8077045206bc28fd3e71b3514769bd8d9e81c3038405c80b70bfe01849fa444580c2111428f88e8888b1a2c1298d9d1cc639347388def09fa0b3428e8a5881c30184727817900da03846d48e591cda01440d582f1064e1acc7368e7b1b521a34345868904a6372411780c3042e1c343f786d1013e3aa420d842514d63a7c22283fd14d20f2474e43df85e20184727817900da1a2c3448253112a16dc11780c314de207c53a84fd07be397404f81ab2611225634493ef28e6363a070c06101c209ac9ec86de90e3108c9eb474787ba29aa36fc51f0d6701049714521808201549bd451f8d1a1a2c34482530836147c17885b70a4239f4759822f09fa29ba2dbc68b04a61a246e28dcd09fa147453745218d120fe45358bed045e13f473f451f8d16094c7318dc31ce239bc27e83f9150e14769e483e180864b8a135c061064d0386727817900da366c6d58d9d1b3e0144065842305e206ac04f86d10fde1bac3868217045608bc1168d8f1b3201cc02380e1019e364404a80df029a04d2070c2f127b21e62030c0611c36381c6ca81f900fa3812030c0611d3239546d181f91c7a01f60218cba80c3018405b80ab0c8218e403e80e11cb23ac41358df9059a0f842cc8eaf0af614749dc8ea887c33ac432086390d120bc45bb8b710bda16645b7426b80fa03847588da900c202dc0558689030a064c756869b04d60bc436f8e6c84d750ac75640e18d12018405b80ab0a4208a4017822504561a341f081891c76059c53082110c72038403e826b00da05b405c80b10c621904345851f0836185c2cc856f07460f2c33f85b70e1e1acc50982cd1cb62fc4a2c46b38d1a059c1858dbd286116de34586171d6a373c75e83f90b6d148603083e101c201f41358acf0312190431c868b0d1221c430b8599138a0bc46f186410c72166434586170d1a1a247308e011d7a0b345b7852116e610542d683c916c10f86070807d04d60e1403081970d66084471d83e08e07366c6c98db327de36bc16688e687c30e1432086390b320f82359c74705e21acc38147479cea39346f782cd125d1b5e34486d705e21d1c9f2947513ae30cc71847478d1213f49b48e2f1b9a172c0a889da8e071a245b88b690b964da236bce751b86388ca048e7086231a346d993ef1b5e365ca3a8d9d1c76059ca048d8e81c301840c9818500fa09ac1c280b701561a2407086df112a304427e94750e8d03866d993ef1b5e36ac6cb869b0a6e34e203ec26b00da01840b680b9016e02ac30185ff0aee181403e8e591d5e014413480e11bf20b34188851d8d1251ac73640e19d520e140b680b9016206140c98e2b292a3ab4a30809f0d9e1fb43b8938707560eec1df8e9d1d56) (ReplayFast.packedGroup 6 0x4b62222c04525bd07ce02c81f2885f08e41f4c72d07b71f3c38c43a983b61774349430d80ae0fa2135c5e104a10786277866f0cfd052e00b92e280c3016c1d4401f8dfe1f743a2400f801a4d1c006831f04e61a3434483190172003c71d937f02ce0a4c2ff81e1269a007c13580fc803f00341398689063202e4007937f052617fc9a681e1029600341398689063202e4007937f052617fc0f08e3b14c206540c8831b003e4d3438783db1c0e379c1658e0c801f003c030842f001a0c6c1398689063206445db8445008206549b39365063e018c18681e1269a35040f389311cb511166c98da10596366a217c00f01fa00341398689063206440ca831b060e504c27e8e25022a3a1a030c00f01fa0034139831b063e1a340b380611b7a2852030c00d0d120c640ca8191060e504c27e8e5d1d0e111416589c6801f003418f831b04e61a2418c80ab02da0644007806100824d9c9bd430d808200341398689063202e405593650d1a1a2ca0d85ff07920a4c1864061801a0c6c0308e071c1a07fc70d40618d1a003418f8167085e0c6c1398689063202e403085cb03c217fc1498dbd13ae084c4ca44459c4a05446e6442f801a09cc3448319032a064418d83070d1a1a2c1ee941309fa389472e8e871b9a0b2c0a8841b1379003e6c98da11b360b2c00743db89fa397474381f71c9109ae13583db025e28d4a1a8a3287b71a24616426b9a92350c2f58d4083e31d243b2414b9a8617a436a40619c9a39940ff8e7280bf1b0c3f686e8801f366c6ce82630b96003c6d9401f8d1a1a2c20d400d80be003403a868900c2060c0a5801f002e4d546d48da300e2060c9c5814d27262b4c6cf8d9327d2363c6c8825f009e05f401a81f101021b143f786d110e236aa0f8c22b045e4fe46ce4061864e017e0308059001a01d4344805f0306520a02fc06100b2003402f826b1b45017e0308059001a04b407e8893003200ac9a980a500be01840a3800d1b5236740f885cb1b6509ae06a826a842f00b41c041f19b2e05cc0388271028e016403a868903e2085c2bb860303da02e4015814a85631a241ed4061801a018434480750306052c00b801f01ae2b4c190805f1b2636440888da080c3003403082b11b450c3620a809880c3003403082b181aa0154135c0750d1a1a2445b409f809e01446f64061825a03f456980750d12366c6d48d971b260144134807102e60b340078db3085e172c6ce93f914c238ec1378229045636646c7802b018200dc221935307ba063c5dc869b1b5d003e03880510d1209d46d5946d0846027c36987dd0dfe003c0f481a5035608a46ce400f84ea15dc301843f1b6215f46d3400d80c2051c0068e15275607c470980530856003c1938e0b1c1e365406981471c1209949d2805907c2017c702801700660104022822d0a5a36ec7088de701860fec0be8442801f003470a8061028e4eac0f88e13066610ac13f8e0f1c1209946ca93a51c2e386c1da800f088a380a007c05302e6032404f86cf0da61fb43ee87710eae0e342bb85fb0c06181422093871c3100360078061001a0ac473c8da301a6051c7338e9100b21a3434583e100be38f41288041276a01141168de11b8e09ac74642b1888a368a007c00d0562034c030800f00b218c4322832307c2019c02f801905860c3402c86310c8218e417681ef0cfe0f2c2cb452d80b20fa60c28106861b0ac40308059001a034c02f8019257d0ac615882f1001e0034030814707d201841ef801906190fa66cf8da90d1636cc30d85f2861b051c18680cf00e6367c02c868b0d1209fc1ef81ad1b320944116809514de067c97593ee87bf09fc1f3430d9b3e36a4346868b0d12094c6c7822f14ea29bc20d87468563003c0308059028e00346ce80d31cda398c346868b07c2017c1288041276a01146ed8dc3279239a4135c41d02a60fec4c7400f801a0184186826b088a36a40078db284d7003406b8061028e01646ce937900c2051c6e18d9d1cda003434686310c8a1a2c1908e6507d238d415f826b276a01146ed8e69083a054c15883fb134d0c360068061061a11146d4430d80c2003418683df088b0164135801911250fa602c8e3687bf0bc41ef82f100e6035c31886390d120c843768da10d02512422093ef05d2305a1efcdab01ae1a3434586891b1e106c1fc88a317da4fbc0c4844128910c36030800d028e1a343458d9d1cde0c340218041276a4d6c0228ddb1c6a106c6e18e6907f2054c739855b13dd0c360a38d9d04d7035c9cc400d864e0c34030800d04d6368a186c30d1b520184006826a861b0184006826b06190c461cc84be84d71a2c30b826a861b051c6d9800f1b390036006806104e2016422081f10bfe180c3028577061a368c7488e2729123a4ca488e8f1d3203540298333076a0e343a987ed0ee2116422a853d07ee3a541888e8c861b0184138800d0882180c2bb81f1028e4e940bc830d1cda3aa4a4a8e9f1d5e09940298425076a027c36987dd0eae37c41c74311808a4b72186c06103e2051c9d28271001a1104301857702f2085c10dc0d500b214b444942179b3a51b46d58da71b6209942118053066608561da93ac801b01840a393a500b22acc0068da31d22399c7138e9701aa10b427e82151d364e342e589330dba3a3c1f487610fde1b4404f80c126f2371a10ace97085a)) (q (ReplayFast.packedGroup 6 0x117c26684769c4702b4055831912b60c2c7114e6185aa136c0cd812a9cbf028400a92e11cbb066c76e4e5b8cd6040426680f109324cbc23b4e578a8a084c1ee85d29cab118426d80f31c9f11dc726c2b51c971cc43c14e4980e601d40b14e4580e601dc03a8ffb22c208bc8b14e3d80e601dc03a824f04aa0c8434881668fdb02ac3f64e3b92a61a8c4c24e378e061cfa719c1c31b8538c6039807700ea3ffc8ac81552105388e03980751c43388c710909502a64042711ce2322b51afe35f87ea9c5f19543494e2d8e3211da715c5130a0138a633786829c4f05540a790049c4b1a9c4594e23a10a05548004e21829e05447ec4e1f82a6406270dc049013106ee0dd81bd0c9938660d681ec9c2f063417d81429c23120427d4e0f81ae38360c480bc9c1710fc1d34e0384de088a700c26f047a06bc1104df99bf23df26fed053006a43426fcc20703f63d726fbc6a50d3e320a6f7c0571bdd37d62a285609bd337a405e8075060537ce1fc83f71fb537be02d84ba8e2713f41f146b9845e1ae2370c6e10e251ae604083090d7137b62c981ec9bd301dc13c80bc8627012c018401f84ca06ac16681e9003e0c4a6f3c4330af20e326f2c0bb015207b400c80629bc712b46f0c18b01c604224b7c43712dd1abe17d86ae9bb7092c6e7c0d101313736128825307c205840ad824d1b2a36741788da29b97142c049816a9b9337242e285bb169d37265ad85bf1699371e22084c094270c1c5094dc5a40e0b2488b4dc38a86157a6e0c45f098e11da6ddc5851b731ba43d34d478f52157a6a1c6470ad925be19e83a2928b25bc35189449a8318e49994c338aba30c63a787bc985b175c30f43838a9a072c2b7437986f2006c1c14c2b8092102c19b837a98334ccc31d856e982f1cc41594c138c9215ca608c2a30605303e3bd87a90aba189c23a4c0d86e21222601c36b17e7119424343398c8e15bc2b6804b06720dea5f8c46509092fb6375871497a30dc42b94bb7a67a50025c5c5e90ba12dc61b5931696df15340184b678a26140a5b1c06d00e2275c57cc46115b31e443be8476959f1b543b94ab38a9a152c0184a878e3a08e253ac293064d29be37e879294d70a4c30d4a69853e0bda530c27b14b306bc1114a1580e201ac50a4a3380e201bc4ed4a2d8fc61ef250ac44d0805284e0cc832493df1d144eb49db8a8a174a4ebc4610a09271e13c82fb27c1271603980cf0179269e00b81d6932b0cd41e383a0931f012404b497ba7861d5249dc93b1ee209b47bf493b84c2097c7cd49338152029c2ff493181d20a8c0a1492f8316041a474c1d903b60a9416048e7818a00e41fe8084916f091c04c48b19162109c218928a91634a84212928c8b1316242c7864c912b154c32648938a0e194c34948718a121a4a40fc52102c51fce1a0833f0c991d8e03782650ec50386037826505e203823f8c75f0fdf1e4427f47ed804a041a3f2c193020d1f7600b92e08fb7005497047d989d6119439c47d78a7a114a3e8c32f07151f3e025837a8f9b1e341bf47cb8dfa0ffa3e4c3fd01051f1628384848f7f0cd41bd47b9805e0df23dbc64f0d251ed63a494288f674c440eb47ad866a01823d5c43f066a0e8a3d2c6ad0e4d1e76197838c8f370d9c2ee931f0ad91e6639186d28f2b0cd41be478d86760ce4326424d849a1a4a3c5c17b0e911e2639987268f03010c9704777895a0e82221c06b08851dbe037897a8edb109c9c3476984d251023b2c64f25e11d86344930e826b01b409a408580d6021210cc06f043104de0368136871b014c1c6408180d602021f2c07107c90e2e029838a8723014c1c8438f80a60e3a0f4c05103d1040e027810287c701c41f1408380d6020a043c06b010d078632781e08ebf1f943c6475d8fca1ed23abc7e50f111d4e3f2875c8e6f1f9439b474f8fca1eaa3a5c7f10ed11b6e3ee86da8e931fb49fb47478fda1f123a1c74b0e851cc63a587308e3b1d2c38e470b8e961c2a37cc74b0df11b9e3a586e68e8b1e943ca47238f4a1e2a38cc7a50f011c3e3d2876e8e1b1e943af46f78f4a1bda381c7cf0f7d1bfe3e787b68dfb1f3c3b646ed8f9e1eb2356c7f30d591bae3f987b88dd31fcc3d946e18e921f3236fc7490eed1b763ce87ca8daf1f2437e40118fde004236ac7ef0e9d18b63ed862c8da71f6431646d18fae18b2356c7d10c59004635680108d9f016444946c58cda4d2a361c509267d1ace03b93248d6301dc98d46af80ee4c72355c5dd25dd1a163278684813b01cc04e409980e602622b7c6510add0b0e32a82c287db01e41f643f180f20fc20f7c05903dd07b602c81ec845301dc114422180ee0882111c0770445089603b8224844f01dc11342ff8d120bfa242c65309090e8e02d83a2820f015c083410d80ae0432033c05500cd025e0398096812b01cc04a409b80e6026a085c0570215042602b81088adb19442b645758ca215d22b8c6510ae115ce32885728917194c24544878ca6121a241c65309051226329848880c7015403142c18caa0b02162c65505890afe32a82be8d07193c34143058d120c12180c68906010bf634482fc8d0301d4961414580ea05120a1c0750285052603a8148874b016c1d243a780b60e9a1d0c05b0741003e1ec800e856301dc158467f82f251e2318c66d266517ce32a92fe8b6f0cf497c452d8086) (q (ReplayFast.packedGroup 6 0x204a75dcf09021e3bb274ac0b5016214ac25386e505d63a52759c0551f793ab62be888e9d4f02d405884ef0a563ac47538eb31d5a0c8475cc0551f8e3ad60fe8f7a9d6702c405a852b00ae0154786810f1de13ab602a8f2e9d4f02c405a84ef0a5638f47568ea69d63016402a8f5a9d5f3abc918921d0af248ca757ceaf253a15ec94f4eaf8afa160495b4ead80b6016495692950afa489a755c8890d46226a754c9230d46244a753c96d0d46250a752c72905693a8e0798ef29d2b016c02c80550026008474a81dd03ae3a3c7d68fbf1eae15f40fe88d51eee171c14989669d4307f479b4e9f9e4207f47914e9d81e6500439787191cc53a6e72594009d33004c0108e978526075a74ac0551d263d0402c805503f23d5a749c0551f7d3a462ef85749d1f016c02c8e8d8a921672732c0ef1cc93a2e22f8e87265e4c8a743c0f31b81017e00c83e6801703140bd815309fa1f2402f800a9d0b0cbc1d7838a9cf7010473d4e83808a4dd2740c01b004600a401792bd090d1c4697e83a28de310fc1d146b98152029c3014135866e0fb2005c0df02a604da001c1b907cd0006178822f000604d4000800b0d71000e37886ef0e221b243b7800301011ae612d86b89cff0c7417e4e7d868a19320f4c26303d139ee06680629cf310ec1a283ec9ceb1c0c2e647eb8e061e4a2abc7270e621ab43f585570cf527e673a80ef01e627e273ac9b101e22c62739d0a9215e124c8354e718d121a4a39cc4f10e7139be1a8847b0efe1e0c37687310ac218a415b46258a8a1572311c6230c4a393a735c34d0b7a1572734c1c5056e1cb439786ed0e32157c31384769ccf1a440b24e5f8a9215b2712c5a70a861574711c3ff0e1e1eba619c5451866173260bc2a7058524ae28984fe917f179c2a385cc916717840498252915f0d741b78030842f005c10b48ab80920272453c5450abe21d660b87b08ffb01cc03b85df03a209523fdc7fb0ffa389445e47fd8ff6048c71187fd10ea1b92451c2c9234921d643a87ed015e02b4055866f0cda4bcc45588b5063222fc49588b90c0617b449f82c924e51ff60918e230ff621d43f680af015a02ac3fe86830cda22d418c88bf1172180c2f68e5e8ffb1fec09187fd1b9a22aa3fec4c50ff622cc43a87ed00e601d433587fd115e228c453850902d122be28888ae9147117c039807509321e1c3bd878f08ea22bc1a392bb02d238c428588a2910f1de43c284988ffb12343fd88b310ea1fb405780ab014200543fe84f1115e149403188868ffb1fec3f688a70ffa02ac050807300ea068c0788e649cbf44dc89882c72239249e0788e628ff71fdc71d81231b9a1fea48bc1c30ac51fee3fd89170d46249a722c4ef1c511fee49587fa9c6338c47fa83f71fe138c61fc83fb22751fee3fd848d0246388c3f680af015a02ac18c852b1c6138f633686e49c6301dc03a8e31127e0bc4080911e927f496c89a82cb242124ae71e892b0a2a24fa71ec5110a32256a718d16921f20b2c8b34e23815a009c1f34dcd8cde1b92486c6d311ff1c6423a48fb8e321b4a446c5d70d252206285841a90d3157c432c6ed0e59217e14e80ef0569215614e82b4862319c4188484da11a05447e747db81421f6a421c319064d048e09187f71c7520ee0e1882d8a8a157a40ec0771c6220740a8815321212076718807300ee3f4c0a7900c8fef1a9c34f895a82471fb405680a100f201cc00a8077004e193c17592e107ce1fdc7248321063a00343fd8123108620b40eb881d1076070c42f886504262134349850b109221541ee903b046648e2426c85b00ee17742eb884910d21134143923a907701dc426482d863a0c8403b888d1b99048e03c82eb1c920c74006832101420054970864f05aa048c28486931102223441686a31075223600a80271c7a177c0ee4881802a009c11581d7111a1a8c44088be913f0f742e6488180ee2202446c077116622060e0884d9c8a21341788f3a909b46bc88082cd233d20a62dd855e904b1794407c5450426173a091ce49033201cc00a8077004e01d40b4869104a6075c09188fb105203cc0e0906b213a0b348524123853a048c4538e551165048e14e80a1002a4b84412872f101e1af447f80f302452096a0082b301e60704412480f901e03cc351890c90830f7427f480f81420054970872f0d7a048a404c4db26751fee44686a3113d1fde17587ed109a1fdc3fd880901de2102404c01505d602849708808901b13b4730480980ea03bc4218855025e2024080811310a213b478d480980ea3bda3fdc01501424b843fd8e231cc220240808809101a02bc055880f0a4a133c288914c8fef213400a82eb01424b8416a87ed00ee01d444087fb0ffa1fdc15082b50e4e1ccc7118e5f1012398633793329cbf0a8472f4e23901a02bc05584ed101214944078887820214447864881802a028497088810156028445981a31cb9220671182eb05aa21d4420829f056a1cbc37b888103362232440c157025e221a426c2eb05aa201473388750ff62104440829f056a1cbc35e8e611119201640280f101de2132402c7f701e6201272fc66b0202397c1684e67802a02b401383e701424b843f680ab1dc23b6416683191dcd048e0918ee7059a3b82732d0671f9605448344e5fa0de0bc483347d58cd61f52711c0ab0142068c72f8e229cc7) (ReplayFast.packedGroup 6 0xc24b3c30306311ac60da86b09237038c9ae45fb8bf6261c0e289988bf707040e189b08bf317e405d85fa9233150c6e185eb1b75240e12f80cb0c223742409c04901291b561dc83fd00720314212832f10263a143aa93a70daa1dd41aa84db08a5204e1dc83fd0072031426684cf06aa2b3c2294769899a133c26a8ce681ff0cbc21283fd0072239c22186c701fe4e9c1c545c380ce0194054801b074102c6285816a8027015c02a80131e123a54009c01301621da2081c15b012d02c602a925a8147118423a401381460eac7518e990ed2487405889031d26004c48c810309020eac8b0805900aa3d5c2be89690b86259c761869282070eac009891901ba01542bb8813251a3cac7db842b0666016402a8f5709f2123418e83911f261d640be82cd2602040a409c3ab22c2004c24089030d25004e48191610046004c1bf837b2276204c2a48e8f247219f427b490380aa46bc6cb481380b201547499033120603c440949198cfa13b42498495123624642e08e929237016402a8e8f12363efc819c57d1ead23b618d861e8163043c90e40a3a43a043c3b483b507563a8c74c903311da458405880a300aa008c00991af03464b641bd837d09021a4c2ef80991dad4b668d7916100aa142c34984131dad40ce3b48ea31d3240cc24083ab22c2008c009802111da46bc190869325b20df42f083a9076a016402a92c8a5b30ed402c80550ad64b267ae8f7d03ea3d1a946c0b5004610241f65033804602d403d83f32065459e2038692a0670eac011801306f602c405190330a16068c47650338046004c1bd913b0835374e0eb8572802300446e9500780d601c48194f7382aa053c8034ea3a2ce1da274cc0551d463e123b4c05500b6015c782921d1f063a643b4928c9d9f0554767401180de06ac0084ecf8182020a3b4c05b00aa015c78280dd1f5a015402d80571e0a0c747c7817d00b23d4c1908f7304ba0b3496480cb25b24ea43b4806b1e2e056c76752d980aa016c05a80b1084e14a47d852c98162028c0d152c38a122fc2005c03d00154afe99992b78c7a121274cc05500b63a647c1529f8ada4a5632384889fe31f9c33d4e99891a015402d83ab1fe23ebc27c82eb1d314a360878f28a51713ec27c850708ca122292dd0f91f4e0eb47df523980b60164338859ca1f30ed487c5233a59a142c244523184660212913c5d71cbd487690e80551dd9487690e805508af0ed477941eb83d6115a90ec05b00aa3baa908c7830e620aea8d7c0b500460fcc8cfc31d0019459e02d805522cd45a64328562a2cf4c347e1805b00aa4c341d98fbea2c7447c7d751618046004c329865106fd4566a118d9ca27f003c6d44ed39f6e0fec769513b8046004c1bf85dd06f544de32891358bba4b2a88fcfa307623f0a88ec94f22031a7c4ab50f987623e8284ac5490add4246323863b097d41be32a92ca9e7b1a8c4c04f3b8e520aea2cfc59f0c76166a797c50717e13c4620886929def11942838c0c9db71784049841e9d87008c00985d90bae0df2760c5291b5d3ae67588edd1d7e054476d4eb19d623b0c0a98f109d6305540a78ec09d5b079c8874ea380b601547c183b51f153a5602d805700aa3c3c1da8f0491db016c02a8f31076a3ca2469c5b507123eca447c72b056521f62eb856c907b0a4c19544939e7602d4058849309de20f42928eb0907b3cec24984ef09e2234c175867d107a07f40fc801300b60154010887d11da3b8c7758edf063615f40ee8ee71d1e0b3444748ed90fa02d4058810f11da14ac75c48ed816a02c402a83210a563cba43ec0b50162015c02a85251e1920f602b80551e1e20f402c80551eb920f6009805500423a8c02a8ef7107a040443e48d38dca19b474a906f1d62015c02a8f891e1a3f1c1658eac89273cec24988d320ce424402b8e9900aa0ed478780591eba19f4009802111da3a8e74781dd1e8e07d47798f7d021e0c8479848ed80aa3a641da80591eba250c41e8447089e23b40f38389110613b443ecea310f923b602b80551e1e01647ae8967111e23b42ec82cd0c3e0c6c7cc4e998cfa016c02c8055002600847a98fb30b8e16d40fc81fd1e7a3dcc0ee8e991d1e259a848c49300aa1b9474a906f210b0ed47e3506f80b601547d8506785d62356372863f0581234e79d805b00b2015c43b906f11a60bac372866d1d2a235488c913f0afa4542469cf3b10ee419c02b906f016a02c402c88d30a4a4462841c5df0d25234e422805700aa004c01081e711aa19b474788d303ba071477d5067a0de016402b866f09da1b9446182eb108a03cc833906ca0df016402a8101118e19bc27686e511860bac42280f31dc2419e4228055002600840f388d51d1e234c0ee81c51dbd4046079847a9e77404402a8f3b1f81404602d8055266619bc1ea8ff09ee319bc7b848618f4a0aca41ec83d03ce2182806c1f51ef1401643a8dc2a0033bfc0898ee29e773a54999449389263a5479d4ff5853a07142a18dc30cd24e0a7f8cff1122613944634ff1899e134c4684f7180b6015c23284be9d2b02d4058866f0a55124e74a84931ee1250e44481e71285124e02d805700aa3f0478684931f613dee2ff859e9ee3015c74a805b09763aa279dce9526653bde48d81e711053af677c81191e493ace08a8ed89d4f043c7804e959d4e3a547594813a596))))) (q (q (q (ReplayFast.packedGroup 6 0x31d2801c5e90bda356a7bac5130a2a3322495c46112553dc629b81ea9ed300c41558f3f88da1932742d30d1d093b3e2308ecf13ad3b6e90884789d9f4ce423a4e958a32343a72dd2e107a51e7e29f93370f3d389631786929c3b0a4c30f4e158876186a709c6a30d4e30da490c26f12413826534933d27f5381e4b185d58a8e17b42ea4ded8ebe1ef42e94c7b835e15ca639cc7318f52e2e1b4841e950f1cc415a4a158e6221524bfc37503a615ca4bac36707a525ce14e89638ebe1ef24b0cc250d3e308a4afcd570d42354a4a5cd650d4235824a3c29104ad2506908847a926f1a8c590492f8cde13ca490c27b0c3124660da82770451131e26b84d9098e314a483c1af03b92416673869f19d123d634f8a2491e31a7c5a448eba132439429b90e88003097c000476382f21d8a070c17901c123762d1891891b3034c03348bb869a389200fc17d003d218e32e8e94907300dc91847c9818a1f2241ac45f1cb520ce2ec861e8edf09943b7476d81921db20dbc1b703dd20ae01a8ece9047142c76d481b830a042238dc5a31b851c5613f8dec8c1b038c49745a180da01c470a8cb11c2601bc70481471c0e507c70e86410c7216822cdc689029200b49c480b907e60634006424585460bf211cc4ed1ee108de2ed85d9046e02a438d42378bb20fba010c237103601b4038806b00de008411c82450b36417481d90030c1a1c5441a88eb0e7e247c45d82fb20ae1a644bf471580d601bc038903b1046177c1218961204a28cc3e0870f080a156c82f460d848a166c03580710bb6175c40d860d03b24092306c5d70bb61c522cdc245103608dc41183f50d2201b4038806b00de18342cd883511d61e4c415893719620fc428289d720720cdc1a18463120e40f481b848312420eb427588dc905f0cdc244482b87de02ec111802f07e1166e2cd824500d601bc40d82370c1a175c0ec87152039166e40d82370c1a09142cd827b04de18722cdc6b10bae208c1fa806b044600bc0d781bd07da10ec21b8715204640bc80d85810b362512122c81b046e008441788631066033c0688239048a01c4035806f0bae20e4922924322fa14dc4158a87128120e605386b1044606bc47a48338472091441183f50d2201b40388e1b106620d44758793126e14144eb845d0912241a419c8230bae0fd404c804700821c540388f3e848b208c348868f0d1601c4035806f0bbe176c126824512c246cc51987c10e1e10142ad9246905f206c11b882307ea20bc05483ee905f208c1fa860d0e3723c404c4715838a0704417460d8472208c2ed894b00e201ac2ed85df12c228cc3e0870f080614d441c423990461a44038806b00de25cc41985d712be071c11c87150e364cdc3878405068e0d4c1a6890511b2251c4b1848308ca18324b1c4f10d4e25d248fc06d00de29a2478c01b07e1008611b881b00da01c4035806f0a1e00844b988330bae257c0e382390e2a4cdc28189348043206c11b88f1004201bc038806b2076208c287883907ea247c0668f68923f01ac0378071207602640208f68804323c411b850f107201c403586b10042029c11181af11ea034482f900703f2409247ac07100d6258c06688f48043206c11b850f10721ac447888630bae247c01081d914290086036806b00e2400c0c786b1200e1854137905f20c2088c2bd8021037a2514a32843d0b352856035807112c7409480381f52089247e358882307ea026400c8041008e088c13788f580e23d5479f81f51ee923c640d882307ea23be21c83ee8b4316042d0894491d701ac03783db038208e2433c43d094a2652431c94b0d4625fa41cc06d00e2177c2ed896114661f043a28503126d20ce4b985db10651836038891f257624d211bc81b046e1aa44a3460b838e08e211bc823046e01c4037860b14662e2c3064613835a0f9a306c8390bbe258a305c8230f821c3c50a82370c161f043878a150f7a1d3c4a085451051182e2ef882a846f01c4035806f0c1617443e187c10e3a1c3c30982368c1701ac037860b0c1a08da305c07100d61c6c387860b0805208e038806f10c6177c2eb85dd11de23c44118867171623d2433c06b00de1f0c38e8287046d218e43188eb0bb22584354894090c701ac037886310ce4b642ec8973106a2a1e51981c7150e1f0a96cc86700d601bc41181c711de08e45f68a3290cf176c2f088f090c7218c96c85e110ce23ba431c06b00de071c11c87170e2a1cac3758a3310c618a42a182b3128a1a9416a8e3d12e9218e037806b038e08e44318716a5b320cc433ca330a8a1ef4431c74f105121660798e6290530714414481b90362162309c6130805206e40d86a910cd211e27584829037218c2eb885d14661f04387807100d6176442384050bb6206c03787c30e3a4b642ad8238a5b3176c40d85d710ba218c51987bd0e9e20ea946c48324b718f49994e338b5238ca90ec271286546be2d481c322c3082c6e187a90e0d457e015801703b944ee0d681eea06719242ce4f7385460bfa761c27b0bf93a8e22093f283d306ac0f44e9986a637d274ac4cb08be126a70fcf731c3e457a08fc11f1db13a4e6398c790bce31fa639c5eb0bd231ca747c5c50b5e31da742cfbf260a3f0a6e8cf311b773c3c0878ef2959f171c2e28c6e933331e41a68cbc88870314214844292d319343c685518aa2) (ReplayFast.packedGroup 6 0x87e1498e15043e0fba55ac04b06fd2a063b583fe91f70d4c607421f881a087c4594531a84e50a4a1388fb156a14c43519413168603d45408d33177e071c230829d05721cb439786ed0e3238cc23b93c91ab114c61ec8d491aea2d6423080f5270e1c9c39793370e3213fc23b85311ac92ad647d8ab50d3e4ce255ac8fb17352a061ec8ab5157e415c57c8aa9150213bc98248fba84e50a4a1393f7284623ec35180f519620f649ed86d103b238b42a281c71cea118430b85e50b9a1ef43e0872b0efa1d1415c93fd08ee13fc854829d0cde123c5d14e759762185c14e8e749c5b34bc23081c117760a749ef82b90c621cbc2628e2c8da31a8c5588a5b1576118414e86650a8a1b443af87030f224bc42e653db8d4603d49de93791a6e15140e3846128160d1c1a88c670c2e17942e687bd0efa4f6c23b48fba84e4fdca1180f507b250b447d942f0a8a071c30b85e5087617341f987bd005e006c39581df057242c4856829d0a6a2f12a17c3d91aae34fc5e7905708c20a7468f9305098a0b5c72748fb87b22ae45628acb14ce118482b8545053a2abc98284c505ae11dc31188faa85b32c49de9379038e502c1a38351190a185c30f83d308760a5c1f9801b25c150ae5338101155d4fdea11942727ee50a66e993b107e5509e0a6840d07de10ec5355423829a23c4a0d840d0c2e1a241ec85e508760fcc1a183451ba64da42a285cd0f7a1f043be87452636193ca1186a315ca2cc4332846109fe1d7c28c829b164a19bc3265423967a2d2423084ff0a6250760788476a8374ec41f74b35a75a2cd44958b40a833041c26154178422276aa0ac4df1cdd504e3518d509c9b393423d53df97764f7c6a7540f8d4e355a9efc29d27be4eb250ac2d5142a1e0aa05c0f526a637d29a3d3470f5d30c62a281c70b9a30c45f64b6f8aea15bc1ba8b6e9187004c4615409853a0acaa01c86505752f265e4861ea5b74b6c30f53ff8c921d8298ec8f526392fb62a28df5068e107c30b861f00f6179414285cd17da08ea9fed3cb05754fe67268858a7ef03d41ec869f0d4e355c2a28ac5038e185c2f285cd0f7a1cac3a782bb0cee157a9f9c7830dce04aa9f8c1010f061b9c09253eb8462276a9f3cb490bda2d0273ac2b90bca39d439653e5838e295a9efc7bd0e560ae29edc4c5079d4f5e14285e50c354f3639582b327970b5437253c9898a18c29e3d34d0b994f1643a8e98a7830a7416d82b29cfb0d0c73e53bf85ae25029decadb0d462b0a9ddd0950b3e10d430e538b837e425280eccc7196e32bc9c581c70e5a1cbc37687191bea37041a88c9b203a31129dcc64f1ce14ede54886a315114ec621d86169ba700bc00d8dd2a75b151c2f685cca75701fc20248f18d4e23c29d2ccf90d46338a9cecc8d0d4632229ccca9f0d462a5250fc6a3143d286e51586a314354e5e4dc86a3135d23d635388f4a72732a43518cc0a70f2b549c38bdaa71b1cc415c538b95222e449c3c1c7270b0a7415c5381995a1a8c663537b887602f29bccd7b0d4635523fac7f516b14dd652886a314914db658886a316154da65a886a3167d4d9e0e38e98924324841114dd3868a0cdc6e9535b808e025a9aac2cf0f1221529a9c7af0f621cc438c82b90c5611e29a6c5e50c2d4d1e38c847a920b241499fc6a30d4e33fa99ed3251b164ce63518d62a64b1a9c34f8d64a63b28ec3518a22a6372d7c3518b46a61f07146e148bb888e22ea986c44707fd4c261a99314a5bf19c42cb5247879e01141ea440d843e103261ac12d0a051036344829304a2094c70a840d049a0fcc31b802d06062db617e818d028929a6a0082b5053a2db24f7c5151a05208e283837309111f0e3de874f0c49087e10f850b01261f0c05ad24325de02d23e1c50b0d121a4c32788232045087e96f8407043e4b7c10883d925fe252c92389ef12be276c3e18743186a1a846128d3914d2289261acc21144234d4534c12f14d127be35186a91472352c61a8d79025e27bc4ed52dfa5be087e10f8e1d080d339667286a10d3e33ea672ccfd0d4a33fa203c4070d421a8c672440799fa1aa4674421f843e087434482111c3a4bfc20390238ba2360e45f86a10d3e359a45fc5d11ad21a946b545d18d461aa43538d8c880f252c8228cb107b21edc2038d83117e1a8469a8a2108c203d42e88477098a4c1468984c9079e319245fc3d9196241144a58d83144a03d445f87bd0e562f1416b8854917f35a445f90231abd4c163378cb1097212ec235846d07e64c0605c81069b071a8c3548a391a9603d4404877f0e06174c2a390231b05252e4a58d898d461aa46c452ff96ba4bf65a292f98d422d225aec6a30d522d722e8c77f0ef21c0c99b85d125e31a5427f52ef805600b411480bb07e5490e05b80b924854bae00d81dc816b4d440b44023804602d2411c82314d54b9609689d6904710ec1f98337104502d605a83f29c0f151c3308e06a5bf507430b52dd88f24b6638c87aea48f06f411480bb07e649161a283370ad927be4f787c0837b06f40d7856ea48708a401783f2a4630d9c72f517d8316038c0a250618fc2417e394877b056a18ac23b5057a5764ce46e05045887617fa81ec54920352be626b8af9125540e63f5892aa06f352467c8bdb1a4e40be2888e8aa0470f9c2cf501d8cde13bc25c501b8cda165a803c5e90bda)) (q (ReplayFast.packedGroup 6 0x2412a16d3fd0ec215ba715c4611c5550a6657834b18d14dd62a6854b26e9509e65884b8a847142c2ee809106ea107aa0dc4db09be319aa09cce909c63132a05c4e719d14ffe1438234a7fb19242a68c0ea7d7070454a53c79a6e11846734845802621128cdc1bd278d1346954919b0a6e4ac2264d2a105f9131e26484c709ce1da466944c989a24fac26453f78a2a3a2a9e3d3c726e913466658ce709a231229f5c4cb09ba31429f3c075004e303a264cc67099234529efc6590cbe196c5ea53db85460bac16053c9a7922cf42888b2ea79314542898b22a78f02cc11153a5813205aa9c3c2ff060201dc9504ba980ea01dc1804b8597522e141ee8ba0a6eb4a840189339827e303a996c4d509d23142951c0a90a494a8615482ab00614a3603a807302d1490605d80a9053125ce65883ef2602130a4b1c3dd228d253616c8bbe9293151c4b1488d8cba197c5d146b385fa1acc32646c38ca222321a1c5090ca21a241a186c31292223445f494986861b0c28486510d121a84351869f0d26175c6b346c38d86148a24bc6510d120aa42a6864c86870d0c28486510d12475c34985d71296125c45f894d06d625243548d4b198a320c36183dd088e34ac28892a092930dac4a4494d917e1424920894d12921aa46a58cc51a56320c1ee8511265925266578d3907ba25224a6c4f1251925266b48caf18d2112495144978ca21a2428486930bae475c35086a30d3e34d46b38cab07ba2f04332894906d61b0c6328d130a32118c95292a109fe0ed41df849692932f044a689490a12490468985190202451c086810b016e029405c802b055625ca986ccc7190a0f7498652a38b8e4a8a62cc44d088e3162996c44725414c6e0d08326a60b175c3db52f18c7a11fc99952e583820aca93ec56d27fe15d2920c46509da120a918c59d0b32477e21f83a0868714248eb8342a3b7177491851d78ca2177471651d3a6460acc8d3c7290f0d41663c88757264540760ec910a9cb70cdc1f84497892e391e3ab879082af066c0ab482f90ca370a011c02317360fbc21d882f1c871a4430b482f80462e6c1a1c3f1068620ba4f7c51313dd374e138861898f734dc3518d4c986314642898d14981f0c0c17f827904452f2628484889737194c2ec85071ce10ede1df83bd076e49f25a9c5191a192d2e3a78997932e158259ad2c70cf52c360e08ac4960b19c43264b01a80637d24cbc34709111f0e43482ba8eb735ac9d68d5c862b10ec30e421f80961222011c21f274a1d6c3e185d9004632c403c83150c2e2f2421d83f3005e0d144cb43158bb2185c21d860307e600b418a475b8f8617643ad864f181e39c23e1c75b043e32c41ec83ef07e202ec054843b005e006c1a28337203607b45358e5b0a6a077c3e18b050d4633849d687bd0e9e2c02582ccef191a2a7c5cf8c4d19ea0d340e381e7234d2c0666f8e3315291f0e58c8b1b0f86169c57d4a6b8bae185a3e1cb2116322c1458d8afb275a0d343e147458e8a088a50fc5d707de0fc421d8a6b1ba50c5605b831504f60bf418086371c5a05124cbc61f052e1b3c4b9863f0b3925ce05e88ff844622ee18b82fc8eb7087c48246258c4a23fc3d745358bb6185a298c15f04a9103631f86e4846f1bf43818e9927d6101210fc21f0bb617641f780bb07e200bc00d85d703be0cdc1a2843b015232c41ec840d203608dc298853528264e4c3518353157e35640f681c7234e477c2c091d28dbb1b743ad45359cb622ea298ce5b132d08de10f85d907e20d141f7843b1962103480d85db017600bc111801b0bae077c19b80a9046e0f6429885350d4625cc72d86d1038e287c1a991df0d2a476a50fcca7187a17b41a891de92e71a8c6978d4f08c2151c33093ad12e62eea29acb350f4e1a8c9b4937526da4f9c1a98e99248208c482c45318bb20fc41a283ef087632c480d86730bb602ec017801b0bae077c19b834301520f642988a1f1cb607b461881c716020d4c8e991db23ae477c8d385350b02357a580c0f32039287e079942e8a63396c5cd440da67a087c2ed85d90bae103457c869f0d464de49c093bd1a6e2f0c2a28353038e118414e86650a61286e14e8b88881b0fc4017801b03be0cdc57c840d143635ac6638adb06a6071c8ed853523ad286e2a286a7158a34e46578bc5038e11841a9829d0cbe14c69c18df4881b503c6bd421f843e103432785311602286c50f4b018c9e28d450dce2d283522ee5a58b43161a2d4c45d8b00932f35d46b28cc11afe22ec63f47c181e611da3a2c54d18f5103699e821f843e193c29883d9283638b420694291436151472186170bca17343de87c10e561df43a28e470d46265c0e389c320730a7473ac2d70565391e5128a191c8e4aec0f08a0e9c8f289450c89ed08c2135c1a884749c8726bc4dc89ad20724f1a716c689259530c65628a8515a222ec5484c0f8a16103259ad3370dd62cd25cdcb4916a22c445ab88bb1605087e2988b9b0ca2087c6e983f11ce2142c98e4b9b8a62087c98e941b0a162e6a5f6cc850d46319a5cdc6890d26506c57c83d9181e179430d81d917da4ef49bc81c71c8e2e6c7214bed851e1a24349807907b21a7c3538d571a722b140e382e517da38e43d3831b266e4b949964c0f981e4ef46189378981f1a7c3538d5718622b125cdc5350d2a35aa57cc8f12635) (q (ReplayFast.packedGroup 6 0x1a7c656875b18cd1ece657875b18d1125e69c869f18f50c0691c9022816711d48eb834301664f6c180840719c632245ca8cd719d22c5c24b83dd053a33849d693eb0f7a0b5c4474301a7b60c0409e813f025a02cc23a91d70686041c54385d7143e0ce48c980f305c61ecc9c98abf18c60d2c26f94628f670b8c0798e8b08c21ecc3378fcb098a11dc3bc8783266e1cc4a1b8a1b05691ece7458523285a13cc3d99079192204045c44e8b9d1632728c9cafd26da2cc45a1834b28dd2a1e97f894b28d649f423080f30f221df454343018686475c23a80b323265114203946b08c24bfc07982e306021a449c5829b056a1cbc38c8a8788ee11e426f94290d423192180c4752326511497f834323ae02cc203946b08c20b8c0798301181e192c14d863f05562a1c15a81650e5e067c38c810708ee13147e5c4bd269e12fa543c63f053650b427984770d061e0c16a8a86816711d48eb83430ca20784059812d1bc2148c9ed93fd0bae39c450f815f1f96338c6448b9519ae332c674907787ba41da7e5ca1f03c2148c7e5947729024db46488b89258a32baa40c3dd0f660b5434386e5098a18ec767834710f951de6b28b43177e3444962c0f30202146483d47b388c20f7496287910f6650e65a48ae5164a41de0808519228d3f2e64e8b31156234045d88101099a03cc16c81c120ee3f2c1fd8940a7fb4bfc4a5840724fa1e443be87b310b20b645d1527da8d650e4a1b86a119551ece079872b0efa0ad442c829d174502ce9fe919301661a4493e856f06de1eca059d1930602303c059840c86030064a1d40b3a7fa303c1558165063a0c0403b8223016622bc2b887b328e3011c0b4546b9a72514e3508d34a3270a8c175946a9d172ec45988c5705b2137c745502f853a11847274e8b97622cc462b8e2b853a03cc1a58e4c88eb475c1a186510d4611d42658e2b080e4e6466e8c8d19f22c842eb8e71143e51141ee812d02ba2e7c14e82d703820acc393933728a6140c0f08539189a125c8c985b519e938ae23a91d709961a8c1a18e8b205e511424b8e2b0cde1b9499982d5098a51c4a3e948128ee2f6aa40ce55053a2e44a3fd441170151f6351936d16b2510458154719572317459e94711945516e07989409c5704b4351945b0d4638aaa2dcc5d167a2ee46a48ca31a16351426b945aa05f1aa43518cc51a963624a208c829d171a8c8eb865103c240bc2eb8e71288a04b40ae8de11d1638aea3e87911c56514c81b547d88c21a8c3be875720d251ec42c8baea8f70a7416c8e54a0d32cbc57793c926453a2e3518b3d1772342c0798e8b020214e4834502f8d521a8c5ae8d2b1a9640bc5ee547984fe000aa3bc29d1ca951d60798e4ca8e715b402581d6a8e303cc1a5946383822502359c6890d6511d6351834308ea101c48289090f96518a23ac6a90d4e1a8c8eb93db2702363463d89810f9611d2443c45f110d311e27284cf188d50b626f84cd18a14dd62728c4aa473175ca1640e781ce042a574ce4725751f2e15193e728d24dd42eb87cb10fa15bc09f8ae88eb70f741a594371d9e1e4c26e84c70e0648e43ad546b8ec20afa91cc5490ca219c491c864d08d651aaa37c3dd09be3b3aa35c37b259e15c2a34c1d50585518e175892f8dca24bc34354618f221df405144978bae19b491384972129517e14e81c11ce9516e14e845f0cd6151c1a5890ca8b350ec0248168a8af118c2889322a0af03cc82b5455915e15b2a29c827193650dc66a53f981e64fe2a22d3fd0bae49f4a22856ea897179c6af5443835a1672a1cccaf286e34e2a1ac43907d94e2e18182ff04f250d2265c4cb15f14c362a4944c8997132c8cdcc7b12a71a7c29dc6a71a71132e8eb930d099614ea4a4c0f310111f2e2eb942d24fa0aa415588ae8a770d0c482933d270211841ee89490d4617444c089850bae2f7c14e8953068e0dbc1ae919b25420c0c09694391d9e1e4c29d87ca92a7175c91394530cd236124a4d33d27020f741a1890508c2254c4a78d6b0d42359c2eb8bc3053a19944a49453212a0dbc1ae81bf23364a84181812d287a0b5c447879089971a9c34f834323ae4c34482933d117e255c4ad8ac5195e11842eb83dd178a0a7432f82db28a60d1c1b7835d2886512c950919b099615042a382fd1a2e15bc6af93610ce24e2aa29d27d0ada04b42a09331258951460d78e02a89f15242b8544d87324b7aa23c5d7212950be2eb8574a7170e642ce530d95f2475ca17938b0d4e31eca23847588c21a8c353933d190a135c1a5930d287e11d2a23c6a727014e2ea1791d706864e2c5e193c71a6e358c14e9446a8971ab43af87270ece1ef415984050462174aa23ccad07ba319c1a58d6b0cca1a846b385d7288e131c4a49227212a19c424bc04b0672125c0eb49499aba25243ad54478bae0f7423a8ecf0efe04b4381875b244e4254a22c04b0f654e2e34f938b1a71510e0518ecf0efe1e0c09686fd0e624ff420282b300f606fc0b486910add4e2e230869f267a2f146349429117e0a7432f82db09ba028c2eb87790f061ab4398854705664e2c6af544188c20f7426b834b088e11d41ff943f8dfa1dfa715ce2b13ae2c441ee8b58a87b32b49e38d37258a358aa1dc16502d2033c04c54399c56275c66383dd1b1550de23092c4a86b1d141119431803200bc1bd542f8686) (ReplayFast.packedGroup 6 0x331a486c46b0a9e2c12430c353268e3a623f7c62512091f2e1878452846f1e443c9874f046d1e9615187610585155e14e82db0d5a24342ab87df0566156c33d475b853a0b6c43046c18bb238b2280c66b0a0118963ad880d0eb602cca1b86250d124da43608bbb12be337c14e82d727d6078462f87ef08c2393a3adc62501661a249ed94170a461d6c6a88bbb1a1a355c4af8d2f27d6008c080851912c632923adc6890d461aa468f8bcf1aea34fc6bc81010a224fac011914707ba32da360c62501661a8c5e78cef27b64da4a3d8d3e8c4b189440693db0eb602cca0b85230d822afc6888b43177e34cc6b281c70202146480e46c18c4a148ca0b93db0a121d6c05986890a8a1e949f580230f96415c360845d08c62a8c68b8c91038e0f745a587bd0b9a1a54a4946c18d822e2452d8bc517460f740e3851929251b062a281c50d811f2e2a28ab117622cc40e3829d05b21b04159845d0e5a1bb4a258df48f4b4bfca3587a5038e1f2c23186c110eb2f143508bc08d830a7416c86c110c11f2e5408d168f4b2b143508ac08d8319943358d168c4b1d6c36094370f4a189455f8ce319522d0c5df894d1a66071c2308353053a03cc15986d19c9611e2312c0b30d8250dc3d2875b0c4a07841bc87ef0f9621d423086d112962e22368c3dd23aa071c3688ac492970a7461e82d91c9d21d66448a95172a071c16c829d10ea52323f7ce8b19ad18963f7840725fe118407986250d4232ac5608bc106a6071c16c8b008f4b1a24285927d12961a24285927d0d8250dc3ad85450fde101c97f846101e618943508ac11782071c332829d0f4a0ae2312cd690c4a078463447efa82a2ac2360c75b27b61b046718d1116862efc14e894d27f11b063ad8a8727b633f481b87ef1712296c5728ba3172a0f741a981c70a32118c3608df48fdf1d6c54393db206e33f429187ef004619942a2941720ae0a7483484610d5a1e9c3bc885915464d9c6485069991241dc665505796160f74a1c50378a8a2ac46808cd717622cc4a47866b08be4b1267ecd171aca34e45a48ce908c633f23f7d2fd1296101ca35854508c233f43508cab1a262f041ee87ee99fb151468b8ac5178a32bc33581c7053a4e0c74c4b5988c61406080850095ab52246b24a878eb61a24285927d1296101c2a2946b08c24f6c97f8ad50f061c643988b590d422b045438bc096b3345c5e2866b053a1b4a56ad2ff080e520c42c8a818d42344a3adc75b101a1d6c9ed85090d461a2454093eb16b233f481b905715aa2f6c69381c7053a0b64288846323a5415e351905717222ebc5c083dd2921415e2a286a3053a415c95b82d920d14ade14e85450d460f74223834d26620ffca37876aa0d30a7454894851935415e3518c452946315281bd34b09e24ada6c4c1c727f933f66518d0b1772352455c866b053a0b642a281c705661cb439386ed0d5a37d422e8347069a120c646c4f118b92d665ac906916792a0635486a325fe36246958bdd1a961514335851108c60a743cc475b8d461a2481b866f286e33f49f581e120ae1d6c540947b172251fc5ed4a818d462e7c9cc8cf9191a313414e81c707ba111c1a693cd15011d6e5dc8ab919ba1d6c62e50578d462c84a3e8b3c99fb1aa435192ff19fa2f74a3d8d4aa06f1a249ed949b27d61a8ca50903720d252945c88baf173e0f7482b5037a06e2d62a52c6a329421514834829d28f61a8c66a8c8d29470f7499854a1967a342c5dc949f99ba527614e82d927f1526e35486a325fe36246958cfd17ba0a742a2866b08be1ab43bc8e86a9334b6474c4e4f81e6137c72751d588c20d4c1ee8df50f4e4cdc27f850f00464752a46ce99291947561a983dd03b24752a4bc8651be91fbe28c87ee9c8f0d4ca4b45019c8e1402a4bc3511879525696c8df4a92707648f25491888e0d3495d8a6f94de0ffa998c66b08c64cc2360c6c10f4d469e15a91a709311f2e2a28b0b162e2d245728afd06a6118433284df121a0a6c3e5548f96624d9c64e548d9bea0d34624541583c22cc45d88c5719ae071c16c80f32829522e1cc859e8c4b16e41a884df0c491fbea3187eea8970d1ca2584f10905522669c8caf0f9633a299cc02b26715216231866b038e2182a41cce91a2e21645a4544b993a0d3462b542580f25092801d003289635a2a40c29d05b203cc15a5477820244b2a37caaf175e071c14e93cd0c7a2d2aa31c29d0cd61d7a734c5bb1cd151162dd829d01e65112447c5c1111e245a386c70d0f5d511626d8e68a86f19bc17586e4a82f3784085802b0556303a998d33125751e663cc9322a0d32cbc588846307ba2ba483453fd838a29429f5c50b24f94f9e1a88c8ca71706fc161534f89b61f2a962c29d2705341e28985151a0d49f62ec87b68e3b1c743d8523985ba2b7a8ebc1e7235d464e0f39228a31f034c0b551458e521b8a88ec5470cd2179c2c2c1e70b09391e72384988fd71fac2e65059805e11ba2d3c5a71b852a1e16c81c72811286e27686308eb7135c1a880f305b21d6a447c7af0e1a0f123e5c3dd06a6028c767877f025a1c0ca0b83028f671e341be475b838e2502265c4630a22416441344758c3e01f41e94301860243821a1d2d90ac50c068a2810f231d02ce344834323ae11d405984cb267a0a8c9f39469060204b409f8d83223a1f2c24b89050f66)))) (q (q (ReplayFast.packedGroup 6 0xc7c30f4ddf9bbe367403780470c0a365c41e832b03ae026401781ad253a0fd46cd913f1b2a014413183f325ee05bc6d5946d08423dc2998c6510bae14243498643001a303450f51d38cf239ec8e952a38a1205928e9c509254519e62eb91d305aa4cc433c850b02c220f4195934181a2386c2ba53398ca21a4c320856ea663474c16a80470cf2142c0b08cab907a373c19546798ca2175c34991d31cf613ec6d68cab0cf236c28e9c5d723a64adc285942f00924cb61bd854b0add46ae2eb91ab1c354c86149825125fb0c9c962c2790451136626c869f19554ade2eb8e7b0ca21a4c3208da11b3215cc615800d06360c746cf92b702c945669b79158a56f30ac006936b253a4c4c049822722b1474e0238e7b0bae474c95b850b06f600bc70e81d6a56f30ac2eb86510d263684476800ca3a7489c73d85d72546142c70e85d723a54a8e2eb86510d260bb46d0529d805e00ac9a8936b017247561f9800ca3a7011c04c91ab81a237e28a3c0a5254541de1408602a0d310f41d1413b827605940c280ec9d333a6456d50579c2a0fba81bce6b0581407619a8e6a92af255c79c4f7589ce4cb27b7c1c104113ad60e093fa9d33362c1098c369d1f4a7484292ac893f127c25392fa9d1715bc32482be9ceb15bc737c649058539ae15282a70061393e1b18ca89bf31ae430d4df5895e128c3264aed95da32aa4abc9571edd360e95a927b0d364ac26a8c6030c39344675a8f5a9a1309fc0f64cfd8a2a342261acf75186932aea0d937519cd32a660b82c3054a00c2652cd6518eb32bc1ee8d3892af07d47a7493d92ae24f42888922988f04ec0b144d9988e1364a09488181262202623cc8519fe135c6b544d989ba13646344c359996146466b4bd989b6311a5e7cdf9040e07fc7a6462d8cb218b259dcb3b1edd2eb67478c750b6632025acc29f053a2daa5a5c30b127d2d0e0f38d5c967707f47a74b35889e316461d4b2d89be3172576c4e109d229ea55bca59048925ce8b482b28d7719ac23183dd0a321aec45f47e5897e1f9425c494d866a0e924a5c43b284922fe28c88be922f1f8433d48bf88c64c82312c3530c49223e0798e6e911b1a845814847990a209e3508c808fdf5254051475b85aa0afa316c6630cca2eb2280c4630a0118961a88c428a070d442e08916846f142424240b3846e02cc28186251aaa1a7c6ab45d185ca0b845734557835e4d02281c6a7046e18940599378846f189499e8503046e14242a285d10aae0a6c32586250c5a1a7c6c18ac5178a2e6c0e382db195e1a541a3834d090631a4275875a8d2b525c1594503846e14242a285d10aae0a8c325862515862d1c0e38b4b0ed61e443de8d6b1b062e6c6568d3707ba173434a8503091204b41a3894d02d108de31682370ba2155c31b829b0c4a1a7c48288bf158a2f1436081c705b64f14657462d8aae0a8c3128af88ba31744316479991de25ca2e8c6a70ba208dc2ab82a30c4a223a2e8c5450aae0a6c31285d114ca2ab455b866b0f311746312855705360a8c2a282370c961fbc28481c716961e443518c7b0ba234b495d8b9b07ba4e023f7caed165a19ac59d87998a22118c3cc45578aae18b6312933c8aaf155c28487ef0c5a18942a288270d3e22342328d83158a0b9c5cd81c7195e2f1414e82b30e5a1bb46fa8e6b068e211c634488d904e1a7c3168ac50fde071c41385450c5a18943adc88d0d3e345c24b8bc508c61d6a413c5450aae14243f7862d0c4a2b0c69b81c7129611946b58d83173632b41ee8b3505c6209a59ac7910f7a174c2e682110d2a30d4181494b8fde18b43128ac3038e34dc2a28d1508c62f0c335829d12952c06338864d0aa3153c2a84ad58bb20d9420a45578c4a4cf411b86250aae2a1e27089048aaf151411b87ef0c5a189434f8905092e11845e2865f0aad1fbe3f7869f0c5a359454387ef15aa1314284862d17e2135468b4ad58a8a1fbc3168b490c5a0b0416182d5037e2f1432f85bf166a157a543c7ef0c5a18946748b491b06195436084e115a92a061af84888fdf18b431280b31ac608dc5a38509058606fc3b0812d1a6e35ac6c18b9b178632b455f8c310fde2a1c5404abf88ca2fc424484eb1547012c1be8997805e076a3f7c6651a2a30c45ac462d8d4e1fbc31282370c5a223e35184650a12194c5ef8b5f1b162b6c14e82d90a8a071c159872d0ba21bb43608561198e0d1c1a6848309d63212413c74f0e560acc31489968c5b1a8c44786250fde4ce4316812d154604b469688270f222afc2658bd8957f118c2a2946317bd2a8e57684cb165918b63b082ff0606148c6968b5f1b162b6c5ef83170d6214442318545038e0a743358109235618b4885873105960aca543c4c5068e122a447c6a30c4a35323f7c7ef0d4e1a8c4474a819bea0f743d393370a05258e2758bf0911f0b0c3b0812d0a12195431280b315b635345ef84cb1a5a11945f88489098a13ac1a3804b190a076c447802f089e0df43608d8c8fdf1a9c11bc62501664de431287ef158608dc5a381c71ac615146b593c717860a74332894b929618b24a6c07b0809252e3988e748fdf18943518bdf0c4a31ec11b8af928f61fba3d2c399079d08de31287ef0caa4cf49de894b1b061b046568353092e0f743d2812d046e50f24a5c2a30c4a4cf432a87ef0d4617446a686c1269e) (q (ReplayFast.packedGroup 6 0x3652a0bc2eb0d0d115e77584571dd9504e00b94129d67064c086411b823606647598ea683bf012c018836303bd5056a15807f1722040464d5413805a0df29f4c02f005a0ab43c650ffa2060b1c87f4a1d808607740eb85df0ad909de4e181e7143906d60da827707cd4f1e086810b014a005c03153c5886e0cf403047d787661f5a36ec33728690e462bc83910dba17ba9d0c5db04a14e7e13f9432a73706440864ea581e63a929ccc0f510a94e0e211845483bf012c0ef454f8a9e0e742ce537fa7e611ea9a4c64b0c7e12f297ac507083d496695e8482a23311b425f5101a5ea509a83ac057270e038c0184f3d8b0215ec9324ea98306050a743c0cb290d37be30780cb04ce108c03686b69b8306e40f7494380c200bc0f7493d88560ccc1c54355865e0ebc239835492270b3492c490f90da5002484c85510db392c6e0486b838a1a522bfc8570d4e3aa442b857f10da21aa2bfc913121e215c02d805900ae24f4335829d05b2040400989430926145488084f11212117c0798e8720ea41b43bc86ad0a8215fc2ce896c927b215c79e88571106124a489c90f127a244c9998980927b1a8c42b490f90ae1a9c487486d89261454436490f928637bc2498857127a1454289890ea203231c46fc51511bd226e1b5887c9107220c28a889a85930b2416391189bdf19bc4a7c91312873cf442b49138d4e215a47ec10f1e61234614f86ac911313bc6f74857911244044a79349002623440f089130926016c02c80570202215c362934b12864dfc247911290af44044a79349002623440f089131112040402b805511fa13349bf86e505d6215c0798ed8a6ff4d24880894f00b2015c3368943221e19f488b534985ba222294ec5d717a30dac72f48dd8cc22372458c50f11612b562838ad492ff17844bf48398bba2f42061c0c310710e0e2ef838288331a2494e40ff809e03fa20bc4190d22105a9a1c04326854656148828b017946468ca83f923211bd623080f108ee1bd49a4537584ea383a96dd2db0c2d251e12b8255051608a2044c089128d4dbe0248162a6cf02dc05c85fea69f01cc03c841ca5bf0e7c2fa92dea66309fc30c532d8c7a18fc0765321819a026297ec54b06c615b2000c0c300014bde9968574a5df0c7c00645918b221932921c46108f1393e1bb8e4ea47b11a49a851bf87e200328dbc5f7045134de0c1935099fb30c467e8d36a06f15340e5428d84aa095c14682289e4b075481b492ba8c224aa11ac21304693a9e7928ea71dc93a266cf8e891b1d46ce1b184670911411e34d91c69e7f19c479f5025a04a46fc11791b2a07f1ae430e48ed80f223b2814c19505fd385670a923d208e08c48e14e159c2a08b4119903e9c2b40a411791b6981b367c00691591b31252e13782208b43084c1794225808a01920e5c5d70add031e06385d70c0a194411285091ce21a4c4a5822b0526057c550825303a6072c00681470452507c977806507b232c49218e15274209646d993511b3e368c9ee8529086616849f4867f0d6d252e32885d70a121a4c321816b0342067c0338d8f1296367c744800d181a415a744d37f1d1208bc6ce494b8bae0a3c18f800d1296185a3e4c0390f9146ae6ce8b0d835e089a112c225018e175c8d58b0d0526072c12992a3845209ec29a4b0d8bae187c58684fb044a0f840cf832109b24bdc16082a725454bde26c89a709f64a8a95bc2e3168d4a8e08391d3994a3e1a8e4c649036251ca8d5c5d71c3a02ca7e5c2a305813dce18e8f7305d9329677781111e152c3611280c70bae2c34652829303964bf41294ca589b2031c652822503aa01947e550e18d460b745e14fcb89f6058c7b8c60d0eb532ae0c69350994b08944d38b0d018e058c9a880a5031604e427d875a934f00ac4d34b0d844a02cc0e882ed10790976025856c844b031c2eb865102be0974738869302d6068427d80671b5a363c6cc8aed046608c46cf8d9d051e0892476c337006109762eb8e750a16031c47685d702be0bb450f85d7212a097465586a716922c3465282e523910976351869f1ac6308c5618b47278e32b46ae8d3704260a7c12e4cab99fe32ac6b548ed8bae031c0af80b28eb7381c777467983ce33820afc29304ad031e33c80c70bae194428486930c861914244946905860dc40e894210131031e0af86791cf6175c32880c7008e07443ad81a1033e058427d80990d2636b496686390c8a131c1608fcb063a0c84186800d005a38541f9475b83a2011c2eb86510eb61a4c6cb84fb1b5a19442eb8693023a36423adc50b0132029c05280d11085031e0af86790eb60584063475b8bae194434992b70c8a1d6a063c5d7212a19e473d86050a160b0c325863f0c920a9c0db857309f60124615837b23560cd411582930fca131c291810b1c0e438486e842b018d057e33c85d70ca20a8c738815f058223b47b94e079e16377e0878f2c8cf3175c32886791ce20584176883d016522c621688b09957362c6428cc72882353212ec3dd1c0d031e85e9099218e4384874805104ba05d406380710d6d19e632885d70cf2142434986411bbe2f4450f800d1cf63664655831d063e4e7a655c6510bae142434986410ae601245e88cab0ca2175c28486931cf600346cc831b1b3e4564990929d2545377e32885d70cf214243498e7b23a60b54998939b1bbe) (ReplayFast.packedGroup 6 0x4d847ec81730c1e032c13082890456109402993a7275e01bc3588fd28be315e41da82610c1e032c21287210e3e1c949d387470dbe379c1c785f11d0e116419683330a2a0fd47ef8f55a86a3f927a8cfe71e9b07e403e8fce9e9714f429791709e73241457c80f526393cde25584a10c993af675e8f2c9e674ef434f8f138d4e2b12521c0a525c12646521899101e6261a521c0ef01e2290a084c46302113c1e6f990d89d973b2c86f83fb1fc13b2e1fe83f71fbd3b26212853d07661162763c01b07453b1602583809d4f0fdc75085cb07cb1dcca3383e49d430fdc9c14e9f861e1152732c511177139267c58f4f03f23ce24fdcf33040a3d72164c2d5059224fa4d9c9fb01e626ca71dced71d9607f47634bcf979e2cec7c54e21831e4e2270fce9f1e612b6607980f1137125f68e481d892e32b9452d81c7177525ae0fc8f4892cf3c7c4b2c1f91e4113fe2308ad909fd25767718ef303fa3b82131d2c904c64b2410181f91e99046e753811b1dba044477c491d875a3e9a471c0d500d1235e1dd92929173035403348b5821e3c1244fc547113d225e2328b049123142494647118bba1c42402c46128391fde109807580f201cc03b807500fe40ec7ff83dd025e22e23f5ce1f1c4100763fb801c8e23141c1b8934e84f730443fd401d803a38ea084c3dd0fd613fa056c5d90c2d007605680af0052009400a8027003a1c440f08060803b02bc01480ad04f60e8400e80a1002a009c03a8e3d00c61d941758123270e13b418e831b1c92042440281d70b733b7c1018ee284f702b4057801d00f201cc014801500ee009c03a83991c7a1d9436282eb02460c0c9c389950c920c7418d841702c616e4084880503ae15c413d487b8cda4f2a215c231045e428213dc27b085521362f092ca909318fc3248596902b213483f4801a01245540a9908c82133044039801500ee009c127810903b90fa675a83e904691f6e2be8fb48723054c80540ada83e02b43ed807700ea1fec5d483030636200431f86e512d502b63ed80ac821301cc03b85df04a502b6a0f8f17021202bc05680ab00e601dc03a896720ee200431f8f6712d60e44372831d1c9207f440a8ecb1e26054479148119d922044762822d1d95204611782311e6d200605680af0c06009c0f68fab0afa0e423f6c63f206516e601280ab020e01cc03a887b11c6200442481011cc910ae039807502c601e485590d70ab620447ef427b80e637cc13d43059f9e156c7ed427b80f201cc20b8077215a43147f0827b21b104263ed810884c73a847994109a83e04240558025002a009c18283910afa25ac448842b12ca16e46089333020e0774131810103f23bea2dcc0ad01560c643f6442b815a02bc3014391815a02bc30180ad004e07b403c8f5500ee3d2c7af857912c9098e2be895d00f200a400a8077123a078427688d706fe0ec42dc8f651f3e3ea4131842b0666172c1c843058c7e02b401381ed015601dc03a8967060a1fb444b896512fa22e42be830b1ea11fb63f680ad004e07b405780770c063c1c7b18f4b0afa22444b8830b11693d2e7a585cb1ebd3d8e7b185cb1f353c1e056802703da01e47c88f071eaa42241668890a83f02b4055807700ea3c5ca0f863f12cd507e78b80ad015601dc03a941f0c92259aa0fc0ad004e0f9c2ce4f61a6960e0210ac053018a085279ad3a707193c5e5d487fa982301dc03a8c109d933b2479a82331ec104260848f170cda1b9433680ad00ee009c03a83e70b3a192418181228213520c0844f17815e02ac29480751e2e01e4a0f8938a90702bc05680270c0607b47d5cfb50af63d4a084c96b12ba02ac01285c111ae0784084891d1e0a04044484f6780ee3d9c03c8fab1f6a172c4bb903d12c92dbe2ee8b6ea8ff00bc01682aca8fb17742b652958bb61eda41cc50706e24a5441c547381a2025a38ec23b0e3a1582a37c07d06555186a308b18a8d72cfc0e18a48957707140e08abaa8c3070c5214ce78c9e408a4ffd3910e9926de51180f519cd18664ff80f3136d0d562fb8618807b00f41aa42f7853e084c17b45858cd21612a25d39f243a1862a20c18328b93dbe3e38f6ea87b1ba439348718ca621c2a1cc1c505ae0a7445347b980321ee2a1bc2a5057d50ae2ef856ea84f034c0d153b78a0e0dc4241537588824dd2814c18f20514c8602780531e09067629b819ca54f1a4412952598a124962948c041264129ce53981c5147d4a3e8ea8337001947ee18582a105e546ee2318840a34317742ba4ffd82aa053c7fe427b84620fec9db420184f608a20fdc201234207ec92581f5241546868d0820303f247da8d0d1bb03fa468a100c201040e08140ff91a0840307ec0fb820123f5255e5e7895683f747148d681fb2399488e283848aa42f0d342ae5099a11248849478581254d422684492170af2488a844c57d0af64a42418c8311fa1420600d80629c433f8c8448151213120c68408151211d17162e28830969f07040e18b4e94bb388457381c114b938860e281c3147935de1858e208b8b16cc2df85c51ad920c64188d770b5e35ba418c5a90b76360240ec5c11aed2046408883104622072090c2810bfd04560908117022a3e1a090cf0102423c2aa12cf43022e3beaa10c02906f9507e7d884fd1f550cee19d837ca16b09a413290b4a1ef05cc87b541b8b36))) (q (ReplayFast.packedGroup 6 0x118c32b82db0fbe2f140948b49053a1ab426a87e10ef619b41a380a319d2408c33684331aae0dac06344338a8a3592094cd3905b618fc3388d170c7a13543f0877b0b161fa435e87a9178a19b4317863902020b842198199025110ce2198d1709aa0b0c0df816b0a421d6c27a84f908822f241b583470ac6355a2c5c6910a1614246578ce9262a0d1c1a98e5f1aad10ce085810d1bc24e6c00b80a50276058c161850b116e0c9a16dc63d0ce2345c26a8bc50cda195c317863f0c720b6c5a4902302020b8433d8441120a13d421987790f0a218c1c285bf0b92355c63494470bae0f542acc07d0c3d05760cf815d021a4cb216dc5590f7a19c468b8bc50cda18bc31c829d05b6408c9fc8ce90a121a4c2ec85d70bb632bc6ab933d01662b1472b8c248ab319c468b8463178a1cac3f1858b1692518c5e282db053a19c468b866d0cae135433d9023056606fc2ac94471aad162e3be87e30ce2345c5e2866d0cae18bc31f86390c7a408c17084d50cf610cc67484419792142416186930ad60f8a219c0a3068e489c1f1c5bf1aad0e360e782c2866300c495e835f17910c162f080b283e31a24438411f8bc2220208ccca50232047a09bc40b1cb5001621380c507f213f409b86f30dde07c436483e3000a020a139c273247e08c48e24273846608bc8dc42598816386a103c2a30585081619a83a080133afc102857704b200241398fd480133f8412c82050aee081c7ee80091fd23f9c00e80551ec610941da871f04fe02f421d87251fbe1dd41998f3484b33f9c05380d51faa09647e882030c263f3a12ccfe70152029c00e8590840b3f9c00e82591fa2081405380a90b2108161038fdd1fce09647e8857d00123fa400e82051f9a01547b183050e3e3f5413a878d1fc202f47ef8425076a11041998fe5071a4b543b64305840e3f747f382591fa215f41398c311fa909ce1038fdd00123fa47f3801d040a3f3402a8f6304ea1e347f080bd1fbe3d9c21283b508820ccc7f2838d0a6e4e9c3ba84531be6099602292e084b300249cf8fe8840f081c12c86e11f9d096612c8fe700123fa43908fd5040e029c70c85f084b33f9c0048fe90e423f542c985f0840f00247f487211faa10fc7f3801d00aa3d8c05e827f0be100267f3801d00aa162c00485770af615e47e88fdd03e63f4c7f08f670852181c12c8fcf008606b470c8031014e0cb419a833d040e3f6c7ef83ab1d4d09663708fe7001215dc2bc8fdd1fc215ec7e881f31fa600741028fcd1ec6081c1d583c907963f6c7f1853d066210dca2482031fa9081e0318de51d8d00267f082071fba3f9c0048fd5117209647f182071fba3f9c0048fd5076a181c7b382051f9a0f347ed879d04e64e9c7f2877504ca165212cc305128a081c7ee8fe7076a181c7b3843300a600741028fcd1d921dd436f93a7071a0e3c199848d091e3f7c7f28fa90872096436c4305840e3f747f380091faa03541da86071ece10cc2f2801d040a3f347b1859f28920c1438e8fdb079a3f8c7648775274e0e341c78333091e3d347ef471d840e3f742f2859f060a3f9c00e8f6300123f5406a9449076a181c7b382051f9a1e7413993a71fca1dd421c85959d423f7a182cfe700121ed2103cfe7040e02a421b8fe11fbe16547ea871d072e14b40348fdb082e37cca278305077630fa38ec2071fce3f8430382051f9a10f47f285371ab6081c7f08595040a3f3421e8fe50a6e10dc9a685db0bae176455e8d4f194e35640e185451d961c722cac207050a02a405d8fe703fa080c7e88fcf1bce0e5c09c42079fce007402a858b1b6e36d47a88fd503fa080c1038fd11f9e3f5c02181ad00620cd419f8341143a0af42ca4f519fce00747b180d528923d447e8478d887609d43c64fa99f9a3d8c0ba93711fc93d9602180648f3b10941d6879c8e4b08147e6842508823f9439285371f55379e7ea81ed035a080c7e7458d81d203ac2c645f183fa3f422cac58d03dd162e75f858b014e1f722c5c58b0be116467b181fd1bce3f522c6c58d0b2a19322c5c02b07cd0f962c58590866310a47ef8ecb1f52172c19883e4920705d44814de78f1a3afa139cfdd04e615e47f342739fba0cbc21283ab071a4e9c3ba8de70ed909967ed8fdd065e1094029807907563d9c7b184391f6a3fa47b28fcd07a6015406a878d289251941398fd11fa63f642c081731e6a09927dac4391ec609d43c683d29f5717bc7f34fa99ece3f7c765842308a51c8621f8f6304ea1c843c642599ec60964130878d1fa93d8e7b185f18be23afa7b3c0c91ecd1f461d687d09f3706ec1144f918d22187a7b3cfcd1ecb081475f4f63814a02dc1f3801925c23afa7aac43f00c13d3621c8fe49bcf181c7f342059fce3d347eb82051bcd3d367f383e11f9e080c1908fd48be33f447f385f11e9a3f52743c7f30745379e1f08fce986318447f04903884e501a3dac8b91fa91e3602a80d501791d1e34f8c3084cb01bc13293ae86271e341894725875a3f6c02287248dc303547ea82031fcd17be065861108b1086613382190dc217ba392c3ab00c91c8600e8fe68e3f3f442f8c1fd1fcd0a261e480628013098430780cb084a014c1da81fd04063afc7e88fcf07c24d847e68fd902e60a246f3832d00120ccc48187b51fbe14dc1fa8f54851317c41018fcf1d7e0f847e681fd1fa2) (q (ReplayFast.packedGroup 6 0xebc7d048b7a2c63e741dc8fac81f718ec324864101f520be13e94328fc7176c43847d38f8602ca39cc7390c7a4d2a3e1c5e11c591eee14283268f5b0a5c61647a3835e080228bc5db0526145c0af47a18cda40f4746909504fe184a295c3d70f5a0f520c4c1890a551e7e15087d489730e64338846509711e3e2a185848ed70dc491347678b6a079c90f475d81ea11ea3a9c5af13cd1d2e3a58d810bda361a3a5c5e90bd635f2391cd851b1a179c6c5471b8382070c5a6471386ce21f2386cbd9285a31242698cca8e0f141c24146d38a922c1230ac10105a504b6080812c8bcb50cc13e82fc8b9f16bc88e45cda8061c6a2dec5a90b6320bc15d440d85d6103415f45a585d60afc31f86828b2b1c1c105458785421f4a2aec42508a914fe0798a968a374c9c193451783b207742ed8e7683ef27ec0fb4505a346471c1669102899712a46f0449b8ce6408a225c6150d2510e614f8972880b0d9c8d043ff8b4a40121e2c439116d016e02d901c87873e841fc8f9e878338c489c434f8fe60e821a4c3fd07f649e2179c9b301e203bc58d42e7819e026a172c0f512810b861f98416837b175c0de429b885a1c4a108c5cf1c6e0bca03dcab303a2162a008c50700f60b84008821105360f746a684ed1a150a6e283807b002208442ca8481053634b44c289811ad613ac642844705ca4c1c1f790df250603bc1a68b5f1af6304c7b28fb685cb35ac0cd82e705ca0fba173cd6b03364632172c0b901520fc4016801b212e051404b80631d610a6e008859509da345c0cd84c5175e419c59780ef05b2215439786bd0255084666384ed1935004603d85950a0e13140088ca3198e32bc0cd8b9109960404097812d17ee4f6c588401185c201ec008821107ba118c14d8d6b0a224aec3c8875726462f7a14dc46309e231a428892bb0f221d5c9918b80842332346a6401185c212342ca84c507560b9427c80111a72111c0cd8bb9020204b459e821105d60b0489482a70215084616e8bb8825b03bc16c8125228a2152008c3dd08c60b9c288851b0a2e357c2a383890cce0044282812d025e30945e2810109361e1c39187bb0ba60844181829b0da503ee3f983a48023199c1c4854712b225543c887930ea61d5c3ae8703093617342e980fb04ce16d41e083c30b0e0d241a7844b00210b9e23191bb0f221e3c3ab87a1268a357c223819b0a7d0b9617085950902141c34884c51cbe0b9463a8d57069a0b9c1ff8405089201fc6b48c3115890b9e2a2876b0e9e170490b42e5888e066c1728d3f0a8a0d342e083c50e1a1572172c3dd0a221e7c95d42e180f6165428384c51aca33046a48d8b09e213b463f8d27088e066c28884630a7e1e8c3ab932317b501ee339933d0a0e01ec3538c7480f719cc2ca84810a0e1a44262807b0d4e408c24b8c6909d60b941708b4905ce03bc2d88d57038a16fc3e145b197a2287c6af85b321c50b861728d1708c619744ad88570a0e1a445e282e10b62355c5e88c1310fa357c89d8c3f0b66079c91045b18b7e19ec3f087a90fa620b414d938a85cb15042a2887d1aad01ee283807b04131a9c657407b89021314353869100f611246b482091aae15142de834d242e1e9c3d786eb0e1e173420285e500fe186c1498ac4841301ec2248d6912b6215c9138d5f0cb616c42a38209158a27cc5a485350bca0b942e68a2d0cf5082632d895b10ae1a443a58b4918262f140df82df04123fc23a5c65b05ca070433d87e704122f1203dc673204635646ab92271abe01ec32d85b10a8e2b1403f84030ed61d9c3f186eb0cf6174c16a8213184a3f2c1728b4880f735646ab895b10ae27cc5a48293244e357c32d85b10a8e01ec3f082e50cf501ee348874b0f76100c2e9807b0422094a4f9c1d11825165651a931d0a0e27cc50c83dd144a120426284f109da27b4507844708c6144495d85950d521e441a68a390eae28ac9139345146135662de834d0a8a388c90b4c138d22393c60982c298b3195473591d50c992cd659a8c591941351e67e8d6a93f739240ff89fa83ef39244fd81f71e8d334e78f8f2303ea3c82652c02b002e076a61fc34507e1196635386590cf5082637f870903ce16149eb820892d73f244b58f5e92cb30fc4b28f1f1e8a14dc7a0496592ca07e47ad85371ead30fe7df8f310a6e3f1a435c35310d530c62ed8e1c96b7351c3834b159cde15c2537c3530ab9196632c8d38943b071445349ad87323a3245bc33707e5220607880f3135d218e43180f101e626d2431c9fd01de2c723f4c7e913ee03bc58a47e981e203cc4d647218ed21c8427084e719951f7e03c805904fe4dea3dac07908723832139c273045e08c48de83fd238109ce1398233246e0ff491d4273a3620ff48da422d84e64124816822d20851c9651b80ef16b51c863b48d150ed2136c669471f9e123bb40888f848e3b144469546f39a0a145469846ef9a6a341c6a546e18306509a36cd1d302323c040898ee48a574c1c29546c98ca2420a317c293064517c67e08fc50d363e522cac3dd14de46ea08ac1151d79164e1b292228b230dac243864710f9162e2ef8572888318ec31e8b708867084c8fd42db89f21212051c69f014504a68149370814719c468b8bc50cae34e423182db0fbe04a45a4829d0d5a028c22092270866355a220c66d2045028e69c86711a2e) (ReplayFast.packedGroup 6 0x1a7c4bc4ff592e6144c28c8c509fe717648374c5f8d46317a7f8c1bb044d3fa60f38c409bdb084c6f643ff853a0ffa635c5b318d53f9e3f180b2825b066c267812c9fcb11945804fe3929e12127f0c9eb09ce278a4edc21313b53f7e15e83129fbb122442b846908ce073c0e48030822304447794fdb830a04327ecc16b1bb701246ed4f1f8a12121423483089da7509478f405788c619ac16c80569da33f6476883f907ee4132768d25d07fa413a1e1c3c31da60fdc1fe8ed09fb3414493483fb24bd0c2618481689faf4fa41be48e9857a23a27ead47f069d3f4e0f390be9f8b051465282069c3b034404d4013802638725edc01317b53da600993869807004c601407b802601ea3dac0130f69154600985509603004c5804c138026304a62cc01318b1146e009851a8627004c189433180260cc2559c01315653c960098f6883bf004c0ef4ecd80264962264c01309913ab600991949d57004c9ba48ed802623b2735c0131e49393e0098e6a9c8b004c7274ca9802632a2707c01325412dbe0098b6e92d3004c4b448af802622ba6f4c0131c1d35660098de8938b004c4e24c3380264c9a4efc01325d925b600992ce8c6b004c31a40bd802602f2018c0130061253e00992bc9247004c96048c78bc238ba312cc81188618944638c66922f0d4c4ef461b8136034430d48fb8e661e7a46fc8fb122d23262f087b6918f113494248a390ca38ca409c655109904ce1ee8c32826304c409986b48edf00ac82c462598961894637474b8e96204a184cd3702d508c617d9388806f00dc11881a901020c243b743c387863b3243bce4b10ed141628288a321fe4412461c1d10bbe3a2a444c1d104ad220e2ec889290ef0a7415b48579f8a0b0a422c2c30c962f222bfc2c30c961212249c5d91c5d08ee27080f11ab108e678582cd1f29004e00982dd1d55016603f823a8027004c4a7405782020a748d340138472004c02b8e45125d015e009805900ae38f424988570d46220c4b6892302023ab2009c23905d6004c42b84930afe143c44488c310ee2114a3d88c884733f4c0098239118e215c46f84929fa708e4278868705d615fa7e8c0f10336079c8474fcf8b523fd27e6cefd03ea3bea4b3c9671e613f1632584889f6b02640b14fab892a445a7d4c0930bc2095a7bbcbc91ecf192c1604f638bb638ba7a8c69f002135be7a88d6f0b8231da7a8c5b50b5231ba44bc8971f7d3d3628c8513025e2812424c6490c7e1914325859d28f22122474c04b11d13cd6618881c912f225c7d94f2385420a7c5724ed98bba0dc4283929e9d934cec0df92109d8f0d9ca3e4ebfa8963af60f38f5c9d63079c2da8f5c9d4f4ccc750c63b0ae13a6e284848a96e318ec31e84f116e13a2673b81ee8f131e241694e778a9a06b42b74e6f8d3e503a40acabb28d5200640088149caf395c0a98151212d395e004814f202d37965088a050a322892636c6070c224952400c80102aa053c7fd4acfa7923794598481d903a16fc56785c918d9207672b881d1901395e2dd8ace9c93467429e92ac933f1a7c4cf4007800e003271bc1631c6302cc9a84bd18d3e2b1246bc3b111ad27fe944929b075a4aa23aec75d01ea2f42187c3fd00720eb4197879d13fe0d5a042c42307f2114c18780849c47031406490189c3b4af42444e19a27a452c7fc90fb20fa4544005914897b7191c5ed43c19c620f047f983fd2285383619b836707d91166214860f08b137fe6ff8f7d0c1e3efa6ffc6070c123dda0bbcdff02ee05c40be915a9bff37fc0b7817921f937fe87b90f29ac3400c6b04df388760fb24bdc7d112f6239a3c5c06d0f15379e5bd8bbd07122e8a117d1b5204e08bc8e04de5969214645924b5396a6355a6efc5130a2231526dbcdff0cf5228e16588a2981b3034974452f9b6e14bc8cb4051809e014488d452f8a5e13426dbc53309a136d60e193fc885710ac0044d8ba55618249264d8999fe136c6b5471f8e3e0b041538d87820e36060c88d7d830a0c9238fc2c51afa0f8438f4d7da19a44a408791889957279c0b147c79956058a3a5c48d1eea133c63347238e961c8a107c7c7041d35661a9934714dd204e7ba8c5309ca345220dc63f0c92166220ac41b102610525fbd333098a2fdc3724cc19c964cea37ac19b09b61bd2075c149271245f4075802d01720e8c2614ca389ca04aa646c0152841273e07789ce989f045c76c4ad995b228040778b20981b41a48484c03870651525b2c1c508712b7656e89bb01ea2d92000c15300012bce07780f115e52fde16a8b1f9d364cea30cc61901e203bc58f4bdb81da15422d5cc210b56307250ec29f14392f6612781f304c52f4672582b8960b03a40a44a818c5a19ac5ef4a358d46315a48eccfd1a9900462848010912f0ed448e46338ca6225a000c179000103ee31980fa8fa310943e845578482155a3c6c0790f1928b62838a8094572a8474449fb85264e822a7c6710a9d27ce2758c0282bf176c0af49e783164dca090c6390c8217e42ce843f19620484006405580aa4d0a07fc3ad01fd0a362ed828c917f198c45f49b3855e36224c7c1131bbd26163448c0c93031a248ac433f866a0cfc2444973989e317428a8c5692b707640ee81af254d2556067898e8207033c081440b80920cdc205837c872f175c2fa8397277522de45b911f0766)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x483a164c2c9127e44b41669208932f265c1bf511f883e0fba7fac43526c20c8a1bdc37b0be30cd474241198936046200fcf6b1eb23c2c7ca85f1003d314e05380b7034504667fa8c5305aa13dc8da900702313fd662982d5125d377e140911e92e73fd44b98ddf18d14a0e63290f98d421aa46344c839d26320a44bd0f9112d49e602582c49ae31a8c6b845cb9f723db42e58fc8a4d33044091499f8c8e18f44cf525f8176184a6ffcdff1f9149766d58da5075a369a7c0cf851f160eec7c04c6b86be31aa92cc4e509a63452929cca9040e048a926cf8507663e0a803cf65058935a67b282250586192c2434c6d98da4ad4929860f255134a624a926698cb4934632471d8d52345a377c71d0ddd339668986a31a55314e6728d6898971c3462989eb1896319c5bf819b124e03c49f84ce585d634a43868ce5200e0bac3548a231a0e249c07892558f061b9c09350078d523452694c70d1ace28dc6948cfb033603c49f989269ad3408c27986869907401c6414d0782022f0a661c44719851bbe6898d690a321bba38ecd070e3a1bba926c6a3190548fe05d93d0a477499c906857d24e9318e63f86a318c531ce6398c7ea46f0bac71e4b69a7f62da2911c62708f1095603b807304a948862a385ed0b0937b62a384611bd934ee0f38d3aa36746cc42b83771951487e1b0896d16dd31ae63582c080f707441b5807aa42f46341605211838a50228e9c5490c6547261ce84fb0fc9471e31f84fb06a946f67bb889106c639aa8c7c0671cf6463a8dcc3631c9d45f60f7801900c9452607782ba9f6b177c73a4d6f81e203cc4d2458ba29e4f1c7e1438d821a378405281851f6904ee085810d01ca04ea03dcc1700f6162c324838c98d7192c8be4c0d8a923032540cc6b1add116606584588cbb197454047d781921f5a0cec0c90339211e6fb884696df0d845b7507f9cde4de2722ce4510bf224483f457f9122452216cc2d910bd08c60c682308a9714242bf43618a960d82516c467145941d602093b49e4b1a2c12b82b104a9010600b859b0d1a1a240208308842b01ac10a417b8d123c9207fc0c501fd00160bd8004868b0d141f947d7884a1f5a0cec17503391ff65d4907480f71ff403d44c997521322735ce6b058946d608582a7058139164488e44a36308042cf47b38caa0e343d951a78ce20e6423284eb0fc94676048804ca32f22448cac84507c60b0a8c6c64b145a45f64118e4e9b170f84a374c6d98da362a8b8c50912c5455e0e68a66a2a326b41ef930ca0ff21145e481d522a13ff60ca93769b9f091c6e74d7d821a4e6c6be44b989d612e26a1c5dd1a850aae33982ab20453f9e14e91549d2b0a745b9484989d62fca418c6891fcd11b64f78b52855730c42d94141855611b4082814101d918de31b8848872320c47fe839122ad37b61ee8dec8de71bcc2898e94a013192415282a7115e21f2420c461108139b665883d28147028c8134c47808e41fa2d9c0a30b6525e6017801b03b60b0a33ac2c107c70db41ad8e4e8147028c4bc929d07c50e5e6c08325032a130a11ac1fd04690d5632582a70fc9028e4bc83e30bae511c00e83550166146c1cb9009244e0d7433a8e1b033e311c8e489a706de075c73b89ad08de0fb458685490ca219cc34f86a7267a028c6128ac518ea19341098e6c988f311c4b6515b886a167a28dc0a7014a02a40d083190a3519d64bc91db07c50d5633a83e312f24a748ed9447244e0dbc2eb87ad039a0d544d6867325c213d4390850d1b5a38ba8acce4f0581299e15282c2933f510c49146778c4e158233ac97907c64a749139447068e0dbc0df81d7035a26b433a867705be267c34f8a50933f267c34f8a9e933f267c14e91588cef1a7c53346758ce619dc16f869f0cea2be4a2f872f0e32456c5009315141d456e17289048cef1a7c33b8675173e27341728aee935b19c44d64ded854237b28acc67522a941468288250a2ab03d472640cf819e094a8a8c1cd129d452628491b30afe1214234896ca28b0a841099334a28717844494fe58ca63f9287cd0f91f3a0eec7d6513d9a7e144468f513994560c9a88fd367063125e62e48978956f02dc18b8ab686ab10d41aa83e6a23b1a7c882c6a717891d7614f875ca1ff1a8c5bd50fd8bea0e7c2cf50598ca215a482c436186c251f284bc1f3212d43ee023816aa1ef152474690f3866a48c286fce2101d943161b8947ca15722bc2b850a181e6484442c48898bbe2222601c5df18050a6605b80a50531425e0f6827104a142469e28ffaa11302a42954dd3a0ee3fea2d9c69f0d4e16cc6af4d0983da34246e9508380aa22bc1e9507f812a0bd481f50779eaa185a4bac975008e4f1420b505988fe1932828d35b04a5413e05c92daa0931924824504d9eca08942ba4d4386e2350c9db42e185c24ec420b5049a39215ba821c5111abd30362a58c0ca07722ac94883d6a0674f6430b5029805e006c0ed5019802e02622dfc5bf2031409e2df869f2031407623284c296a72d4c697439589d60e547fd50198b6635c2635c5bf0b9231aa805c5f51865402600e8c3306aa02f2802c6a71029400e0d0816487c71a7c1f14fff8ca61934346848487c71a9c1f1468f8d1e187a7fdc3d509cf491c97044d589aa139c68b4b0188d62c02620c44d18812fb64bc8bec9ff31184368940092f3) (ReplayFast.packedGroup 6 0x3cdc97d85528357007c3e382bd24d2195433881ab28262a8c3dc8c39062506ae3e382eb064e4d840d5804712ba38ec70f8155263906ae3e382bd003e1194244868d0c6630fc19393610ce2195497d833b0aee0bac0ed822b12620c5c9ad8557103a24cc7df8fc91efa3db47ae8fb90b96108c30781ab04310c5e193869104a603649628279062e3564008839f112e37dc413423986f2184c18e8ca505ce0c3411c433b890e3ffc025833a8a970de42a542399eb21f6c7778239137a03c45c146db9e7e2c0401840f792ba38ec70f8155006a03dc36d86fb021e3c340ce8f0896973b2c78390d6933f25744cf8e1e8f2b121c3ca8e8495072a0444b8df716fe07fc8c98c76933f043c787499d9dbe07d47704979889a3e9c1dc8fbe8b4b13ec26c85a492633e4424447f7982646ca3e3c2c3054a215c131474b864e0c74342d35d0eb51896338854f0aa23162241c4830d2215ca08ac4ab1d0d007e00f81151eca01940338e7b040e005c0d080d50f8e0c9a00fd067003e408a2d2c44d17d9152e2268df70c4911367d18fbb07763f0a0ffcc8118861134633401f822a07fc27c82eb003e46f4497401f803e04540ff84f909e6088c1758891058a31ac1608aa30c8a4a52263c50902ca2244441835f18d6372c20c81db24a507fea0b81fe84471424285837883ff007c08a81ff018e088c2a58c3b0909088e08a80c7003e131c1bc8dad092507fe00f81150a12142c0638378803f007c08a84f905d63ddc279401f8b4a0454a0b801f1eee131c5f68f811fea3d640ff8fc2803f04541119417018e169474d84c71b5a3d8c652902902162fb48b191df074a0e843fb8577087a02cc18d84351c02007a2d2c1150446505c0638655108a131c6d68f6317da0b0c103864b0c7e3fc426389788147028c2e0899c8447045428484f3022a088ca0b80c6844730c4a0b82230d2240a434242238b4a0454284870d02322a0c16182071c860a948db8c4b12f104665408fc2822b046408a82eb044613e46b44223822a0bac27c82230e96012c5a5811912621214321846711061b0c1be4931822a1d2c08c822316960bac348850712620d8c342493198622a8a3a5c119022a0bac27c89310e96121242bcc5f11b51d2e08a8b4b04460bac27c869117da3a1419a8c26844704543a58b4b05d6046427c8e81090e122c323869110fa309c4cf82228e970454175874b0232215c08c811516960bac34884f91506458c7408c269507148c27c8a829877190c233804b11060df261cce5b001a2a849b2935a969704541759022950725cc7e049c585d62fb24cec3c31969262e78782cd1eb924c632582c28bd331f45418c4313d63214640828700fe17a48254115a00e0452410d24d1f0d1fde44b91df0c391c1e17482dd16fd1076345856c822b0b1420e811911aa13e43a58dad11060454383804b15460d8c8ac8fcb0ff51c1e08c88d509f224c2342c8210c2d1076383811913161a1408a89310096253420e8d4306c645647428c110fed1076540841c93171a1c383d06709f11a1608c87070d0a1d2c08a898b009626741b1837122b202bc60883a11d0a1fda4cec685131320747e1474b93121d2a4c5c70712620462383ce3d09f1068e4a68e84822b0b1408a81d10346088a20ece850e9617e495a840d990631ca111d4171502262c3a589730a464ac20d1c8d509f1045608a81a3052610720d1c1190392073c03c9159066e253c38384f9081a088c19181870d22068a383c70707de4c1c195441d851616dc822915a822b04547fa8bce8347068c0508fdc881b13e4111832318a64c1c0c389c504a63f2c962411583920744149823d04920a2c148811505820f9c31f864921e618da08ac1191c7a13e440e82f5083a0f9c8da811507860c7c2938245081a262e7e189899eea4962498cf67090d1076283841c8fb73e8c76a83fd1f751e7e7e583188d7f1a84668440d96f231145f0840d169517ce2f9857b0afa499a2f9d2010af248322c5d26b24c20ff482944f78fb63d4c2bc8f5e881b311461d851918710b1e90d9215075a4892111c2eb0655046608c82c7044639ec0af8a67200e019c16a82eb0586081c052829701a613dc2638931044e0c9c3f58e15060e26744c48993131616cc32f867b0d7e1e7a111c2c714ce04642c5840d054617cc73f8c3118a6088a206c2c714ce162c62f826302320b1c533858b18960c8420685d71d15317e62983e698974a8c4fd440d858e103408c8a67044e131c27b897917d9309e8ef861692f33f0c2e085b3184e35cc56482131ed524fe147831b04460bf246dc6cf271e0c9a466cf59201a3d0a460d35915050b1e7b281190b1623042799417058e0af4190861d185a25e4410d1df1d0a2fb2163c58b118213cca0b8119058e175c16082a503b62fb400d88211d090b1e8da858b118213cca0b84c70232187c30b831f119a10d416388db1d0a2dfc2d98fc291b7477c7058335244d233616082a503b62fb400d91df1d092306618811890434c1c1d0458b90420bac27b84c70b160c9c9cd875a91431fac98e458b82320a4c41082eb098e13dc16a875b01f2042c086858b005a02e42d983a11d0a312a410d1b502351ffe2db913e8fb715ec3ed47f791b6230445088210ffe1fdc466491398be31c2163c93f058e244c89542c785960b1c899493f9b8a)) (q (ReplayFast.packedGroup 6 0x388411c40df8812459a065c40d0bf225aa026c1a500160bac945400b8016032c02682eb0caa037c2b58e110d25037e005804d24d20bac3fb84fa8197013406581d11d21032e026800b000249a400f865501960af40ea81cd0206037c2558f370fe6159c1d186f10675037e000831b009a032c0e68e03048a195400f9269057a0754081843506420bac06f889705d6195400f9269057a07340ea8103062d037e70e85d710fa191c31d8ab301be183444b86171cf206042d98c8513d62fa46bb8b7e81bf437c26140cb962a01360058001009a0de42408e2f0196092455140cb8002007c005804d06f21204717832128260bac5f680cb1e6a092c6e8860d25a612b406f40cb85d6002c000801f064203dc256830d0002002c0268379058618fc00f80f7095a1ee4324832111b6120417586550896166406540f78016013400082eb17da0b0ca098637150222ac1908dd10c1a4b4c06fce8f1cb600167798fbf1dae3c7475c8fb901be0012026c00b00020c84175801f009a3cd45f680f7112d0136000804d057a007c005832124d20bac32a8ca52052271444b84ab094212b42528f3725f6065c186c81d1ba1065e2a9831b06420e7c49f8c330292065a026c2eb00020c840268f3517da225c005801f01ef12b46e8404d85d6000400f800b009a211c44b881d095a3c3c19080f684e309c4001404d938a225c0058001052e026c00f84ab09420a3c32a8003061a0bac93484fb058601342448e4f0d220e6c96d430d80020c6c934801f21fa305c026862483033d741e1818081972a046e8400b80020c6c190926905d6007c32a800b01960c3415e82f503aa07340e8856b02060ea4742945105fa108c221c60d1c4212ea211c8a11d723f821d4c3350f560e8c19dc61724810c36065800b00020c6c190926905d639d42ef88ab0586081c3fb82a7054a252c26c8149006d03867e187eb0b6627aa065c1ab0caa007c934800b162a0af40e681d502062fcc17584d9022a032c361400b85d6007c00581a506f2012c232879517d9002e000831b064249a4175801f0586081c31f82a506aa2fb4070805b00922c14005898904730a4c4a5803680173ae400541a585d603860d58bec81972fcc28640518a6e289201bcf1b1f2a3eec76a8f6b1e863cb47118151006d002e27284e914450006175801f0f8e002c02886890c82166c6ca8d9f1b2236c4065831d001a368c07081d11dee51f45868c2b1b3a00046c740e19b621a2c30f881c8197367c193936103fa366a028c00b0f8e0af493482eb003e195411c805103aa073477b836102064c1c26c84fb074630b4742811480a31f1c02881ad10ad0146175833b0472002c3e382bd24d2007c32a8423103a0c746299307251613ec025835f1126141c2f08409194a29641d4830d1fca39fc0d2849f00a217f41d18bed1d523a3c4588f991efa3efc2e58f6d1e3a032c070442385d608e400587c7057a007c32a8f2f17da4c1c0d58e8500961f3419a9302867720cc005423980161f1c15e926905d6007c32a823903aa073477b810309f6136489d8fc306273de40fe8f58847308e4193424389fa3ee211cc7c700160bac11c928b09f6120444188c7103a32949ae8dd084731f1c00582eb003e3cbc26c8239194a178430f898884730bac005801f1e5e136434242199d0a1efc0d5c979089a0ef41df8fa083033fa45bc41198ec22adc7e240f791fa3bca005c7c7057a49a4175801f0caa002c27d84d91b5a03dc08c81d5039a30b4099c1030265046662984d909f6152c618823881ef0bac00584fb09b21f1c07b811903aa30b4099c11506f6113208acbad1f8503de175800b09f613646d687c7057a49a400f865501ee07540e681038a921b6a07bc2eb001613ec26c87c70a9630c465284d909f61d2a005c7c7057a0bac00f865501ee0c74983800b020630b418b81150ad60d8c947869307461204742411588ca2fcc24488970d1a0452081c00b0f8e03dc6298613260e0c7415e82eb003e19545408db1020608ac0e481cf186217f40d5834728260df43d988ed061a0cd402884230902129c7178243026639fc7478ea91f3206047df8fc91efa3db478e8def1f7106ae5f981151505040e5519029157e0e8c34892db1505002e3e380f718a6184c983831d003e119415e926905d619c42a791d507da474c319833b001608ac0e78c311e6a1ecc2ff859f095a2f6c081805112ba38ec7cc80351e1e3efc7e4893b078605f4221400b8ce21194983831d18a6184c2a791d523a60cec1f68ca515460b9c52c8e7f126217fc754881d0b3e12944ae8e3b1f7e3e9c7e38f1d00163ee207bc2eb0f8e06ac0e8801f057a075404e913923a644ec10c84650caa0c4c2b4831724d20d8c4b680db0c9a15ac23882af0d26120474284b7096603da18bc5f9081a2eb47e443138f8e06ac0e881d5013a086400f82bd2272474c89d846524d20bac15784890d224bf44b680db17e61194244847100220c4c44b84ad094a03da189c5f90d3e17a210ccc2d03571f1c15e82eb003e19540d5913b150236c410c81c9039e0c4c1a3837d0f660cd418b8423095e267a211ce85026710346fb8c6f18b631f40998c42862f176c30f4313950236c42328bf309121a4430f8a8309563cdc3f9855284332a046d8913b08ca2a8c8148abf17e61a4430f8a830956) (q (ReplayFast.packedGroup 6 0x50a226c52100fa094a225c98b1f31110e1518c0f064a3f12211d2fb11291076a38943a881733b42dd8cfa8027142400984090612102c05293512005102e04c8e1b0815106e0238dce8817011c4224409994a305a009c0011c8a14242bf84eb00250f16174867a876f07bc89d943687674e6c086818514e90ebe3bc873305a50ea6556807f193109f6a19827d073b314c19342db83ce084c8fa4013839a0754009894f06d60b6a1afc30906be51621cdcc17234d0e5e6838d1486ff4f548a2437b89d6119433a8486828702940a143758856427a1afc04904710d562ec833b86ca4bd2192c0b711fd0c5e1a992dd14dd0c5648c91b083db02ec0f6430d9a5a04045ef43059c16185a15ec9e1122e2792125c377237108e61848099014a4d420ffcca70d4632f20edc5430b0636e42af416d814e02a4300411182da04420e7cfbd210a3ec20d9c1cf076e06cc94383b32501073e4ff88d7250a0ed493f41b387720ebc94b41a5a3a249dc2ad927a832f20dc10988bc832b4ae40ff416f82de33d20c7c6cb1a7d045608a86ee83034e0434f820882e31a8c6ae416f8d46338208ac11502da168c4f7913c82db1bcc6a285111a45045608885a316a504463798d5e81ef33f46a3891d0a2234b2070c69f09a901367cd824e800300047b28207003f019c05280d501a6029c421400ba49e48a40fa91ea80030004a08804d0002038400f88c30015007e7b18293107a18bc0b092a7033e09e43cf400b8002007c6e6804d003e03dc00a802911222fb41bf800a81ef0004070811501ee044208ac2c5039e4562088c001003e11ac32a82c10c7e028c6e08bce81ef038402680010caa213407b82c5049221c2070c04d0002007c07081111b9a031a088c001003e373413d800101c239ac016801f0c6a487c00d804d000246f400f84d909f6045410c8110822b00b433891c88207040c0d540e180020b0408a863f11d20134000801f0dca0382099ce471891045600082c480b71a34345800d251e447a026c00128220132028c00d1b5228ac21a800e809b000400f8dcd009a408c2ec861f02660134000827b00a225bc16282c105ea016c20b4051a04609ec1478133022a000400f8671073e30cc6c082c100a2192c19284fb1bd212f2099c1150002007c8e382c0822b0134000827b242d0136000801f1b9a01348114111975a1c1c93740f789f613642a540a3873a18da026c04d0002373400f4051832a13ec9a4404d809a14343618bed06f203da026c04d0002014405c9307064a3f2c9bb4051809a000400f8465052e09ec14780bd1b020b0431f864900a20fac02d887d00020a4c70e8bed1f02028c0888f0e80b749e402d40519b020e5c6f484c2809b0004191832b030e314c18c80011f9500de0b781711b2a2b4c6c94001806e013400082eb003e014427d81151dee20746d841158c862f241af88230c8218e493482eb018e131c18e8321001a0c5462c4051a58613646d64037809a007c3218639006e003418d8d9f063a365c344923f00a2377c566816d02ea3b02028c31b27e901360288001226e0132081c5f106fd002e00580f789f606aa026c00100a2142c93482eb009a03dc0c08813194a040c18284130611040e000906f00a103de17580510002142c249881d003e4b0c07b40e180161692028c00101c2040c08a82eb09f6014208ace450ad621c2028c01f05d649a400080e100a2031c08183210caa4b0c989943109b2045415e81d50265045610382c30c7e0d5402d804926de32ac9a8818f2691040e070810303a23ed2081c01f05d60004028832101c2217c26c84fb0166040c3488f7102c9040e0818649057a15ca081c2c328d2373c6558c0d0ad9038602883210002195402682231fb21a4a028c0e100a2000493482eb003e195408182bd03aa07342b585690db6031c08a887109f50456961837b09b20452081c01f05d600040288e4509f649a407084d90586081c31f835500b6012406388892862089c70a88c11f860aac2e38ad681c3000402880e110be49a4175801f0caa13ec26c8197057a07540e68103035604520cbcb1500a1038617580c680a30bac8118001009a088c1bc941324d220c47b1945900a234dc1934051863a05ac28d8e1a809b0004175801f034a13ec005c46517910006175801f00020c8418d800b0c8618e40068037009a0144070837109f50386320841c80a300346588da31b2e166c5f6925d251e0f14205843b1b5e36ac6d9869b1d72014206fcda5076236c2026ccb10fca00b488040378f3200b41f8400b80020c6c190926905d6007c32a800b009a037c01b9319243e17741ba915709b20a9c34984fb0206104473a81d107523a140cb84430fd63f0c070875313d1065e7018244806f002c1758037032e178444984fa832f00dc32a8001009a0c8493482eb003e065c15e804b194a076c4cb8fe503662a046fa8dd0832f00dc005926905d6060627d918d058500de00582eb006e178479a889301ef13647e14037809a002c00f803700963cbc4cb403780020b0c1038037054a252a01bc04d24d20b0c153801f0c9618fc3f2805b00920bac0058f2f00020c6c19084d901ee4d24306803681ef002c00f8f2f05d61364026926905860a9c325863f0fca016c02483350caa0004138843d20d2106c13a85ff05860a94103831b0642) (ReplayFast.packedGroup 6 0x3f600d88df005e23f43ff8d9b0c8218e49fa831b056244fc0078da31b3a32c49ee82f10b3a15f414980fd042629fa3ffc68b0d9e4cc41f3454f8c8218e40f181fd0a9e16743ff8d9e91fb006c46f8db091d32d840f38be691bf1a2473d806301524d8c02d46db8d1641346d840a38052028c36d48d780020b8c91c47f188c614643f84789853a079c3c4945e918f152433692310c2602ec13f83a12079230e72f88670f4123062d7828703ce3dbca2f42118616084245ec0f310c122864508c5491630a1c449472b838a4ffc38b872b0e9e4b94314882891431a8c628489581762652449c1c107d122462eb92451be629aa270c4e11b11222688e8bde9107486c248911290bf00041764857819e29d2423c5d725b50ca606a832888db209c277806700ca029400b810688d32a5c0e08b1886bf142411b8e9b08d20d7a0c7c18f08da347a1e9d07707a51bc63788616908b0d9c063484386d6217a41ecfd5074120ee2e7943d10a91e761fe92d70f3915761d6855c8edf1dbc97d418f88da063a413c10b021a005c521475b8eb6209c4c7811d1df1209e6278edc9027204c89191251fde1b54890481da3da49440fa922c9027045c8c1900f22fe1b548c047fba8e6098a1bec10b01ce005c016837c8347068c0d542958bb61484033829504ad12ce2598fc687ff31c41ff8c44862725743fd831302263bfc0fe8efc8ff73f0c0898f0e8fe706d490e824e8fd7496c24344838a42120c03347e9864a051460747e78bba30623edc94f090d1f3632a8fde8f8f0e9c1d280a921011f1641c82a48f67480421892088f57218c56c85eb05e51e7e29185f9081a25cc9394197832e25da3ccc5b525351e5641e90228f1f395c8ae8e571c4e421a37dc6fb0ea70ba495b40cf819e414237dc6a30d4e1bea3a5c095002e011c5b744d58bae194426a869280ab19448ed8367080a1c4c1b089a70c8e190431d8ab300aa25d238ed2b70d461bee1718b5e8da34cbc99d40fb81f625342b646cb88320592360c6a316a1172e2e58d988d73257c35186a91af11a161ee91e482b34ca40ac46759e8e22e48e2465f838a070c520465d838a070c5234635801210ac11990c08c672be407989048c5f1a8c56c46258d421c72310cc210d42309230dc36d1791169e3d485a68bfb526423c437d8f8a0df424345f1998e0d4c67f45e987fe4f9a0cac1951ace330c640417182e236121e2cf4b23d10dce1b9919c86ff2b64350886280e701dc0398252849b02dc05c86028123142c0488b8a80270ba4155849b0afe000432a837f0ce60f1426285f11122142441891970bd2121478f80130c8609322f8c3c50d3e13822f4c5d906ca48ca1e2c57f06fe126c2f48143037e1a7c9e9911d105a197c37687e7078917a632a850b0d82124c3fd851b166e06fc0208db089c31384a0545cb9302367a2dfd045023d16ce2ec931e8b4b18e47124583805e4baa263c24d02d5129e48d8164892f40d42c0905a86ff0aac1bf44438cbe44121bfc4c70ce6129c34f8555264a1a9c47a911d158a046441d8497184a0dfc3d341198886299c15181188aff0aac2534573853e3a52084c519021111e61a984788acf17ac2d4878e8aaf0b5c908452f891a19721a2c43b068913a65b8934a80834b8483a852100860064792864505861a3432180450912375c4c88689044e38d471f801b0d16107c1f88e411b7e0fec0208e0502a627c410989d0826301b4098439581520e5226ec0c91205085621282148977143c297439b829a1fa2104c4dd0975050e339902318620aac0a182090aae000460b839b021613a434f8f130d4e2f1468b8101038644322abc2a51cde129e34f86a716922f14a1c8d64841319cc34f84e9120a138410486a711be197c5e243ff86a60d34626424b86a6158a0a1c24b054a19cc34f83ff000209ec8ca820702850ffe73786730d4e447457c8d5f13660ffa125c2a5204e19cc543869f054a4f7c339907f0cf61f843d4824b094e32f22a5c281064d13eea3f8e7c89d30a947374085818a021226cc6471791135650f92ee898f19cc25ecc3120450a9624d8c310476287c15282ab264a1a9c5e8869f038231d48f344bb81ea188c830867a8957177c84a449f81ea1b449cc448381aa095a20ec2ed06550a9e2408692854b08ec478417b8ce205ea11dc23b285e126a11dc27b00020dbc1ae8ca88137026c35c861a8293380c18d82fc82870ba40a4869f0d4e050c65782ab20fe1a7c11d865f120a138446f423b939a2e7c11d84e10c42237a125c8df0cf64b1c20e41438286052488e800107361a7c2df86a720fe2b146af81c30a86079c5ad820a8293000416190092045050e25d814302920b0c15382a502161a8c9c0931d20fe4ef442b839700fe070c7f58e1d1baa098a0a1c14905860a9c125810b093e050c255424b8292092c6968cff17be28ec18682dd01e2249c266925484970b0c324864b0496120c0088488894f38cc5484149858612ec153810b02921a7c353907f223a4c746128d39158a345c09784a689770b0c32482a7054a42ac00044b39e8a07e47ad441d99ea1074677449f9476331c56d830d093e01fc7f544ab986e28ec6a6830d093e04bc87a44a78386040487a449f9af6070c56d441d9c662a7a11cc41d0612011c11c4471850e470a235c5bb146d050e04e809b002e)))) (q (q (ReplayFast.packedGroup 6 0x9405f80c52402014c0469177030a42dc01a860d22ca054c08380db005a005c015831f23fa05e43b191f304de3da404040c9a41600f404391ff04ca2cea041c0c51d3e020a043c03d010e0eac0338f4e810f3d3c81880c9002a005c02191a3216e482c2ad808703f60ff401c80d101ae48043a883cb06b211cc90340d7811a45dc36387c9029a054c370916481a30ff401c808d22ee0e14197830f06ae17cc3a68eab272248243e88495091a206c88740cd8dc604aa05fc429084e48347559208811b02fc04640c9807a4b8205fd20b017e3d3c17c920501923784246818b1bc63a0c265920123fe48243d983b10fa214dc9d387750bde1db422991f70c0e0fdc906878d240502fe7a7803d216e047490387dd1d0647fc8b290b725a6482404383cb240a4804085814f091a1f443ac86d70339021e01e8066810301ac110820104564834040826d1bd500f628e90b7240a00f490480cd22ee14dc21381eb017e00d40aa808723fe03443e5808281a3481405483f507f204d490140cd81a6035c5e7408da21e043c85b408787fa1f2c3e4403da28e3d3c0699177007a480425284b5240e045c887403d807a47fc0669031240a0ff424687d10eaa4f0c12d403d807a038c903403d810e3d3c262803d0c7e192c0508045011a12fc19a8e0f26c5023601e863f0c96039425a87e4810f0f7c0cc83291e9d00f67a780cd01a640c48bb803d02aa42da01ec0cd2062481401e91ff07fa023490380d322ee14f406a91f703d602fc3e486cd0dbe034422d403d807a480406a91f7010e07ac90280a91ca2394c19a83c920d20e84258920b0b1218440a8403d819a40c40469207010e481401e91ff02ea0fd41fc86dd240505d690280d322ee0334818808d240e05d43eb425b819a15fc818403d81a645dc0669031240a0ff43eb87750ea200f485b408da40a02fc0469201086e40c47a780d501a647dc8bb80e323fe0ff490586110aba05d63b993c306fd054630e8c6481c73a0c7a7408d810e129404640c388521662046d147010f021c90492050a6e0f7a043d209011a480421b903107be01ac029920503d6021c26e8f4f01aa03448fb408781c6481421381eb1e9e03548fb825f04b647f48f9840d0eea1dcc9d394672786021c901833307f224f414d849522ca443c17d89e6810f481405f80a702ea030c8d181af14b2080411582fb02a2021a0bac3f507fa37cc19b91fe81c748342df806b00a6481421381eb017e029413084590ee21d243c5817f22ca443c071810681a31844905408da41205d41df9203067a165c81880cd01a247dc130825b241a47cc6f9808d14c2255a2cbd209240a109c2cb86cd0dbe10342dfd1f701aa3d3a2cbd20902ea0efc901833d1e9e035406991f722ee09849068df307ea0dfa0a8c15122c90efe9028427077e1dcc9e19205086e40c41fc8f4f0aff034c1bf9176877f07ac90280bf08a60fe481880d1077e47da0bac1750a3b40c421bc0cd1e9d10360f583bf240905d60ba83dfa2ee034c7a743bf8bde482a0bad20902ea01ac902842703d602fc1df87490ee210dc22943bf83d63d3c46783cb05f3481c08e90b683d748140f59207077e482a0f5c3ab240a02a47288e5307be482c1dd8f4f23fe035406680d3066a265443391f7206245dc1d184ad09424824308853702ea443c02781eb04be098412d91fd241a47cc2c482f9081907ae902842700d602fc0f5843787ea0fe41f59202881b097c9b191fc87bf0eac9028f4f24020eb411291fe86ff20ac85b42799cee0f7a129c57f0ba1074617585a50dc9047e7d487a31165032e61880791db20dfa028c5df209a0e0c02880790ca242548d088390196047c84b82930bf21eac4b540cb986201e48d085df212a41341c180510ca2047c84b85f903ee25ac06583211dba3bcc2e385b51ac2066c517411f8d26104412b40518c8225fc03c859b0d12177c1b0942b218a15b40df81d1068e0d9c02882f5026e39ec6168d9f1b5636c43088c65076a0efc6d38dad10ce4fbc66d8c15142e1d7459c405180a2018c47180a70a3a094a028c6410c7236c402883d919620fcc9ee8dab08760ed430b8597081a36ca01bc0371b2d01e603c850b0bbe09e499c407980f2047a13ccdcb0a1619442ef819f07c209e4459829305161a4c1908ead0b7e18e43208db11b664bbc37284370b2e182213cc09306c2142c32885df047a246405d827923aa44d248cc6510a3a1a4a0acc0ef05b2066c0ac49178ac21c6491149038b8a49d2365d2731a5244c2263d0fb098e1b2c0ee44c7898e076247fc9f90026186247ec6690cc22f7a476c8ed134a03c457d48ed9ade03bc4f048e989a64d12383c1010e0d1ffe1d587c7074a00b40858f0a8e0f0eac38387c7074a00b40858f0e8e0f45049e38fb28c6b133c95943758c6a0dd2367cf311e520ed4795460985561c8a2ccc60708a9153e0d080bc85e343ec0eb40fd81fa2d3c0e28a4e85630a649af40fd969e2b2206fc2b101fa006c46f802d005e0bc489f800f11da037c9ee42f18036237c1588d9f27da366a158c0fd0036237c016802f271e003465888ed24b903f600d88df005e03f463286410c7236c415881211b66166474942b18d9e0f9c6cf827f0c1236ca07ec01b11be18e407e8da10dca1c1a07ec8fd0036237c344802f0ffe366c07e854f11d1) (ReplayFast.packedGroup 6 0x41347ae44cb8fea29245728b49096b16a47198db92441127614f81c727f61cb4393870327aa203c34b85a089330b5c44944978d520a3223ace7b044a107a107c2870382083c97243c798c20784687428d851a188219ac5bb038a158c43282b6851b258423a83c715ee0a340f083350d8a301460f8c1b0212125c0e280f308be17f45f74475851a30744b081e108ea3014084845f16d60f1c57b89611f9e12d460d43c792c248dc1758c1d16d60edc110428d92c212ec310828d066a3072146cbe50b6a15dc310828d0976175c265849d209a12647a3428d8c4206fc0008af7078e134425d85d7099601e481b857525ee012414643c7878e14b40df851d09b914b6265810913b203d44ec84cb021212ec5f285df0bba175c5388bef184201fc1a58449001222ac86c451d89762f9484a85b518391376265810913b203d425d84dd209a3bca26ec4bb0bbe13460e08a7089970efc4b043c780022bda1dfc3bf0976175c40692fd094a11d21dfc4bb184200041df8af7078e18c460e43bf97ca30842e384bb09da30141df8549218a2dac5f7810108923efc236914a877f2f9427683be897f11247df44bb8976188424b8c1a8977000457b8b6b17ca306c5f784b1869a17040e291690aad0f1e1e384b1096b2dac16b81e70cd215dc5ac8c0502020b4c39a8ea5021213a41df8be489632dac406810901e60b5c41d8c1e877f11d42588c1d16d60efc602447596d6307425a8c1b101a301408081e70b5212ec278941708ea14d41d9939f223512ee6028c1d16d60efc5f244b5983a2dac2eb84e9101a2f9407d8c050712512c3b344b1983a30842d585a30b5a308c60d84e917c9125e0098c23092e2bdc2ec8b6b246e0bac60e944b04430ccc110449796d6004c6118b5905ae12c45f285c1092d12c60f08739180a4fe4084449796d650e460f43c78d4a308a19ac6310bae511c91387a1037e0f1c19a84a5101a125a252c8c72129127660e8c050bae2f94826830511a512660f08be51eca06fc5b58497183a44ec758449796d60ccc73084c50212175c72f8347246e2bdc07988772021124e1b391db0421120e0e285a688eb2bdc538846b9146155a22cc49720c90ea61d48a0c886f302c0808b74885313c42148c7a867b0cf4532442989e2408c27584f10852141c1aa846b086e2d1c29080f70a4636bc249443789d613c4214846b15aa358c21b82af1a2a0f646b585230cc61fc4011845888d72b541ec84eb09e21a8c2358d2d08e72ba4a2b446b8d4613c45ef442989e210a499e445b80fe0562229c0ef144510a627584f1098a10a46568d1508a62f0a22cc29f1845114e35d8d6a886f13c42a0854511363552214c4eb09e21a8c69684f10a221a8c9c091bb0f221d5ca2b8bde86bf02cc1af44279fb64e6c193440d95ba0aea1efc0010df50f4e45a8f28877f0e24383425d84ba15ba1bfc0011d2d081e82391ca808f011c10343598ca21b4a1abc1af12410d066da8acb03822d4207ec0fd23990cf60e18bcc8653438416e8328866f0e6433891a709d6446209dc0e702750cce16e82fb85f60ba45e182fb05aa1b9431f82e305822b9217dc2fb0d460ca61748bde85f70bec16a88d485f71a8c1718aee85f3221c42c429ba18a0dc426c42898d422eba137c0f101de2b82130c6a11655096e18387ba8443079c0124211985a01f42eb887d08ea0d041e942018c8e15a424441fba89646b20c5cf650905061e72f90950f42012c3df4109880e04246188a94830b0edc01241098212101a0bac187284d03262a385ed019104264828b9502ea337c0c28c490b82042458b943919c506160848b170c9e05d466f81c319d208ac0f08ccb172a19ac16e810120720a743c4872719c21ccc3c2866d0c620b4416984c5060e0c2c34c81e3093a2fe424c838508ba167c3f686b282130bac00086e5021206145ca41758bae24145ca8175162e48dc33c944b031505d6482817503f60abc48285d7045631242da8ce10c62489ca2388c302f2012c9ab89a70d3a47541f988df26d64fbc66b41fb855e241411581fb0cda05e40f586da83f72e54a2f872d0e120b5c0e08679041505e62eb86510cda18c42a4944703d61e849ab897d1e6e231a0bac1e11996175c0ba86570cda33845ca944b0cf2062c0bc8b1682eb078466586e505aa07ac670866702e907ae99985d7244e06761e387a082eb0bac58b8175172901560f082eb00a906163368ce10cf2061458b818b85d60b74012418583c2332c335817985ae05d60808788821319b4a258ce903c2332c2ec85d719c6322466f854502ea19b467085ed0212335a0bac5d91912338c6748b9503c2332c99984c50d76335a0aac4250f39054e0e18a4482a311ac514414f999a136c686414da00a03f2064c21305420842041c0c9039615343249447010607840f781f705860bb2071cf7f1f92080c7a440838192020ca17836f0f5a4b8206dc4bb1c92134206bc43f079d034632d88fc819307848114087810e009205fd229255e160494b408da45615f494c40879e7a48ea041c04325c207843d69022810343c48a98113256900f621283fd075a020a01acc2d0a5a072a012d205004a14847a74025804a443c01a9207022642da01ac08701c647fa012c08d22ee061404391ff007a041c00b802505123d3a012d031011a45dc0c280c9020e)) (q (ReplayFast.packedGroup 6 0x17b605380a9052e3542281c57725c2006c6e9414f852a1a4401493330c724fac2bb85ed052e053c70d83d6829f15dc01482950d2214242f6868706360c840f09333289618ec31f813f05d61b140e58967029e378417f8caa829f509428181c5029d1b1634381e105d6269c357c10b0eb517b6a2581e10727109c189429580524ccc31c8577252a02cc01e82951ff50d7e55785ed15510a5634393330c724a542d293eb03c200f414a801b07260b1e970852a852b01847aa80b90c3a0c847339351002e4e92014ce61005103ae30681072032058a014c295058e0a5400d80650aee00bc01488a10d8a253476680ea858f006c0328e8511410a5636d86870aee1b1445086d7074a0d7c284870d1172089473d82950ade01947b2831d105e0064163816303ce1abc70a8a568db715dc36288a10dae0e941af85090d221b6c60c87cf03551b6e2bb86c511421b5c1d2835f044622da1afc6c3231e4a5445b835f06f11b5e343868d0aba11048c7813b063a1cea362cd4127d5140e7698f5903ce2972220c68d231e36b209fce61027d06f612b804312b504fe2bb868705d62b8c59786c5165604fca2585030bae291459384b50fe904fe34382eb0d8a2cac9998ae303ce04fc18e831b273606f4917911b022e45ea0dec63b0b522c9c0e585d709ba15649e492f31a2104fe34382eb165e4ccc57181e7027e2bd41859213241e16d42d488a1164e110426e84db162504fe34382eb0d8a2cac999863b0c7e2b8c0f3885105fa0bfc6f0813f0da616d42d488a1164e21f40de88ae8da748bc88d8113217d1b1634382eb0d891b1e6cd907511bd1b163508b2e8d7748846dc882c8d67079c16b8024874f1a8c1a041ed874a0e9c01781ec8d4b1a8c69146838d06348a34cc28700b11a5e6af86a11ab51a0e3508d2086870d4c1a1847882df03cc0b746258c4a339233cc6a10d46344a130c261165d19c61858a6c8cd320bc90e83228cc31a844da465b8d461372324c5210086145a310c33f0741037e06f91d48c2307045524609a8020a322f3c511143116c62b1900102263f322b1c99d1dc5002e8e091f903f2002a269c1e7030912fe0cc90bd021e445c7ac860d103d10e64099185224e043c86343b9877210e48ba820322f510e60fc81f5230d0ee68b6916b03fa45ca18bd013202e0fdc80a424b855e2e2418b8bbb0b622dec0e2824a862f13a45bd9333101a18f431d866d1746379c98b8bbd09a625343cc424b869a092c15785c10b522dec5de85b10c62042426288bd177d092e2b187b10e62092c4e182e32291092e1258687097e092c1dc8109062e18c45de431797120d4c2b187b10e620b542a180f3056e18ac18b43b985aa0ee4146883110e90ee625f8b8905de10e41dc834d177a1b145bd44bf8496193c3e98b5907722ef4336868305aa229c5df43b9851a092c2a18dc30f4e1ec45e287310cc24fec46882d508ba38a411b8ba308be0422125c24b16f60b8c26285e704960b8c32782af0aaa13cc284918f02761824284918f16f636c41dc887103b2176c4268bc1097e2e22304c4c51e761b8c6dd812a84970b8c32782af0b6213bc0848ba301e63a74731828d0efe1f4c376824b1711179e276888f021116c630484dd00262f0c36282e3038a2ef42d485e7138603bc2d845e78ca62efc41687a70f621bac39893fb051a20c43e18bc11712179c44f8bb08c1313742aa8a5b12e2004c5e184f10d8a0b8c5de8e330f621cc415d80ef138617f611b92f11d3514c634885308be70d842c145ef853a4d522e8d36325c116fe013801503ad16b6353828c8b571a8c14645a78a86155c0e285a910d1028e00084ab0146129204dc54901350ee67a3806500ce089400d80a901a647748f59173075a0ee408791e323de1ddc88645998d5204222cbc63b1d8d07ae2eb9227033a07aa2c4c3dd08e515fe16b88c08a3744ec3f9421981ca042a081c3ab020505ee149893e81d70eac10c40a19c4203aa01ec0a10a3500e601c803c82af03bc0ab40a38d12152432885df07060974051817a8adf22e498d80668abb037c8df44a5918e0d849ab85df25fa061a0f5c5d703d6489c2528363030d151e87f8b808a7b1a8c5c0452d98921a8c626451d96862f0a104c20902110a567b282948a0744ec0f989fa89bb015497c8c311689132e30292fe892719b472f8187033a4cca0f5d44706c2231a0bcc1e10926101202ac05525fd026e33690f70ae101561998055168223c45a3863115ca026c0848a1b0d8a2c940f58afd167e20540ec85c102023d1c236910c8137026c1468f2315ca1fd402a8b411492084c4788b4702f22c9422f866b03d62cfc2a2875f0e7a47ec5a441eb8cda511c2eb81eb26ae12920bccae50fea01545a0809b14920a3410988f1168e18c40f08afd169210cc39e874f0a062cfc913944702f23a0c8d5409b80aa2d0404d8b3f11e22d1c3448178813702cc02a8b410fea026c52481c301662d244d787f511e22d1c5988631098a2b945cd81090fde20141a8877915fa1e140f088bf1649026e52489af161601fc2aa88f1168e18c426281c303b2026c57e86c502122204430409b869a170481688ab23b901562bb88f1168e1fd4524885b09962cfc2eb8b4915ca512c0f380c9004a0a3405989af09a22bf402a84e91616026c084807f11020022268c3ab0b6a) (q (ReplayFast.packedGroup 6 0x174040809705aa035c18e8117064204745038ba5192603bc0f382d900121cb403f86ff154a146c12b8dd90d220bfa08ec1c5023a27040f9c1e701c504762d481c501de42ca08bca0916522e9c64a8d1901de0714004906b214a01fc1668aa70a36427206bc68705d600a429880490102025c06b8a091652346407781c5089d035e34382eb0a6200a406b89ab00922b8c0f382d50102158c28d839102be2cac59385a9022e0834142824f04620c9a08bc68705d62b8c38286e90ace2cba071c5a922c1035e34382d505d600a429880490102025c06b83c701de079c50391af0b52264c2a1815f1415035e227814f038a146c5d281e7211e42f408b906c812f0bac9cd8de102163f6c413802b002e00b40f78f691d7227544d589c11412281c50781e7038a0c2c8d240818a624ccc31d80972856072c040810d0532109a040c0d7266618ec04b81cb0bf21a1c298942b1d4e0dbc024808106424b8c0d980e303e620441af8aa68103035c999863b012e072c2fc85311d4e0dbc3ad92e1014e0354a1983b919ca31b408e8117089e02041019070812f1a1c175802900ba01242988097134e042c17a835d07c20984341842b01de0e0c04085af192d10ae4e089930afe282a1c1c0ef0012020403f85af15550d7634382eb0a62025c4d3810b22760a2217ac6870a620bac04b89a7021644ec2eb855905130c4c0e9c3210eb5025e04b82931859025e343913b0a62074c1908fdb012d074e06b93330c76177c2b6835d068e074c274805d07061a1c89d82eb005214c416a80770eb64e6c08687fd016e02e403086011c1a0a241e3886305e61eac2d781e724690a2677082891652333c6828ff9180d0a2684c81e7170901de2ef863b104e113403e8077064e300c4e3932c80bb035c02e82378b2e4cca02ec5310d0e0bac02e81d922be178408582370eb6010c483844c846f1a1c29882eb00ba457c08582d5009208dc190809787c20c4a02ec0490a62035c014868705d60b5417a85630b260a241908833012e01746908d1905e610ac395428981ae14c417a868705aa0bac1448563029e209c01485930b0601742ec883301aa140a2c1c2f3089d158e5718b29148a475c59342f58a621a1c144882705aa0bac06b8049046e00a40af85e104ae0c842c982f50ac62b8c5948b131fa213722b1c0ef089e07149ca8ba5199a51ec68142f5935628144e089f51416511450342898d0e0b541758531009208dc014828906420f446f08eb31d72259450242898d0e0b541758531009208dc17a8fdb05110bd634382d505d614c402483d1046f4e7c0f981ef227650cc90e851b015a006405392e11022025e55382371489012629880d70052148417a804903e607bc89d9433243a0064053809685eb4ccc31d8ec7207650ac844935a80931a1c290802905d601248af82f50a62025608583128093148429880d70052012404a83d18d0e06ce3ad832103650256290864f2736042c0868017005a029405c809500c247542f08f1107a1012629080290ac601243fd45638a420f5c06b453183c2035a235c1c503822a2a0dbc1f3036e1792137c26f137e03cc4d042898512334a135ca3d147e0c2c5284097812a09ac04b444fa11a42bc08b906a82273d6408e81131e423f6c77e43c795c603bc4e042ff8d924a5468d85cf1a3901ce0cd8ca2805318c4730802900e50ade2b581d88053398401486310756348c35183c6852b07141a982b70e5a1cbc37689168513233408e8562836716c4466415b889e31020a7c1c50c2104fe8c78691031500a62bb802901af3984039c8a1034608943e381b280bb08dc0a78bab08d63472014c073005204fc34382d52666078431e863f0cae017429080d715561a8455740d781ae053e2bf828881af2eac695858303ce1e242f780f9060e0c2c60482ff02b61d6a02ec02903c24ccc31d863d0aee035c413805d03420f8497182650032186c2b881ef029e1a845d58d1d03ce16a436942379556295c55285af0a85035e03981e10d0e00a42bb80d706423f6c189939f03e644ec0718811155617ac55740d782c637843ad405da66618ec31e81e100e600a409f823701ae035402e83270166174206bc8270aee1e0413292e10ae200640f7814f0d7e03cc04085af0b523472040d0eb20fa045c84d4073805204fc2bb868700e6148428d81e1104e4ccc31e863b046e053c35d86d70642035403e816b02c60994a15853101ae0a542d785eb0101035e06b8ec28daf15dc290851b064e0f84a1582950bf216bc2f5923523e207d492b46bb863a0c6c0b58163138e4a9a33ccba90245160e079823719a1150e0f38543038a20a43d8870b041501ce014813f0aee078403985df0bf2160c6958baf1a3e349c2a188291b72173a2c1c2950b5e17ac7e442959756347469285a9038a1aea039d3330c72078401485770d0e21c497980730642487414a8bab0dde334468981e709b648b214ac5af01b63af45d1414f9a562ebc66a8d170b5e079c26d922e80e74ccc31c864f25e61edc438884d0c76078401485770d0e0bac2138073029e2f6428d81611806057470f86791a56345c2d786d682c3160c76283d6829f05843ad40298aee00a40f082950d22512c2f6814f05260ecc36283128daf3f0c2998fc68d8b14843c08256829f15dc01485ed052a1a440f08503029d) (ReplayFast.packedGroup 6 0x3ee014804304621234024882701f604048a74113983217b43c040fb8d0e012417580fb020719240ec40fb8d0e0bac014804304620124290815f14ba47ba065c26503a502b626e810908be02b46a78ca7038a03cc1a140ad8cce02b45dd8859053a04040f383ae815b4c3c3d7871910b101263438029091a017c02180ad01f6032c175804902c208340d94049891a1c341bc81ab122631942dd80492511032e90e939f019607bc00c810307aa31943868c6c81f700a424681bd01f6032c1ea40fb8052123405681bd0226085c07d8262842f49042954113837a4ccc31d942b2276044c106c029091a043405c852a83f71bbc2d78110837b4ccc31d804300be00a424681fb227603ec2ef856d262606f20fdc6870052123402f80431d4e4c4ca18810b03de06ca07dc029091a1a1c175913b03f502b63438029015a175c60c848d05d6039ca25811281cf042c1d989a6815b010c02f8029091a02b410b810b01f600bc07340fb80be010c0568029091a085c08583810032039e0f78112815b0f5c021805f00521a1c17581ab18620764246870d1226197c8ec83ff0d4604ca021c5fd0d0e0bac07380ad0a423d94021807d09d2256c95f40ad81ce1a1c1758029091a4ccc336913b015a457c0de40ad8fd64bc434380e726661214348866d22760bac0568029091a13a407d81fb934e06f6085811281f74ccc3368029091a03ec61881a318ca25cc089810d084e02e42608eaf1d2618d4630411385121a1a073c7eb00be1a1c17580ad005212340fd820d064208dc31880e709d20db4a3981131da606f426e8acf099e3f020dec1c5037a0a4c35c4113891a378475c8113091a379428a85e6822712347e08ef1099e09dc08940e7841a08dc0fd8029091a0f44073837d090a1a4460c42378c624872106c20d266619b413e40cb8c62032a106c26303f700a42468521104e08941e4804504ca18c427492f125c6029c06a9433077207ec12b8691090907ee056805f00521a1c17581f303da07ec26e824b0202442c247910683f714cc1e241f3902a066c2fd41ed903a442424a91e0816309bc17981e70202445c88991111fda1b5488a40818cc226e203bc0b114ba020403b85fa83a71e04753414b9dc207e476f40cba86602ec4a140b19ce609bc17981f313f101de41a946080bf02b4327805f0a161f4c06585210162052c184405f80521a1c175807709ba133c24680cb104e017c56780d7a1d24534087919880bf00a434382eb09ba133c246832118a60f849718acf00be2072065c0290d0e0bac03b84dd099e12345678fc0815b37c4014409581de2632040c1c50bf6297441a846880ef1a1c1758077012a020411b81d881030254318807701020834014848d0fce032c06b85d9015a0a5c7fd8dd3087e006c16340d78d0e487418d82eb005206f42468299021a08c485791d123524424166826e819701dc040820d106600a4118868705d6035c0e08991218e080c875409580ee02041068029091a1a1c175870d012a032c31881d3215e09bc17988ed0712079c8f081ed2351074e0e08991218e07d4777917d217906f62fd8a5d025a2aea06bd0af2386264414388628197083403b809500521234386868711720c84014848d266619b490e875b1d660bfa04ac029091a1a1c17589a71eca042c0e98029091a1a1c175863122763d944d3809480ef0834014848d0bc2035c0fd8077037a4ccc336913b07264ccc979866d0c761a1c17585f30052123438685e100ee0c841ae8ab50196068c4b990e886bb51f48af86ae837b178406b81fb00ee00a4246868705d64ccc31d8ec707ae457c20883690216074c4ad40778052123434382eb0a420f847b2807d037a01dc99941fb8bc200a40fd85210316095c06a8265091a4ccc33690910a42105a0fdc5e101020834014848d0a4630640fd4335836a487412842ff8052123434388cd06423f0408889730eb60e2407c87ff1f5d07ee34382eb05fe27e456c81c5266609bc33682f303ce16a40fd88dd10c50bfe014848d05fe07140c78ef085ff00a48578231899a133c08440d78bc216949994081841a1a1c175864f0a161f4c04080d71b96024c190830922be3ea206bc68705d6083404082d50052142c32787d3091a04ec11882ff03b203cc08484cf1a82442406b93eb02020c8452a847117390bfe0e081c50a7d08c60ec848d046242bc83584910a4642c217ac43d0ec908c60e081c5157629cc4878a96810300a424680810f361c32106c507257d0476096949d0211045e25f917881c7042c1d980170719035e70385210161025e0ec9079215e040452e4081a26e1e6c22040298c6200a202ec1b51cfd012635083fe8053012434382d505d600a42988081012e06fc06b81e700ba44ec08980490d0e0b5417580290a62020404b81bf01ae079c02e913b1dc1035e57183c70b7a2e9202ec1d9037e192402e8ae3078e2e942e68baa80bb079c0718b27140e347468d80ef10750126343808105d6025c0ec802900ba012429882d514122ca45d38c951a3203bc14e8295199e035c021807d0c92256c690848b068e0cd206bc5310d0e0bac0148081012e2ca450480ef22be042c89d875b0642257204bc68705aa0bac014853100920174040809701ae0c7408b811d15c62c9c0f385a90ac6146c369411d8d0e0bac01485310092))))) (q (q (q (ReplayFast.packedGroup 6 0xa405880870656487401280bd08da01f40fc916f2206043c85140bd986238f4372866f0162021c1958d7d017a3c042fc8f8d0196181c7c240cb9a4204045e940bda43a00942bd85f91f19021e71e80870cd22f3c6188e3d00521b943378639010e02f4124864f0d26032c49784811f021e7a065c6e50162021c05e82490c72193c34992f30cde35f431d8e3d186200740658c0302ba510499640cb822a3e2205ece3d0cd207da043c0bd01621b9431f86390cde00a471e864f186208ac06984451afa19a41f08067057e13c41e580cf05160c7c06b884d0bf2021c06587b51da207fa065c5f9004a032c0fc8505040e2f5206bc025260e180404382f303f2428a067c0d325c20f8419186c5049e05d434889c72765032e365926320aa49b44bd9266817b148471e866903ee091c5e740b19f16008401480b1088a498406986e50cde35f4897804f1c7a08ac33483e10a42019c01291cd21a237f482983cb24d6069c06e926511ce0cbc38040b18dca19bc6be912f2316043c868409d9eba3ecc2c08fc8808b13745ac8044812f21b415d407b8d4e015203bc13d02c901d603d884300ee30443888837103224e4479819700e901de1b587f7039a075421487da808f011c04e4071882605aa010c0210d3e0084353895880df0704217406d9792119c1f8406b961a299c1134021812e01dc01082eb246e0edc4a286a30161008605e806f01960084038806d00d64aec5b38925005213b4485406b8052193c036807100d61e443c987970eae1bf437c874302ae247c067894501b203b406b84ed1006229446287d311c2111c20140ed80e2118c288847311d221e206cc02900e203b2067c02900e2036406780ed89e213bc47b847310fd033e01488c5019e036e27688a081b300a4327807100d60eac06780d709da200c45287d311c2111c200834d030e240206bc8f7115207c440340cf805201c4246847309e621cc0f887f8819700a4038884b09da213c239883e80df008401484c500da01c403789d71d9e1e4c1a3870301961fd4519886f10ba175472f8944819701c403689d70f221df44a440bd80521314327806b10a60ccc065891109da13bc47c88cb004203cc06788ad110a02f40ac88e51c5a202a05ec07100d602f2067cbb7123d032e1998853005201b403780cb11f213c446580cf115a247c704873f0e8206fc37e87030dee055c40580d7107224d4519892c81af1424038806b11ca111c2008021068e21c43218488819f214c06588f90d122214096880b004221c2065c8590f061cc4a408884812f254449489590052131404b888b09ba032c48a84ed021203cc5b140cb8052131403685190a0102f6223834b08f650fc20040b18442227204bc2eb246e19a44a28221113a1a8c44540778d46260a02fc60909b9009e75d8f2a8027004c25c91a7066e04141ca85288027258c0138077012e02f4009884906d602c41b6835b0fb21a4406b805f006206bc17680cb019e1e5206bc691012e02f40098077016221241b587d90196095c4aa841c81970a4c39185f90195017e015884906d602c41b681dc804f02c4424836d06d6009c02f407780ee1f8c04b902281970bb437d8902817b21241b5809720fd02c613d80cb039245c4424836d06b600c4058833709720414985852727b2236ca4540b19862032c0e4884906b60dec1b580770ca611941f184230cde13ac3ec8e5b2276258c348836d006245c42e2839501ae0504058852901da090410e80bd01b20f847b9860d062503662fc80db01b20f2434b80bf08b242641fc8caf0d3e32b2076c5c5089a0c0c73f860d1ba1035e06b844d07aa12dc07693890306374206bc23d258a0e7411440cb90920db41ad827b195102c611e831b099102b6009907e812f19bc9a540858bb60a4c42b407789d618e423286450c823ffa030cf651b61017e4b1869103ba0952024c80d2045011615984dc8087122c0228fe2806718b42978d2c805318c404b868705d600a40218231091a0124413805f05aa040c19080d50436032c01981170a46035c0fd8111015a079c28a8e6480671a1c16a82eb0052010c0248521091a209c118809702060c6c03e821b01aa099407d80cb25c2006c03b803306420eac05893c500c23d5418092410456021443189f915b20bcc2d18d82810b002487288eb010902c60148043009208c408180d509ce03ea03bc50f05ea371c03b80b121da08ac004907921ca436c86e90d504da03fa081c0290086012411880fb02064b84089801b05ea491a089c04902064b8400c81ef003600a402182310f02025c246881d02be3d54089415f80520124021823101f6040c273411398da1bba081c6870052012417580430462025c290848d01a6451c0b6810318da218c87688eb1ac1040e05280a726361aec059831881f712344138521044a01940338f65117223642e18019228e10e406b81ef03da07d47d58882812f012404b8067117240fa04bc11301f61a1c024852105d6040c0af8029008608c424688270bda4b8413280970032058434881ab0b520bcc0b580b3063a0c8411381a51c2a09ac54c8a5f157a4fdc56841ab82c21a440248687022617b4970801905d600a402182310a42040c0af848d104e025c4fc816b01660c841138e152655058602485ed25c2006c014848d1ba5044e02485d70225) (ReplayFast.packedGroup 6 0x2fb400280010d221a2c94a81d911b2244c32f8edf0d221a2c5f6927d252a0b9c190800110220254520416f81661a8c25d416180022fb4348868b21f2319400292951226076432f81610d221a2c94a80050002076401491731e8e11b4859810f2219058646c8f46822302cc24b40ff943a223207ed30518c903ae63f8b0317d622c454240d3800202fe32d8b028143114c26e408d83b203f2039c08d017d004613a854a801f070c6bd4005800a175c01488c3001e02e4423400f800a175c8194005a0ce30b42eb8005002201cc03e81e10ca2003c5678daf0d25003e2eb93b9066600140f081bd289613a40bc8c2d0142039c069800f02de24243518cf481a70ccc35180d281cf042474e828c81a72ddc74e8b9e8143175c00281e1037a512c0bc8c2d034a003c0e48ba2801f175c32881e70d2622440078e588023004400281e1037a211a008c01100e730c42eb9049185a00142749037039618ec372817b06420b540148575079a0d1c0f081bd289613144b2805502122d64a3a4011800a07840de8211068e13a461889a70bae02bc616935700fa06fc535843f0d1a512c01480d30cfa078426283331f120444567822128b60732002c029185a0a5c61885d70c0a413400081b3209200142a381751e2e061c33e8321002213b407f87a1289601cc1fa80e72642130c32392cd04ba072c3a588ed1bba002496d802705fa1084062845501421dc40bb816103ca42d485c40e7985a175c0ba80011862039c361933901be269c98040e78c1a01cc2eb8029186200040d99049185a05d400880ff0f42512c0c383211e2e001482682970a161d2c07380b9020e269c75c896513c5039e01480110002175c6168175186206cc82480ff0f424b6a039c5d7005230c400081b3209230b40ba801101fe1e842768187064219f4199904d052e1944039833901d61a4a008cc2d0bae05d40028333000230c42a39049209a00a4147865109e6228476c810100e625cc34988711f2e120400885750e8a0c2c07382fd15e2273c83d41878bae30b40ba8001000a151c826828f0dca38f4a1981f7044219bc07381a518f2318428a82c882eb00a418d86e5125e18ec2d284810ad903fe2eb86f1073e12848ea835881d7130c286904f01d5001600280291db2175c616904d066601cc27681bd060a19443498481112d01ce6d0831b0ab9001661885d7000241240d98029185a194449784f3063600142a487a125be475479b400580e6175c618800103661bc4616892f051e0c84014867d063613cc826865114d6073c44b8603049a10ec006869301fe10440ba860d0b6a001207fc33926265062039c5d7186200040d986f1185a24bc14783210636413403988970c06093421d800d01fe4fac0c393131c6d03fe179845680e7175c6188001185a24bc18d904d050a01cc5258a9903562b42039c07301fe1372039c07319e235fc0d5c0f3035501ce0e083331126074c15d81ab0e5e357c61786bd00e602cc51841d385e603cc0598bfa813b13dc04e41cd986a2e7a0e4c6a3175d06f60f586308367006c9ab92fd06c24bda046c08d0af615e490c41ab9dea3b9c34d8ef0834b1a94687419789ba358c56183e90519061e20d934082eb009c6e886cf076a22d4775407b80f636dc2d6416d96060c2c578402180421ad20b0c0210e91057e01093ae82bb0084a02415980424ea20abc0210d6d054665f8a8f04262fd20a1c353038a0ccc14a86290c56158496c8478828344ec19a413d81ea330415c41178d4626e208ac24512fa0bf2089c5a903b5040e5208b03096a2bfa07fc6a316ad03ee0e0869881db1aa457540d98d4602c206bc6a101610356199888e81a711bc328876f2105033ea048b68819752745d840bd972627dc08e8cc8816314ec6a680918052024459e8bb90a7635340588c5d09de13c4a4f8d0a81232ee416e8090816302f40588d4d0b92032c32c87e10f52034c69f80cf167a07144168d4881a702c46a685c9017a032c32c87e10e522ee406981bf019e4f0459e40d3977202c46a685c9017a032c32c87e10e5208ec1528b3d28be2ae403c82d91431032e0588d4d05be2ee2058c33301960eac0008b3d17720a7405885d70bbe352c55c80c38b8e083a058c3ab00022cf406580c317720a740148e5f212a0d1c25284ed01623372065cd3f0b820eac0008b3d177250e46a440c3818634fc6a28bb90196033e1d5800081972cf416b81e70b6a120c0e285948187030c6a58bb91a8a0eac06585df157215fc0008b3c8197079c74484d0818735142da83ab0bae413475f8bb8818303cc82f40bd89ca34e2058cb2d28e9024629d8d4d246e02440f38d4481230bac91b81848087019c06a924b014e01947b28019239a07d41f38024802b362c05e83ab0a42021c618822b06560a44058826525c2006400a82c501221a442f0816b0286010c30c80c0808710a402140918a420cac14892e10032099405880bd0756021c618822b0122030686890932146432400490cd0b8a07e42ad88e701820ff42bb8025061e1b3486586df0e2a030c86940918a420cac14892e1058a099405880bd010e032c19d809111fd032e16280870286032c8e6858b161e071465a40cb810e30c40a182c51b9203bc079840b01960f2c74d8150819710a41e740bd91720caa058c29100fa099474840879c7a)) (q (ReplayFast.packedGroup 6 0x19cc0228043018e0aac33986a715f2082447a40558d3e110c33d4043812230c42eb80012092010c2a49447244e0aac2df89a703be06b401a8db123a643dc30b858f017e36c402282a71d09010e04885d725fa30c400080450f8a16fc4d386f1015a010c09c86470ad22acc45b8f51043d010e04885d7186200043e2835725fa1bc415581bf27be022c022856d006a36c430f82850086045403d84e3051a015434f8bc5158a12646b24043817e022c18d86930086120493740ad852e37e2021c08b008a13140218820812b17a402240918ce602b2021c2ab0ce6000404582ed0085022e33983de80f30ccc06c919b0052022c2768079098a039c00080451762137471581088117039c00080b10cb6039c03c804501b22ec404584b11a5d022e6808bb102020a7404880e7233600a42798509027601e402280051a6a11246fd86c901862ac203cc0e70002024404a80cf01de044428580bd226e01e42ee94230c8211d41998da10ada4ce44d381d7061210640458259233e059205ed19b005213140738001008a047c06b8b39017a336a08fcd2f0d5234f2077c0cf012a03bc08f8c8681df02fc07380010666466c00280910a164fac2ec918f1b4236c4099869d01be0c6c18e80ef098e172a099d19b000a039c0228091289617043638d3b1765033e05f809501221f4c64380cf023f466c0028c9f01ce00045848029098a02f402240cf817e025404887d3190e32740738001161201146508b3501e6171c8734095817e039c8cd802901221424276813b012a1f4c4188b87193a323c0808b35231e3c2204ac1110122466c073829b0002033c9f585d90c86025441180930a2d033e073919b012214248c7829b008a033c46480b1026617046d840cf81ce000419980b10266197408f80cf25fd04ce3518d2e823f1cb437680e7008a170441680d91a650256073800103b202448cd8509231e00a427687b7012a02c4291865d102a27bc6d7411181b23272073d19b03c202c407386a3023d039e073816123360bac91b866902222e8411081a482230ccc058852302222ec45da85150b5249c2088c6690a46040409982210de5039e058865b0162039c3518bb081cf466c01484f102c202c408880bf053a02440b68515186a0ccc07980e70fa60a5464e416d8cca466c01484c50d46042408082f882c302c48cd8d03005213c46978523031e33640b08b3327ee2eca0b0cd0323360bac5d991b5066651da08fd19b000a514a081c0bf0fa503be149811f0a6903561a8804481970d4c33b84788123254c0488c7a817b071406a4091817a011401484c50206032c276809102c213745088bb102120e6ca40829d06661cb439791550dfe1c641a38351069611dc6978c9d0c4e00142ee8d351cbe171c0778d3082c31a8c04840ef8bd61612065c0ef01960242077c0bd008a040c5918ba11a02280c16c819b01de0ccc39786bd1945032e35180ca826735f489640cb8052131408184dd14222ec4077833305b2040439786bd024d02f601484f109de04cc05e80b101960442099c0b10206196a088c6a31a01032e35180ca8207419c8cd40fb803632ea075c5d7080a476c1b38361188e0b82051c5df0052397c0ce80a281a7042407984dc817f339c34780d319ce193c32a82ed0ca2195414981d90c9e02fa069c64f0caa1bea05fc14d1c7101661ee892a808b2fb402280eb1225015e07993be808b2fb401480d3008a13b402b80f30a59015e05f80fb17da071415d872f0e3200a4262852d267628d4058404597da034c0e285550052016445084f300ae0114438809512e6148c7b28dae808b000405f80fb020631a45bd804509761c9c18588fa80af22845f68029098a01640f8897302062dec4f18c5701de015a081c53d025a1a8c4f640fb90f62fb205fc0bf01f503fe2529094817f2fb405f80eb800a4a0a05fc001017e244c2d3854681b715dc33486b2812b21c4284918f1b31016663180010d221a2c5f6805905de0254632800524fa4a54489865f0a8a0ccc06d8b0314822b7c0b6866508660a8439e873f0e9e1cdc1ed855f046a0b3a06dcbed0002244c075866d066600a414f93fb0d2a4f3439387170e7a1ef439980db1702127452940db9226151406d82130866182c2e983fb1889036e14f833317da2a1453c830b10d61f5406d8a7a81d70ccc075829f143a1a542d4899916fa29fc07ec3331d6a1c9c9ea843281d7040c56f409591ae016400080950b7603fa04ac8d700b20bbc00086910d16244c36486a101d501660b08059012a03ee63c86a318c10256348868b17da16a42d780fd122501660b086910d16016463285bb12261b24088816100b231942dd86a11226177434586910d9200046328b03150a27b40e0833301de0aec39686a907b630f407d8a7c80b32fb40b08e3d00021a44345800524fa4a5448981d90cbe02540b780b300b22c0c6228b81150a27b422d8c6880b32fb400289130d221a2c94a927d00020164450880d06f223b4853908d0266066c15e405997da0014489817500b2294c4c6812d14f905d600086a300a9016687f866317da19b41998101053a155c35193cd0e4e30f44f187170e6601640fe82d282df0ccc5f68b6115e22f845f5829d10d62f8c35183be812b2fb400280010d221a2c94a81d911b20c8413186b1012a02cc0b78bea812b) (q (ReplayFast.packedGroup 6 0xc4a17922710fa4b6c31d854d015e02a405c86f10c3e277c80e8107002e0dfa018c013101a00c401a80c7185a089442f945d023500d600981af095e12b4018810701ca00d40e5864109021b0a01ac56920b2018401a8278806306bc24083770bae4bf477b8013101a119405580b900d212bc0c8810523aa2acc01881cb036203ba034c0a500d20004616885f09aa046a0d7c013101a175c0d79447044a217ca2581f6835f15a401a8c310002217c36c89a71b0d064e01582a9262206bc5b640498b5606b2009c9f3009213ac2328013062212e40c98bf10d2208d42944013901a13ac9618171017a004c83f8f3303024c7471987af0e1e09149d5933d07ba01e215cc17120fe2be4132c2650d46169c0f742b386660aea158cfb709fa3ef2106c6a31621028605086a90419003e00781f4848b0d1c424824485570bdc99e40838106031a0a8c3dd02a1083e10786a3046109962d38888840712f4059419f833e153a05fc43b017d073e87190ef09fa422a098c13100fe080a0e3c1c710d2073a09bc265007e11ea07ac13701ea038207fc0010bbe03fa153c00113f209b46d842a58002218c1298db084873f1c1218f1c84473cac79482771e61068e13b83d282ab088c0b5401d86d625341b18377003a08940d1847f04f203bc707815484f3369c13b8daa82ab1914284837106ee1b24a1d80e902aa4d42003d2f106c60dac0f8880d0cda43dc00383a124be12aa003c3a10b6e477c87b80bb2482001c00141f18cda3a3481e85490c6e09e434592f101dd07b60f886a303d90a6e138826d000a35c46a7429584da35b2148c6a317210a3e2d48ba4851709c41368bc685131d1c0b38511035102fe05f83ec850f0eac1c5427d87560e3a022c387008909ee1d6804484ef0ed4022427588a20112138c5b5008909b62e0804484d70eec022426787620112132c4df008909661de804484af0e24022425589ae0112129c5c7008909461998294849b18148114241800a09020eac1d509e9092e1998a1c80ef067c03b40c5875a0312105c333041509261998eb480eb13a403a424785c639a20aac18d056103160628154812700040499196848b0d3402241f992ce37440a5810f1df607e477e41a383460112120c02f00323d843dc423f855a154c077423d83b2259c0f98ede847704540294239a6a6490c2b087830c524e3211bc447008908d62fa861680871a8c02142338d462222021c043136d079602181e483ab010c0ea423180860e5a067c043019d003e021800e832f010c0cb408d80860232050c04301410546021815080eb010c03a422b80860ca2019c043006508a6021833c844f010c28e421f80860ea210bc043086d05c602181708423010c2f841958086065207bc04301ed083e021830c841b010c392420980863a62103c0431a29080e0218b8e8403010c51141ff80862a720fdc043158507d60218ada83e3010c6b341ef80862f0a0f6c0431b1907ae0218cc6835b010c61b41a9808634b20b3c0431ad5055e0218cfe828f010c5ff413780862d7a098c04314c903860218a3a8123010c55640898086272a03dd40927f61032021c091008601ec05e82a506d6126c43e82011ea2164202ad151035a26b2021c69f0ce6408c04880890a92175c0219227068e0154a2682791359015615582e90ce6038402a87e10d4e24143bd93151a2d022609880910ce612f43399023008602242d98712826304c404882a52276126c6188b0d0d4e0a3409b869f1abd04de155867317a2447416d933c826319cc25e8673204602cc04885d70112143409c4121934e15343f440b5806e05b2049cca50a1202f411c408981d6010a029c21f03b9012e646804b0f72504c3e681dc807f0d2c0224037806e1a2c01f82570a4200dc345803f04a2051c28f8d9e807f1a2c01b80890d1200fc4a380b500320c8497081ec807f0a4c14580370126148411f8d9d007e0c840f6403f8a4207ac6cc8d97007e2b4c6c8810f1b2500fe6cb8daf035201e43448d9527de13f41f78137208a0fc49ee84211b5651b46d28db3065a014c29b803f04ce04c414640b58d1a1a2c34489470832059a01bc037013f1a341f0852102d500de0f680371b46003404f868d0642503204fc3d927ba014c1158d9f04be4e8c04f83ef11de36ac210843b0cfe055c3078db2813f1a343448093016a22ca01bc68d0d1608ac18e816b06364d842538037012609046cf809f27c62b349e78ea31b5e0484302905702ae10b46d441ed866636820f5c68911de3ff400641e58666134c0b841db81e2249c26693f083ab10a427c4095808a02541a58cc5000a32da0e9d24f23d608cc83141cf838e0aea0e6c95d04064d8476f41c9958e29345b28a76837b3c5427e8f9e83771a4412b40bf817e13ea0dcc0bf1fad06ce05f883c809b02fc02641ab817e09c20cec0bf1219061e05f8f3e82f702fc7f84179817e0d3a0bbc0bf0b1905d605f83e482df02fc9f4416d817e21320b2c0bf1b81058605f8968827302fc7384133817e06e2001c0bf0005047e05f81ba822b02fc97d4111817e1a4a077c0bf0c99039e57989d301e6268a06cc66b0c29035e9f28ba4819f2d7c14f8c368187094c38e40bd818602f41b28e6d15a9030e39c9022817b1ce42908355204502c60e2846881173e04022407b8936010e04580010122) (ReplayFast.packedGroup 6 0x19f423f868b02ca004c278894d0a12463c09d8001003a00869908165002601a4037806b023e3d747798f0f08963efc7cc805301ba379c212817d04d23d1c13a81590076069c0228020803b003c009894d0a12463c09d868b000a44dc2b285f9003a02742258fbf177a056c5e9406fa64201a40358f5d1de63c3c2258fbf1f323db406e8de7084a05f4134827502ba05649be825703d101ae14582771eae3e4c1668f0880d33ecc7828f531f1e0b341454031801e004c01484f11c7a2534284813b0666463c33480430061018e0b580711bb50156007866b02020a741998029098a03cc75286e30e6a049450982d0809303cc06080cc806b06945de851517a900ce71e800e80633e0c7a98f0505960bea011c29f013e0fa2007d023006600c400780230ed602f45cd933d20fe09b457c824b0091008e0078c31006600c40098035029a076402a933d01ee060401185230d0a01e2011c3eb004618dc0944055986200c401a814d20fe01a40c08af906664cf40448e13008f092414f82130e5a1a54037870307f6276a01ac0330bae003c6189447253a004c1ab8031018e489c455854904ba075c30b81930bea04d403c82890a4600d2019c4bd006500d602a933d2082054482e4033806200cc2df8074806700c40199023001e175c01a806b06d60ddc82481cb0a9a02b44908d0900c6187c0fb8149008d01d68118033001e00c401a806b06d6031c1bb89a703be37740c98047a04600cc01a800f1db2175c97e8079267a003c009804680d7003c76c85d720924bf4009942f10fa01e41ab84d902424cf4023c3f10512148c9528151249100d60b8800f006a21f43238487001e004c0ea4035801e0dac1384033857200c6007800100ea41fc05e8013097a102408580310406011c03c82890a460234019821f1e66070c8858101006900ce83f800f00263fdc8158229038604040484031801e004c0008075097a102408580bd01263ccc02a81d520764cf4007801300d601e4144852320823fdc1098216801f0934482808301e6003c57c81ed00660b546188f33120a070415d872d0e5e1c0c38c933d006206040a1907f0bae01e4230933b07ba03ac27093ad02e100c60f68c310062003c79981c10bb2039428581d91bae044204fc25b0b4102260b381ef00ff03f41464031801e3ce498e81ed001e2be44828c311e6600cc16a81c105761cbc38c8079100a01fc018872080ff4c740f689050066003c57c82d518623ccc0e082bb0e4e01fc351828d020a01e203fc0cf02ce395403c40559e664c7403f81808067003c0f68c31006607640f6800f18620224019809f1e720ccc02a409f83da30c400780330b7e175c04181390186036c0b8835712fa3e4430b88bb20150156799933d161a0154861408983da30c4019800f03b24cf40598083037e0ccc6c58da10d8601e47c88285032e02240ff83e9028d022672a86a3019d020e0078af88067003c57c81ed186200cc0e08f3280670ccc00786332145003e00780330e420ccc01991b509ea083c89540558412084c2d54033810600040198055058100ce1158ff500660092041c22b00020afc02a81850067089c0f28232801f24140f6800f0106059c0f782070ed213d411880790512148c044914d1d6e00cc7f980e28113133436888be8107059c61882d500024cf401881fb051a07bc064830b0866199415081710e7a1cfc39b8703059e078c4d6948b104a41fa019c0f10401003e0f684db020e03c401986a3001d01561cc8636801f30c401892690002038499e820900d6003c04f80d11fe605c41cc8637058602240df80f520fd003e6188031035a07d4109806b013e3fcc02a808320fe003c07a40559fe607ac6188031035a22240fa8001037e03d483f805500f237b40b8409f966e027c6ce40f584221fbc03c403383da041c07884db00661a8c07088890352080c0d680f50f0e0466a2b807881eb117c3bd8587262a15041a3887d01e9041e351810709b60b5461880e103ea22241018079035a202415087790f064cdc9ea86e7267a1684183812b0a7213fc42083d903d600347f9410785aa30c40cd86a3023200c408341199112076c0d44107835a1bd403c4105a7aa04bc15540eba12a397c0df83471db5039642285b310f9017e23b8e4b00bd01be03782488197004c98386208143069428c904280873e2c13b8f848063080c05080130d1200c481182af120a0394361907f029a010c06540e58142004c28640cb85661cb439786ed0e32032c0c040a18062004c81180c3053a01e405080e501d64cfc12a822b205d03ae157801301d641fc0a68905263a099411c813d02e20d1c26287a481cb0a741578167040204243a9866508c22154817849f0e5a1c9c38486ad01ca03ac07ad07f0a8a4cf2050c2af0087010c05040e5868e0354576825504b241fc0e0820b244e089a061c23303dd028607a8156811b0a8c3b08193064a0512044c19d288e15240c3896c8063408c57c800102321a2400986c301d61432009c80d006241fc009826d101a408c406801310be20340188089018600c44068c3101190226009800080d330c479940618306051201ac131011100c6406801310be203411580131dee00c40ca8f85002623640098e7b101a08ac77b8031032a1c7c8669189021e44a43068163014100c62eb801325fa)))) (q (q (ReplayFast.packedGroup 6 0x506c20c831b063a00dc17889848003003c014801309e200740178225000201e4a0d80690a4616dc9684001801e008401480310cfa00bc23f801d09e2004c00080bb18a60814008806d0b3d00060078007228600a4017847f006219f4001802b09020084278801301fe504c0858001047608940fc402b801e00a401880071862008433e802f09020074278930701963dea003c00f004200a4018867d005e120423f801d09e2000400980071bc20864085810d273600ac00b802d134e02dc05280b901be0f9c7b4809b040a03bc2cf81b90bfe0d142ec8414800f003c017802909e200c4112867d08fe00740008007063a0c849838c530cf2037c0218052800f003c010802f005213c4018867d003a000400784f1044a11fc0098035132a219c05780bb007a3744136818f000a001a01ecdaf0086000c2594035801e08940f8822303b207cc6e8802703463b7a010c00f006a004c01484f1005e253401882250cfa120423f806922860594364804b04c6003c0148031002600d4278802f044a2534034914309021b24a09810b0cfa11fc000831b004100d60078013005213c4017894d0062089433e847f003a000401a80ab00d2010c01e828506420a64111800503e60a6c33a403d801e00a42788001005e11fc018867d006a02ac1128013129a02dca198069008900d601a800f005213c4000802f006212049dc82b7036e004c0868225007a003c01484f1000200bc24093b9056e06dc007802909e200bc1128262806b003c0188029002613c4017894d044a19f423f8001024601a40b28035008b098c021c9a7022a077a01ac00f006200a433e802f08fe13c41128013129a043401a806902ca12041908111008615ac0fc4043801e00bc01484f100620894009894d0cfa0004034816f08fe504c3dc823e806b003c01880290cfa00bc23f84f1044a004c4a6806902ca0434000837103b200d401ec32103f100d60078031005219f4017847f09e20894009894d00d20112018c00f005200bc2788333044a003c017802909e2004c71e8043129a3e0a017c00f003a00a42788001002600bc73d806500ce4f1c45c88d90b863d9403c8019002e029c05280a90a4a05141f380350912190c32389230ae23544018914307de0ee401e827104a60a5201ece19021e073a01ac00f005213c401780650032019c05383e7003a029400b81451eca004c2e188d9117239ec0008691037615d430f8031877207cc400803104a609b45134031a3ba47ac13d91e2805f003c01484f1005e19f4199808a805f003c3728013005213c400e805d007a1a4423e8079005e0c849838c531fb64b9c30f8003009a01ac01a8030809b16dc1d08063005a0182017c00f005200f423e84f100ba01b4007802909e201bc007804d002600a427883a1005e000400d869125fa077402e8179043207e2026c00f005201e4348801d09e2000400980b9021a01bc2db843d00c6051401683a51cbe457c0fc403d801e00a4278801300de00f431040358bfe167c0398035034a04048a5912503fa445201ec489001e00a400e80b9002613c403c86810a46018c2db806e803b003c01484f10002004c284801d007a19f48c7804d017201dc02e81b300df01ac7df8fa104ce3eb2035c06b04d609dc7ce406b9f4e09ec7d9404d801e00a42788509231e0134009813b1ba2003c00e802909e21424009813b231e01340358f271e06043c774406d8266236a035c00f005213c4284918f009a004c09d826b004d01766d88da504d636aa026c00f007a0c740d0802909e214248c7867d003a004c03c8523009a017431b8bc90c8e167480d81b50fbe0bf491e806280d309e46d8405d801e013400980790a4600a42788509231e00742db8063001e00a401e867d003a1424278801309120cfc323864b247a017491840638486018c03482b11e3101a613581bc80c73ef41358fa4809b003c009802909e21424026833f0749013603c800f005213c4284918f003a004c29180310142013441881b70bf20272026c00f005213c40268013003a14248c785230062028400e8509091248f40078509003a00a4278918f04e201b4121404d801e004c01484f1003a14248c78523006202840818489259a48f40b48271081e090a022c16504c500f60078509003a1b9431e848880770ccc04380b280633e947de827b1f6100760078509003a1edc9dc802909e2004c8c78db104f216dc4ca923f00190076007802908fe1424278800100261a2c018867d003a00ec2ef8549226e43dc0f89459016603bc0998177055900ee007801d008a00a427885090062463c33e82d50d164a3423f8347000208ec01d803d020605b4209837302f605a402680e904c605d40318069102209b43554069845a0722031c2531bfd01365168013066215440999230807b003c01484f1282600ec000850908fe1a2c018867d04760074022918f0026178c01e804d0176014e0018262809b003c01484f10002142423f868b006219f411d801d008a4a3400982050c6e05840478155049e08740cf403d8f7206e4047824f009a225418a403b801e0074022868b0a124a3494a927d106200f470d816b0c3a17d42fb819e803b00ec00e40458062142419080628077003c01480310cfa11fc345816509e214248c7831b063a01c4131856b0095007600780290062) (q (ReplayFast.packedGroup 6 0x13140288c8b01e6014c02cd33b00f1014e005801f002a2e340008c8b01e62852028c00f000a000400f800b00521314618846b00a202cc02980f300ae4e1439787191cc64e4c02c8c9b03c2025202cc00b0d4601fc544405380024e72028c2911711007e000801f0b310116005802d000202c200fc00f002a00b400086a90d42181401482d5001613140698bc5293a0a740228d17048e0d1c0f08d572852007c7b291a08087002c5dd8143171100de079800a806700b42028050805f003c0008492804b003c3c1801505aa1b9c01484c50202049a00fc2531de50056019801f000200b400a82f30016036c137401580b2003c0168333003e00dc86580290066014c012848d01f2125486791470312424c08d83cd0f020054017804280b30ccc012848d1afa41ca01bc00f005200cc199805307963b92012c00f0666021c0078025000200dc66a8059005a0ccc0058a930382428c0ec80050d7d01660168001003e0152012c00b01e6003c02e8059006600940f081a50666002c02d86e5010e434431d85af1d8e2eac6898aab08b6325a02dc00f0666021c007802503c200b4199805b00150176007802503c200b4199800b000a021c02dc1d9029e428a02cc00f006600940f081a50666007c02c8a0b000a281c2d490d080b3003c01281e1003e1a84507405380a63b9202ac62f01a5014e112806700ca432486680a9003609ec1d190ca809f0ccc0058909012e07145e5404d801600b45528e9d14e5012e0008406808b003c005829d000200a42628e4d080d010e0f990a28077003c0058029098a00b400089dd144e27f4505829f03c203544318e4c803f007c01d800e80832e340a18bca807b0784604401f8666003c372866f003e1894000801f080e002c74e800b051a01543518b768063002c000829f006200d42898e5519a900d6007800b00521314016800101a62c7c08440318002002c2888e9d021100be0078ea10dc900960078001125d007e0078001125e003c0f0803d0dca038c32b800f186238f4002800b005a0ccc33481d9003e069411080d7051e473200fc00f005a0ccc71e8669004a30c400281d90016000400f8a5d239a42845cc8b970afa15ec089401f805a0764199800b0002015408080b12205002e016803526da003c01684dd001600bc00f400b805a13740008937001e00b400584dd0052131498487790f0a00c408c802d15dd002e007802d09ba000401a800b005213145898b07008200145978b2706a61fd402c8078806b00d401684dd007a2d72020c02d0016098201ec03d001d00d6007800b005a000401a8041008a010c00284052276012c58989ab1656069457180f10b5e3f4a025c02d09ba002c000804b13522c6c58e8ae1033616bc08081e722f63f6c88d404b805a137408b802d066613740cd81db01d9010e016833309ba002c0008042808b00b4020833309ba00d4005800123b6010e5938b191362010c5734035806a00b40008c31106613741998937005a045c016855503b2002c0cd80f1008a054c8518321211901160cd86a303b62bba01ac00b005a000426e8333006a2cac58e89b50336076c57540438336076a020c00f001600042798028804f00b4136871b03b2463c7a3400b801e078401684dd001608dc106800f003e009c01ec00727d5009e013800f005a0ccc01484dd000207842628031164226e456c80d503364dfa018c02d0cb5009e007802d003e00149b4400b801e009c014800b08da3efa013c00f0052002c25684a3005a13740f0800704da094c013802f800a1b02013c02f169a18dc1ac400b801e078400588d9005a137400f8005186207641d38f40803f00b497f400b8016009c00bc00f03c214842b788b91eca463c0328163031a06ec00b8e308017003c0f080370016236400f80131de5007e007802d006e078400588d9064206640008011003e16e2005c031004e003c016800109ba078429088b91eca01940338019014e0f9c1dc819b130e074c00581fd002242ea01bcdcd001d00c6618800f005a00040f0803111b200d44318eec806b00b42654031801e00b40f080270a4222e47b28065064e093c00b8e170f1e0202017c27104a62d52016d067001d00ae52a8671153d00860a58ef2803f3b7400ec32118a6184c4ae4013801e000417580d3001e0bac000862e8023003c129826d10c600144fc400d801e000417582d5001a4e5c00082d5053a21543938733002227d406c81e312b9004600782d510aa1cbc38c87270e660a7401484c50c4611dc22f89d512ba078c167830b141d00364df89a11376270c48789c0800f003c00086890d161a3403c81d1000e07842918011001a36bca0d8d9101ce3d3456c400d801e00442cd86390dca1a3434581d10052001c32083cd0a4215b420f80131b7a003418d9365154217ec020400d801a0c9c07d83f080270c74983805a80231a34008852120ea4b8c0b54011801e1a3400381e10c721b9409d8db11b2600446cb810f1b21004600781e10a4636bc0bf804f063a0c846d1800d1b3e097c1ec93a327ba10c424a815f274e0a1c13e832d0af2475421d8db2800f1a2400f8011000e01a2008c00f000200446c880050549004600082a71b21001e007868b0d1a074431c86e5000e463c02e4007801e0e1403c868d0052089443393dd1b5e0f6427e93ef001a) (ReplayFast.packedGroup 6 0xc9c042801d008a0b9c85283750055000e0078035002a000c22e800105aa00a4262802d001a034c02f4035802a005c001864b036a0bf40098006801b000c32581b5006e001c17e800c800f3bcc0e68ee28007003c00b8029002a001c33e806d18a6000a006c00f002a0b5401484c5001600440f08017001a066c0244033801e00540da80170002007c01480070cfa0b540168321063610d40d5921d08ba192ca2782fd004200cc43180271cba013c01d4033801e000400b801505aa002c01484c5005a0a4c019807b0e5e1c643e04033801e00440f0801505aa002c0e281c1009900c600b801505aa002c016800115b20d0404b4021801e000400881e1002e002c08486a3173e280408e8cd48037003c00a802d002e006c190802100960014149801304790086010802f804e1a8c0124027801e00440f08017003e002c0008a211a2604745e04025801e00440f08017003e002c0008a3917ba04746954021801e0054190802d002e002c002829301e608f200dc015002e004c4ae40118022006c618804a80370044618800f0022005c00f8029002a0b5400584c5005a00044318025003600cc76480788037003c00a8025005200442ef904d003600b40008017003e218c16a800b098a00bc0a08021037e0b9401f8b8d197209c47e94025801e006c00f801505aa002c01484c5004a009c14e9155007e03546594027805a000400b801f10c601040054025801e002c0168001002e007c00a8863002200a416a84c50bc2062c03c902f179609b4779401b801e005c00f8029001613144e4801b144e071406a80568037003c00f8015002e205c016800110c60044014867d0016177c8268ef304e228bc051807917ee2772008c00f002e007c0058029098a0044002801b009600944cd89c90382015a012c00f003e005416a800b005213148aa82e5053a0704531401b801e007c00b802d00220014000801510c600a416a800b098a006c15d872f0d7a00944fe812b03360422012c00f005213140168001002e007c00a8011000a218c00582d500360aec397871900b1006e00783470022001400f800b000206fc0e091a1153600fc5464011801e005c00a82d5001600a4262802d002201140f980488023006c01681d90002005c011801104d642b2011c02d03b2000400b80552165006e007802d03b200a400c80231d06006a011c02d0002005c853801123b9006e0168001002e3b7c0088f468033003c00b801505aa002c01484c5005a29740228fe70bf5005e00780070002005c9f58407001e00640148015000e005c9f58103003e02d4005857305aa13149fc80f3056a393439786a30e321f04313802301aa006c02d4023801e005c00393eb226e1ae200dc00f0016007c00a82d5038e09b40f08d2a8033003c00b80b5002a001c9f5801f0016040c2b9850b226e0b545608d5327f2009c0f08d12802f003c000800b005213140168051004a001461880170212034c55d80430286015c01f81e1293a343200bc017004a18740078019001603cc0288143004a30c4002801505aa00b419080b314d21a8c393834118522b2c6ba93d50045006600780251862001402880b30d460004022801505aa002c6778c01153e011c67c4017804a30c4059801500f20b5400b80350519005e0078017004a00a400a803d052e0c8401680051862076400d80990032236c0fc89650952038a00dc015004a00f401880170642014400d83c28063003c0148015000e19f401680be8037003c0168015000a30c40ec80290cfa090446d8cab03f1005e0078029002a009401e8079052e0c8402882d5001600b40008521002e3a0c23692e10a46006c6f983c11696043c07980d3062e46443518031180100f6007802d004a001461881d900a200a400580010c3e02cc141803d064e017405d827f04c6148474192e300360fcc029405d801e0c9c00a8123186200a4141802d000a07640058001033e17d421d943304c614847418053969603cc0228053005609cc812822f07ee4082029d01f0692473a01ec015063a0a049f08e66804b003c0288001003e005416a800b007a1dfc3c187030e6200945ce889901e6050ca008bcb16e602cc0518bd717a601e41ee93ad17b9009601e87830e620004012805d02110096007800b007a1e0c398945f0ef21e14028801f0002009402e8a9b0bbe01e40179457028233cc66881e703c2014a02ed48100150096007800b007a1e0c398945f053a014400f800100ba03cc12880251a3a2b1c0f0813f007e08dc1bc8fa080bb002c01e87830e62007c000855719d500f6028805d007a012c007800b00ba0a7400f80f31cc6094409b81e11a390176007801f001600045ce80f31cc604dc0f08baa807b003c0288001003e002c01e85df00f200bc0a0805d03c201844a4805303ce33ca030c00f0052131401680010212034c99d405d8002007c016805d0212344c0698e6280bb007c0058001129233dc2c48cd080a708dc8268f56807b003c0288001003e002c059803d00a62a6c0798e63026e016e0f08aaa807b003c00f800b00022ff40798e63007a04da029c00f0016517c39786bd0e4e4f5400f805303c2012c0798e6319c9014e005800100a2014c079840680a7003c00581c1003e005416a8029098a000409b812b19ee06640114051801e000400f80290016))) (q (ReplayFast.packedGroup 3 0x9a42be832f042900760078013005e0a4c0028003043601f400880290796148401680010016034c55d8009215a427485480230afa031200dc00f002600bc14980050d4600c2009c01b0d46004a00dc00f0052000c0108011079614840f0802d0002007c00580d3004e0024002883318622aec02181d9215a42a41fe8039023a3242009c00f002200a400183cb08da14840f0802d0002005c00f8ad9004a0024002883318620d040ec906b215a42a4a0a8038801b0424003c6a3001e0044000810903c2005c0058b9f140204b466a4003868e005c00a801b0066004c00780150006012c4198005006a06d400b8001000e) (q (ReplayFast.packedGroup 2 0x140058007000600a42628056800f001c0178005801e000c0028c310031001e0078015002e00b4000826f00060b540058029098a250400640038006001c00e4003801e0074009802f0526001400a8003043601f418d8321002200a41e5852103c2002c00d8037029e002485290ad213a42a4011908d02e6) (ReplayFast.packedGroup 0 0x4006800f005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36414 : (runProg 6 (evenMask 217) (s36414,get4 s36414 0) p36414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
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
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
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
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h64 h74 h76 h84 h91 h94 h96 h104 h109 h112 h116 h117 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36414 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4080,Z6923,(R u1 Z5 1)⟩,⟨(R u20 Z981 20),(R Z5020 u127 127),Z7590,(R u20 Z981 20)⟩,⟨(R Z1946 u46 46),(R Z5550 u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2876 u127 127),Z6232,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z268,(R Z4332 u91 91),(R Z7055 u74 74),Z268⟩,⟨(R u71 Z1175 71),(R Z5254 u117 117),(R Z7801 u116 116),(R u71 Z1175 71)⟩,⟨Z2173,Z5705,Z2173,Z2173⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6528 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z503 12),Z4567,Z7203,(R u12 Z503 12)⟩,⟨(R Z1497 u94 94),(R Z5359 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5789 u109 109) u112 112),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3503,(R Z6754 u4 4),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z725 7),(R Z4730 u127 127),Z7437,(R u7 Z725 7)⟩,⟨Z1763,(R (R Z5453 u91 91) u127 127),Z1763,Z1763⟩,⟨Z2632,Z5866,Z2632,Z2632⟩,⟨Z3713,(R Z6840 u4 4),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4208,Z6951,(R u65 Z26 65)⟩,⟨Z1070,(R Z5039 u112 112),(R Z7621 u116 116),Z1070⟩,⟨Z1977,(R Z5569 u112 112),Z1977,Z1977⟩,⟨(R u57 Z2939 57),Z6300,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4376,(R Z7084 u74 74),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),(R Z5277 u109 109),(R Z7834 u104 104),(R u57 Z1248 57)⟩,⟨Z2217,(R Z5729 u109 109),Z2217,Z2217⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6636 u104 104),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u12 Z565 12),Z4611,Z7240,(R u12 Z565 12)⟩,⟨(R u96 Z1649 96),(R Z5381 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2427,Z5808,Z2427,Z2427⟩,⟨Z3547,(R Z6780 u4 4),Z3547,Z3547⟩⟩,⟨⟨(R u96 Z798 96),(R Z4937 u91 91),Z7490,(R u96 Z798 96)⟩,⟨Z1813,(R (R Z5473 u91 91) u109 109),Z1813,Z1813⟩,⟨Z2665,(R Z5992 u4 4),Z2665,Z2665⟩,⟨Z3759,(R (R Z6858 u4 4) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4256 u91 91),Z6979,(R u65 Z62 65)⟩,⟨Z1108,Z5196,Z7666,Z1108⟩,⟨(R u71 Z2023 71),Z5658,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),Z6380,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4472,(R Z7107 u74 74),(R u7 Z336 7)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5295 u112 112),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2240,(R (R Z5749 u117 117) u127 127),Z2240,Z2240⟩,⟨Z3341,(R Z6715 u4 4),Z3341,Z3341⟩⟩,⟨⟨Z637,(R Z4651 u112 112),(R Z7276 u116 116),Z637⟩,⟨(R u65 Z1701 65),(R Z5398 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,(R (R Z5828 u109 109) u117 117),Z2507,Z2507⟩,⟨Z3595,(R (R Z6801 u4 4) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u20 Z875 20),(R Z4957 u91 91),(R Z7517 u104 104),(R u20 Z875 20)⟩,⟨(R Z1842 u4 4),(R (R Z5491 u91 91) u112 112),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨(R u20 Z2682 20),Z6052,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3808,(R Z6878 u4 4),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4294,Z7026,(R Z189 u76 76)⟩,⟨(R u7 Z1139 7),(R (R Z5218 u91 91) u117 117),(R Z7746 u116 116),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R Z5688 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),Z6448,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4515,(R Z7159 u74 74),(R u1 Z398 1)⟩,⟨(R u12 Z1404 12),(R Z5317 u91 91),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u12 Z2258 12),(R Z5769 u112 112),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3428,(R (R Z6735 u4 4) u74 74),Z3428,Z3428⟩⟩,⟨⟨Z693,Z4683,Z7308,Z693⟩,⟨Z1744,(R Z5419 u91 91),Z1744,Z1744⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5847 u112 112) u117 117),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3663,(R Z6818 u4 4),Z3663,Z3663⟩⟩,⟨⟨(R Z916 u84 84),Z4992,Z7548,(R Z916 u84 84)⟩,⟨Z1888,Z5521,Z1888,Z1888⟩,⟨(R u126 Z2818 126),(R Z6136 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3859,(R (R Z6896 u74 74) u104 104),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4088,Z6932,(R u1 Z14 1)⟩,⟨(R u20 Z992 20),Z5024,Z7594,(R u20 Z992 20)⟩,⟨Z1956,Z5556,Z1956,Z1956⟩,⟨Z2885,Z6248,Z2885,Z2885⟩⟩,⟨⟨Z287,(R (R Z4342 u91 91) u112 112),(R Z7064 u74 74),Z287⟩,⟨(R Z1206 u32 32),(R Z5261 u112 112),(R Z7813 u116 116),(R Z1206 u32 32)⟩,⟨(R Z2187 u74 74),(R Z5710 u112 112),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6564 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4586 u127 127),Z7211,(R Z541 u76 76)⟩,⟨Z1564,(R Z5365 u109 109),Z1564,Z1564⟩,⟨(R u126 Z2393 126),(R Z5794 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3512,(R (R Z6759 u4 4) u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z740 71),(R Z4922 u91 91),(R Z7448 u104 104),(R u71 Z740 71)⟩,⟨Z1773,(R (R Z5457 u91 91) u112 112),Z1773,Z1773⟩,⟨Z2651,(R (R Z5870 u117 117) u127 127),Z2651,Z2651⟩,⟨Z3719,(R Z6845 u4 4),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4224 u109 109),Z6955,(R u65 Z30 65)⟩,⟨(R Z1075 u117 117),Z5045,(R (R Z7625 u104 104) u116 116),(R Z1075 u117 117)⟩,⟨(R u7 Z1987 7),(R Z5576 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),Z6324,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4387,(R Z7088 u74 74),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),(R Z5281 u117 117),(R (R Z7844 u104 104) u116 116),(R u121 Z1279 121)⟩,⟨Z2222,(R (R Z5734 u112 112) u117 117),Z2222,Z2222⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6656 u104 104),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u12 (R Z571 u4 4) 12),(R (R Z4623 u109 109) u112 112),(R Z7252 u104 104),(R u12 (R Z571 u4 4) 12)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5385,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),Z5814,(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3564,(R Z6786 u4 4),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z817 1),Z4942,Z7497,(R u1 Z817 1)⟩,⟨Z1817,(R (R Z5477 u91 91) u117 117),Z1817,Z1817⟩,⟨(R u20 Z2670 20),(R Z6008 u4 4),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3776,(R Z6862 u4 4),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4272,(R Z6990 u116 116),(R u65 Z68 65)⟩,⟨Z1115,(R Z5201 u112 112),(R Z7685 u116 116),Z1115⟩,⟨Z2042,(R Z5665 u112 112),Z2042,Z2042⟩,⟨(R u121 Z2962 121),Z6392,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4482 u109 109),(R Z7129 u74 74),(R u7 Z343 7)⟩,⟨Z1347,Z5301,Z1347,Z1347⟩,⟨Z2244,(R Z5753 u109 109),Z2244,Z2244⟩,⟨Z3376,(R Z6719 u4 4),Z3376,Z3376⟩⟩,⟨⟨(R Z650 u109 109),(R Z4662 u112 112),(R Z7281 u116 116),(R Z650 u109 109)⟩,⟨Z1713,(R (R Z5402 u112 112) u127 127),Z1713,Z1713⟩,⟨(R u121 Z2535 121),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,(R Z6805 u4 4),Z3613,Z3613⟩⟩,⟨⟨Z895,(R Z4963 u91 91),Z7525,Z895⟩,⟨Z1848,(R (R Z5495 u91 91) u117 117),Z1848,Z1848⟩,⟨(R u20 Z2686 20),Z6080,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3823,(R (R Z6883 u4 4) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4304,(R Z7038 u74 74),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),Z5223,(R Z7754 u104 104),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),(R (R Z5692 u112 112) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),Z6464,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4528 u112 112),(R Z7167 u74 74),(R u65 Z430 65)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R (R Z5323 u91 91) u117 117),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R u12 Z2262 12),(R (R Z5773 u112 112) u127 127),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3441,(R (R Z6740 u4 4) u74 74),Z3441,Z3441⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4702,Z7359,(R (R Z703 u74 74) u94 94)⟩,⟨Z1751,(R (R Z5423 u91 91) u109 109),Z1751,Z1751⟩,⟨Z2596,(R (R Z5851 u112 112) u127 127),Z2596,Z2596⟩,⟨Z3672,(R Z6823 u4 4),Z3672,Z3672⟩⟩,⟨⟨Z943,Z4999,(R Z7558 u104 104),Z943⟩,⟨Z1897,Z5530,Z1897,Z1897⟩,⟨Z2827,Z6176,Z2827,Z2827⟩,⟨Z3863,(R Z6900 u74 74),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4100,Z6937,(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5029 u109 109) u112 112),Z7602,Z1023⟩,⟨Z1968,(R Z5561 u109 109),Z1968,Z1968⟩,⟨Z2897,Z6264,Z2897,Z2897⟩⟩,⟨⟨Z291,(R Z4352 u91 91),(R Z7070 u74 74),Z291⟩,⟨(R u96 Z1222 96),(R Z5267 u127 127),Z7822,(R u96 Z1222 96)⟩,⟨Z2196,(R Z5718 u112 112),Z2196,Z2196⟩,⟨(R u126 Z3207 126),Z6580,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z549 12),(R Z4591 u109 109),Z7219,(R u12 Z549 12)⟩,⟨(R Z1574 u32 32),(R Z5372 u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2402,(R (R Z5798 u112 112) u117 117),Z2402,Z2402⟩,⟨Z3524,(R Z6764 u4 4),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z748 71),Z4927,Z7476,(R u71 Z748 71)⟩,⟨Z1791,(R (R Z5463 u91 91) u127 127),Z1791,Z1791⟩,⟨Z2657,(R (R Z5960 u4 4) u74 74),Z2657,Z2657⟩,⟨Z3737,(R Z6850 u4 4),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4232,Z6961,(R u65 Z34 65)⟩,⟨Z1082,(R Z5050 u127 127),(R Z7630 u116 116),Z1082⟩,⟨(R u7 Z1995 7),(R Z5581 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2950 121),Z6348,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4393 u112 112),(R Z7092 u74 74),(R u71 Z327 71)⟩,⟨Z1302,(R (R Z5285 u109 109) u112 112),(R Z7849 u116 116),Z1302⟩,⟨Z2226,Z5738,Z2226,Z2226⟩,⟨Z3321,Z6672,Z3321,Z3321⟩⟩,⟨⟨Z615,(R Z4632 u109 109),Z7256,Z615⟩,⟨(R u1 Z1666 1),(R (R Z5390 u109 109) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u64 Z2460 64),(R (R Z5818 u109 109) u112 112),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3570,(R (R Z6791 u4 4) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z845 65),Z4946,Z7504,(R u65 Z845 65)⟩,⟨Z1821,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1821,Z1821⟩,⟨Z2674,(R (R Z6024 u4 4) u116 116),Z2674,Z2674⟩,⟨Z3783,(R Z6866 u4 4),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4280,(R Z6996 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5207 u127 127),Z7727,(R Z1124 u94 94)⟩,⟨Z2048,(R Z5673 u112 112),Z2048,Z2048⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6410,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4486 u112 112),(R (R Z7135 u74 74) u116 116),(R u71 Z363 71)⟩,⟨Z1364,(R Z5306 u127 127),Z1364,Z1364⟩,⟨Z2250,Z5758,Z2250,Z2250⟩,⟨Z3384,(R Z6725 u4 4),Z3384,Z3384⟩⟩,⟨⟨Z654,(R Z4667 u112 112),(R Z7290 u116 116),Z654⟩,⟨Z1726,(R Z5407 u127 127),Z1726,Z1726⟩,⟨(R u121 Z2548 121),(R (R Z5839 u112 112) u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,(R Z6809 u4 4),Z3635,Z3635⟩⟩,⟨⟨Z908,Z4968,Z7535,Z908⟩,⟨(R Z1866 u104 104),(R (R Z5499 u91 91) u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6104 u74 74),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3833,(R Z6888 u74 74),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4313 u91 91),(R Z7042 u74 74),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5228 u112 112),(R Z7766 u116 116),(R u71 Z1161 71)⟩,⟨Z2136,(R Z5697 u127 127),Z2136,Z2136⟩,⟨(R u121 Z3058 121),Z6484,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z453 12),Z4543,(R (R Z7172 u74 74) u116 116),(R u12 Z453 12)⟩,⟨Z1461,Z5328,Z1461,Z1461⟩,⟨Z2282,(R Z5779 u117 117),Z2282,Z2282⟩,⟨Z3447,(R (R Z6745 u4 4) u74 74),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z710 7),(R Z4708 u127 127),Z7408,(R u7 Z710 7)⟩,⟨Z1755,(R (R Z5427 u91 91) u117 117),Z1755,Z1755⟩,⟨(R Z2610 u116 116),(R Z5856 u127 127),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3689,(R Z6830 u4 4),Z3689,Z3689⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5008 u117 117),(R Z7566 u116 116),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5537,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2850,Z6192,Z2850,Z2850⟩,⟨Z3875,Z6909,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4116,Z6942,(R u65 Z22 65)⟩,⟨Z1046,(R (R Z5035 u109 109) u127 127),(R Z7613 u104 104),Z1046⟩,⟨(R Z1973 u104 104),(R (R Z5565 u109 109) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6284,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z296,(R Z4360 u91 91),(R Z7078 u74 74),Z296⟩,⟨(R Z1231 u84 84),Z5272,(R Z7826 u104 104),(R Z1231 u84 84)⟩,⟨Z2212,Z5723,Z2212,Z2212⟩,⟨(R u64 Z3221 64),(R Z6596 u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u12 Z556 12),Z4598,Z7224,(R u12 Z556 12)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5376,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2413,Z5802,Z2413,Z2413⟩,⟨Z3531,(R (R Z6774 u4 4) u104 104),Z3531,Z3531⟩⟩,⟨⟨Z758,Z4931,Z7483,Z758⟩,⟨Z1799,(R Z5468 u91 91),Z1799,Z1799⟩,⟨(R Z2661 u116 116),(R Z5976 u4 4),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3752,(R (R Z6854 u4 4) u116 116),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4251 u127 127),Z6975,(R u1 Z42 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5055 u127 127),Z7637,(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z5654,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2954 121),Z6362,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4408 u117 117),(R Z7098 u74 74),(R u71 Z331 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5291 u109 109) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2236,Z5744,Z2236,Z2236⟩,⟨Z3328,(R Z6704 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z625,(R Z4644 u109 109),Z7266,Z625⟩,⟨(R u65 Z1694 65),(R Z5394 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2464 64),(R (R (R Z5822 u109 109) u112 112) u127 127),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3579,(R Z6796 u4 4),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z853 65),(R Z4951 u127 127),(R Z7510 u116 116),(R u65 Z853 65)⟩,⟨Z1829,(R (R (R Z5487 u91 91) u109 109) u127 127),Z1829,Z1829⟩,⟨Z2678,Z6036,Z2678,Z2678⟩,⟨Z3801,(R (R Z6872 u4 4) u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4287 u112 112),Z7015,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R (R Z5214 u91 91) u109 109),Z7737,Z1129⟩,⟨Z2055,(R Z5684 u109 109),Z2055,Z2055⟩,⟨(R u57 Z3019 57),Z6428,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4499 u117 117),(R (R Z7147 u74 74) u104 104),(R Z386 u104 104)⟩,⟨(R u12 Z1397 12),(R Z5311 u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2254,(R Z5762 u109 109),Z2254,Z2254⟩,⟨Z3390,(R (R Z6731 u4 4) u74 74),Z3390,Z3390⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4671 u112 112) u127 127),Z7295,(R (R Z678 u30 30) u46 46)⟩,⟨Z1738,(R (R Z5414 u117 117) u127 127),Z1738,Z1738⟩,⟨Z2564,(R (R Z5843 u112 112) u117 117),Z2564,Z2564⟩,⟨Z3647,(R Z6814 u4 4),Z3647,Z3647⟩⟩,⟨⟨(R Z912 u84 84),(R Z4972 u112 112),Z7542,(R Z912 u84 84)⟩,⟨Z1871,(R (R Z5504 u91 91) u117 117),Z1871,Z1871⟩,⟨(R u126 Z2812 126),(R Z6120 u74 74),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3840,(R Z6892 u74 74),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4323 u91 91),(R Z7049 u74 74),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),Z5247,(R Z7782 u104 104),(R u71 Z1169 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5701 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3091,Z6500,Z3091,Z3091⟩⟩,⟨⟨Z493,(R Z4559 u109 109),Z7185,Z493⟩,⟨Z1484,(R Z5336 u117 117),Z1484,Z1484⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z5785 u117 117) u127 127),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3458,(R Z6749 u4 4),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4718 u117 117) u127 127),Z7419,(R u7 Z719 7)⟩,⟨Z1759,(R Z5443 u91 91),Z1759,Z1759⟩,⟨Z2619,(R Z5861 u127 127),Z2619,Z2619⟩,⟨Z3707,(R Z6835 u4 4),Z3707,Z3707⟩⟩,⟨⟨(R u20 Z974 20),Z5015,(R Z7583 u104 104),(R u20 Z974 20)⟩,⟨Z1928,(R Z5544 u112 112),Z1928,Z1928⟩,⟨(R (R Z2872 u117 117) u127 127),Z6212,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4063 u91 91),(R Z6915 u116 116),(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4083,Z6926,(R u1 Z6 1)⟩,⟨(R u20 Z983 20),(R Z5021 u109 109),Z7591,(R u20 Z983 20)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5551 u109 109),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6236,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z269,(R Z4334 u91 91),(R Z7056 u74 74),Z269⟩,⟨Z1177,Z5256,(R Z7803 u104 104),Z1177⟩,⟨Z2183,(R Z5706 u127 127),Z2183,Z2183⟩,⟨(R Z3120 u128 128),Z6532,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z519,Z4570,Z7205,Z519⟩,⟨(R Z1498 u94 94),(R Z5362 u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5790 u109 109),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3505,(R Z6756 u4 4),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z733 71),(R Z4731 u127 127),(R Z7439 u104 104),(R u71 Z733 71)⟩,⟨Z1764,(R Z5454 u91 91),Z1764,Z1764⟩,⟨Z2634,(R Z5867 u127 127),Z2634,Z2634⟩,⟨Z3715,(R Z6841 u4 4),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4211,Z6952,(R u65 Z27 65)⟩,⟨(R Z1072 u117 117),(R Z5040 u112 112),Z7622,(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),(R Z5570 u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),Z6304,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4380,(R Z7085 u74 74),(R u71 Z319 71)⟩,⟨(R u121 Z1268 121),(R Z5278 u112 112),(R (R Z7835 u104 104) u116 116),(R u121 Z1268 121)⟩,⟨Z2219,(R (R Z5731 u109 109) u127 127),Z2219,Z2219⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6644,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u12 (R Z567 u4 4) 12),(R Z4618 u127 127),Z7241,(R u12 (R Z567 u4 4) 12)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5382 u109 109),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),(R Z5810 u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3550,(R Z6782 u4 4),Z3550,Z3550⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z4938,Z7491,(R (R Z806 u76 76) u112 112)⟩,⟨Z1814,(R (R Z5474 u91 91) u112 112),Z1814,Z1814⟩,⟨Z2667,(R Z5996 u4 4),Z2667,Z2667⟩,⟨Z3760,(R Z6859 u4 4),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4260,(R Z6980 u116 116),(R u65 Z64 65)⟩,⟨Z1109,Z5198,(R Z7673 u104 104),Z1109⟩,⟨(R Z2024 u104 104),Z5661,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2959 121),(R Z6382 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4474,(R Z7108 u74 74),(R u7 Z337 7)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5296 u112 112),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2241,Z5750,Z2241,Z2241⟩,⟨Z3372,(R Z6716 u4 4),Z3372,Z3372⟩⟩,⟨⟨Z646,(R Z4654 u112 112),(R Z7278 u104 104),Z646⟩,⟨(R u65 Z1703 65),(R (R Z5399 u112 112) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),(R Z5829 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,(R Z6802 u4 4),Z3596,Z3596⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4959 u91 91) u112 112),Z7518,(R u20 Z877 20)⟩,⟨(R Z1843 u4 4),(R (R Z5492 u91 91) u112 112),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2683,Z6056,Z2683,Z2683⟩,⟨Z3809,(R (R Z6879 u4 4) u116 116),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4299 u117 117),(R (R Z7029 u104 104) u116 116),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),(R Z5219 u91 91),Z7747,(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R (R Z5689 u112 112) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3030 57),Z6452,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4520,(R (R Z7161 u74 74) u116 116),(R u65 Z424 65)⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z5318 u91 91),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2259,(R (R Z5770 u112 112) u117 117),Z2259,Z2259⟩,⟨Z3433,(R (R Z6737 u4 4) u74 74),Z3433,Z3433⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4691 u127 127),Z7309,(R (R Z699 u74 74) u94 94)⟩,⟨Z1746,(R Z5420 u91 91),Z1746,Z1746⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z5848 u112 112) u117 117),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3666,(R Z6820 u4 4),Z3666,Z3666⟩⟩,⟨⟨Z917,(R Z4995 u112 112),(R Z7550 u116 116),Z917⟩,⟨Z1893,Z5522,Z1893,Z1893⟩,⟨(R Z2821 u117 117),(R Z6160 u74 74),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3860,(R Z6897 u74 74),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4091 u109 109),Z6933,(R u1 Z15 1)⟩,⟨(R u20 (R Z994 u4 4) 20),Z5026,(R Z7595 u116 116),(R u20 (R Z994 u4 4) 20)⟩,⟨Z1957,Z5557,Z1957,Z1957⟩,⟨(R u64 Z2886 64),Z6252,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z288,(R (R Z4343 u91 91) u112 112),(R (R Z7066 u74 74) u116 116),Z288⟩,⟨(R u96 Z1210 96),Z5262,(R Z7818 u104 104),(R u96 Z1210 96)⟩,⟨(R Z2188 u74 74),Z5714,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u126 Z3197 126),Z6568,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4587 u127 127),Z7212,(R (R Z543 u76 76) u91 91)⟩,⟨Z1566,(R Z5366 u112 112),Z1566,Z1566⟩,⟨(R u126 Z2394 126),(R (R Z5795 u109 109) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3515,(R Z6760 u4 4),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z742 71),Z4923,(R Z7451 u116 116),(R u71 Z742 71)⟩,⟨Z1787,(R Z5459 u91 91),Z1787,Z1787⟩,⟨Z2652,(R (R Z5871 u117 117) u127 127),Z2652,Z2652⟩,⟨Z3722,(R (R Z6846 u4 4) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4227 u112 112),Z6956,(R u65 Z31 65)⟩,⟨Z1076,(R Z5046 u127 127),(R Z7626 u104 104),Z1076⟩,⟨(R u7 Z1990 7),(R Z5577 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),Z6328,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4388,(R Z7089 u74 74),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),Z5282,(R Z7845 u104 104),(R u121 Z1280 121)⟩,⟨Z2223,(R Z5735 u112 112),Z2223,Z2223⟩,⟨Z3318,Z6660,Z3318,Z3318⟩⟩,⟨⟨(R u12 (R Z572 u4 4) 12),(R (R Z4624 u109 109) u112 112),Z7253,(R u12 (R Z572 u4 4) 12)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5387,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z5815 u127 127),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3566,(R (R Z6788 u4 4) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z823 1),Z4943,Z7498,(R u1 Z823 1)⟩,⟨Z1818,(R Z5478 u91 91),Z1818,Z1818⟩,⟨Z2671,(R (R Z6012 u4 4) u104 104),Z2671,Z2671⟩,⟨Z3778,(R Z6863 u4 4),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4275,Z6991,(R u65 Z71 65)⟩,⟨Z1118,Z5203,(R Z7695 u116 116),Z1118⟩,⟨Z2043,Z5670,Z2043,Z2043⟩,⟨(R u121 Z2963 121),Z6400,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4483 u109 109),(R Z7130 u74 74),(R u7 Z344 7)⟩,⟨Z1349,(R Z5302 u127 127),Z1349,Z1349⟩,⟨Z2245,(R Z5754 u112 112),Z2245,Z2245⟩,⟨Z3378,(R Z6720 u4 4),Z3378,Z3378⟩⟩,⟨⟨(R Z651 u109 109),(R Z4663 u112 112),(R (R Z7285 u104 104) u116 116),(R Z651 u109 109)⟩,⟨Z1723,(R Z5404 u117 117),Z1723,Z1723⟩,⟨(R u121 Z2541 121),(R (R Z5836 u109 109) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R Z6806 u4 4),Z3620,Z3620⟩⟩,⟨⟨Z897,(R Z4964 u91 91),Z7528,Z897⟩,⟨Z1853,(R Z5496 u91 91),Z1853,Z1853⟩,⟨Z2735,(R Z6084 u104 104),Z2735,Z2735⟩,⟨Z3824,(R Z6884 u74 74),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4306,(R Z7039 u74 74),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z5224,(R (R Z7761 u104 104) u116 116),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),Z5693,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3034 57),Z6468,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4531,(R (R Z7168 u74 74) u116 116),(R u65 Z431 65)⟩,⟨(R u96 Z1433 96),(R Z5324 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2270,Z5776,Z2270,Z2270⟩,⟨Z3443,(R (R Z6741 u4 4) u74 74),Z3443,Z3443⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4704,Z7398,(R (R Z704 u74 74) u94 94)⟩,⟨Z1752,(R (R Z5424 u91 91) u112 112),Z1752,Z1752⟩,⟨Z2605,(R (R Z5852 u112 112) u127 127),Z2605,Z2605⟩,⟨Z3674,(R Z6825 u4 4),Z3674,Z3674⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z5000,(R (R Z7559 u104 104) u116 116),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1919 u109 109),(R Z5531 u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2830,Z6180,Z2830,Z2830⟩,⟨Z3864,Z6903,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4102,Z6938,(R u65 Z19 65)⟩,⟨Z1032,(R Z5031 u109 109),(R Z7603 u116 116),Z1032⟩,⟨Z1969,(R (R Z5562 u109 109) u117 117),Z1969,Z1969⟩,⟨(R u64 Z2898 64),Z6268,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z293,(R (R Z4354 u91 91) u117 117),(R Z7072 u74 74),Z293⟩,⟨(R u96 Z1223 96),Z5268,(R Z7823 u104 104),(R u96 Z1223 96)⟩,⟨Z2198,Z5719,Z2198,Z2198⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6584 u104 104),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4594 u112 112),Z7220,(R u12 Z550 12)⟩,⟨(R Z1578 u32 32),Z5373,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2404,(R Z5799 u112 112),Z2404,Z2404⟩,⟨Z3525,(R Z6768 u4 4),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z749 71),Z4928,(R Z7477 u116 116),(R u71 Z749 71)⟩,⟨Z1792,(R (R Z5465 u91 91) u109 109),Z1792,Z1792⟩,⟨Z2658,(R Z5964 u4 4),Z2658,Z2658⟩,⟨Z3738,(R (R Z6851 u4 4) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z35,(R Z4239 u117 117),Z6965,Z35⟩,⟨Z1088,(R Z5051 u117 117),Z7631,Z1088⟩,⟨(R u7 Z1996 7),(R (R Z5583 u117 117) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2951 121),Z6352,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4396 u112 112),(R (R Z7093 u74 74) u116 116),(R u71 Z328 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5287 u109 109),Z7850,(R (R Z1310 u30 30) u58 58)⟩,⟨Z2232,Z5740,Z2232,Z2232⟩,⟨Z3323,(R Z6680 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z618,(R (R Z4633 u109 109) u117 117),Z7261,Z618⟩,⟨(R u1 Z1672 1),(R Z5391 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,(R (R (R Z5819 u109 109) u112 112) u117 117),Z2461,Z2461⟩,⟨Z3572,(R Z6793 u4 4),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z847 65),Z4947,Z7506,(R u65 Z847 65)⟩,⟨Z1823,(R (R Z5482 u91 91) u109 109),Z1823,Z1823⟩,⟨(R u20 Z2675 20),(R Z6028 u4 4),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3784,(R (R Z6867 u4 4) u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4283 u109 109),(R Z6999 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5210 u91 91),(R Z7728 u116 116),(R Z1126 u94 94)⟩,⟨Z2052,Z5678,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6412,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4490,(R Z7136 u74 74),(R u71 Z365 71)⟩,⟨Z1365,(R Z5307 u117 117),Z1365,Z1365⟩,⟨(R u12 Z2251 12),Z5759,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3385,(R (R Z6726 u4 4) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z657,(R Z4668 u112 112),(R Z7292 u116 116),Z657⟩,⟨Z1729,(R Z5408 u117 117),Z1729,Z1729⟩,⟨(R Z2556 u117 117),(R Z5840 u112 112),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3642,(R Z6811 u4 4),Z3642,Z3642⟩⟩,⟨⟨Z909,Z4969,Z7539,Z909⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5500 u91 91),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6108 u74 74),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3835,(R Z6889 u74 74),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4315 u91 91),(R Z7043 u74 74),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),Z5229,Z7767,(R u71 Z1163 71)⟩,⟨Z2151,(R Z5698 u117 117),Z2151,Z2151⟩,⟨Z3071,(R Z6488 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z456 12),Z4548,Z7173,(R u12 Z456 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5330,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2290 u76 76) u112 112),Z5780,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3449,(R (R (R Z6746 u4 4) u74 74) u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z713 7),(R Z4711 u117 117),(R Z7409 u116 116),(R u7 Z713 7)⟩,⟨Z1756,(R Z5428 u91 91),Z1756,Z1756⟩,⟨Z2611,(R Z5858 u117 117),Z2611,Z2611⟩,⟨Z3690,(R Z6832 u4 4),Z3690,Z3690⟩⟩,⟨⟨(R Z969 u91 91),(R Z5011 u127 127),Z7568,(R Z969 u91 91)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5538 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2851,Z6196,Z2851,Z2851⟩,⟨Z3881,Z6911,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4191,Z6946,(R u65 Z23 65)⟩,⟨Z1049,(R Z5036 u112 112),Z7614,Z1049⟩,⟨(R Z1974 u104 104),(R Z5566 u112 112),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6288 u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z297,(R (R Z4366 u91 91) u127 127),(R (R Z7080 u74 74) u116 116),Z297⟩,⟨Z1235,Z5274,(R Z7828 u116 116),Z1235⟩,⟨Z2213,(R Z5724 u127 127),Z2213,Z2213⟩,⟨Z3231,Z6600,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z558 12),Z4602,(R Z7225 u116 116),(R u12 Z558 12)⟩,⟨(R u96 Z1637 96),Z5377,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2414,(R Z5803 u117 117),Z2414,Z2414⟩,⟨Z3533,(R Z6775 u4 4),Z3533,Z3533⟩⟩,⟨⟨(R u12 Z771 12),Z4934,(R Z7484 u116 116),(R u12 Z771 12)⟩,⟨Z1802,(R (R Z5469 u91 91) u117 117),Z1802,Z1802⟩,⟨(R Z2662 u116 116),(R Z5980 u4 4),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3754,(R Z6855 u4 4),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4252 u127 127),Z6976,(R u1 Z43 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5056 u127 127),(R Z7638 u104 104),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z5655 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z6364,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4411,(R (R Z7102 u74 74) u104 104),(R u71 Z332 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5292 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2237,Z5745,Z2237,Z2237⟩,⟨Z3333,Z6708,Z3333,Z3333⟩⟩,⟨⟨Z626,(R (R Z4645 u109 109) u127 127),(R Z7267 u104 104),Z626⟩,⟨(R u65 Z1695 65),(R Z5395 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u64 Z2471 64),(R Z5823 u109 109),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3589,(R Z6797 u4 4),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z854 65),(R Z4952 u91 91),Z7512,(R u65 Z854 65)⟩,⟨Z1830,(R (R Z5488 u91 91) u112 112),Z1830,Z1830⟩,⟨(R u20 Z2679 20),Z6040,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3803,(R (R Z6874 u4 4) u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4288 u112 112),(R Z7020 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5215 u91 91) u112 112),Z7738,(R u7 Z1132 7)⟩,⟨Z2056,(R Z5685 u109 109),Z2056,Z2056⟩,⟨(R u57 Z3020 57),(R Z6432 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,(R Z4500 u117 117),(R Z7148 u74 74),Z387⟩,⟨Z1398,(R Z5312 u127 127),Z1398,Z1398⟩,⟨(R u12 Z2255 12),(R Z5765 u109 109),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3415,(R (R Z6732 u4 4) u74 74),Z3415,Z3415⟩⟩,⟨⟨Z680,(R (R Z4672 u112 112) u127 127),Z7298,Z680⟩,⟨Z1740,Z5415,Z1740,Z1740⟩,⟨Z2576,(R Z5844 u112 112),Z2576,Z2576⟩,⟨Z3649,(R Z6815 u4 4),Z3649,Z3649⟩⟩,⟨⟨(R Z913 u84 84),(R Z4975 u117 117),Z7543,(R Z913 u84 84)⟩,⟨Z1873,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1873,Z1873⟩,⟨(R u126 Z2813 126),(R Z6124 u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3841,(R Z6893 u74 74),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z247,(R Z4328 u91 91),(R Z7050 u74 74),Z247⟩,⟨(R u71 Z1171 71),Z5248,(R Z7792 u116 116),(R u71 Z1171 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5702 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3095 u58 58),Z6512,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4560 u109 109),(R Z7186 u116 116),(R u12 Z497 12)⟩,⟨Z1487,Z5353,Z1487,Z1487⟩,⟨(R (R Z2294 u76 76) u112 112),Z5786,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3471,(R Z6750 u4 4),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4719 u117 117) u127 127),(R Z7421 u116 116),(R u7 Z720 7)⟩,⟨Z1760,(R (R Z5447 u91 91) u112 112),Z1760,Z1760⟩,⟨Z2620,(R Z5862 u127 127),Z2620,Z2620⟩,⟨Z3708,(R Z6836 u4 4),Z3708,Z3708⟩⟩,⟨⟨(R u20 Z975 20),Z5016,(R Z7586 u116 116),(R u20 Z975 20)⟩,⟨Z1931,Z5546,Z1931,Z1931⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6216 u104 104),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4064 u91 91),Z6918,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4084,(R Z6927 u104 104),(R u1 Z7 1)⟩,⟨(R u20 Z985 20),(R Z5022 u112 112),(R Z7592 u104 104),(R u20 Z985 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5552 u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2878,Z6240,Z2878,Z2878⟩⟩,⟨⟨Z270,(R (R Z4339 u91 91) u109 109),(R Z7059 u74 74),Z270⟩,⟨Z1182,(R Z5257 u127 127),(R Z7808 u104 104),Z1182⟩,⟨(R Z2185 u74 74),(R Z5707 u127 127),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3121 u116 116),Z6536,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z532,(R Z4575 u117 117),Z7206,Z532⟩,⟨Z1499,Z5363,Z1499,Z1499⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5791 u109 109),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3508,(R Z6757 u4 4),Z3508,Z3508⟩⟩,⟨⟨(R u71 Z736 71),(R Z4732 u127 127),Z7440,(R u71 Z736 71)⟩,⟨Z1765,(R Z5455 u91 91),Z1765,Z1765⟩,⟨Z2635,(R Z5868 u127 127),Z2635,Z2635⟩,⟨Z3716,(R (R Z6843 u4 4) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4216,Z6953,(R u65 Z28 65)⟩,⟨(R Z1073 u117 117),(R (R Z5041 u112 112) u127 127),(R Z7623 u104 104),(R Z1073 u117 117)⟩,⟨(R u7 Z1984 7),(R (R Z5571 u112 112) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),Z6308,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4383,(R Z7086 u74 74),(R u71 Z320 71)⟩,⟨(R u121 Z1270 121),Z5279,(R Z7840 u116 116),(R u121 Z1270 121)⟩,⟨Z2220,(R Z5732 u112 112),Z2220,Z2220⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6648 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4619 u127 127),(R Z7243 u104 104),(R u12 Z569 12)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5383 u112 112),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z5811 u117 117),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3551,(R Z6783 u4 4),Z3551,Z3551⟩⟩,⟨⟨Z811,Z4940,Z7492,Z811⟩,⟨Z1815,(R Z5475 u91 91),Z1815,Z1815⟩,⟨Z2668,(R Z6000 u4 4),Z2668,Z2668⟩,⟨Z3763,(R Z6860 u4 4),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4266,Z6986,(R u65 Z65 65)⟩,⟨Z1112,Z5199,Z7675,Z1112⟩,⟨Z2031,(R Z5662 u127 127),Z2031,Z2031⟩,⟨(R u121 Z2960 121),(R Z6384 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4475,(R (R Z7113 u74 74) u104 104),(R u7 Z338 7)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z5297 u112 112) u127 127),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2242,(R Z5751 u127 127),Z2242,Z2242⟩,⟨Z3373,(R Z6717 u4 4),Z3373,Z3373⟩⟩,⟨⟨(R Z647 u109 109),(R Z4655 u112 112),Z7279,(R Z647 u109 109)⟩,⟨(R u65 Z1704 65),(R Z5400 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),(R (R Z5831 u109 109) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3609,(R Z6803 u4 4),Z3609,Z3609⟩⟩,⟨⟨(R u20 Z879 20),(R Z4961 u91 91),(R Z7520 u116 116),(R u20 Z879 20)⟩,⟨(R Z1844 u4 4),(R (R (R Z5493 u91 91) u112 112) u127 127),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u20 Z2684 20),Z6060,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3818,(R Z6880 u4 4),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4300 u117 117),(R Z7036 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z5220 u91 91),(R Z7752 u116 116),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),(R Z5690 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3031 57),Z6456,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4523 u109 109),(R (R Z7163 u74 74) u104 104),(R u65 Z427 65)⟩,⟨(R u20 Z1409 20),(R (R Z5320 u91 91) u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u12 Z2260 12),(R Z5771 u112 112),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3437,(R (R Z6738 u4 4) u74 74),Z3437,Z3437⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4696 u117 117),Z7322,(R (R Z701 u74 74) u94 94)⟩,⟨Z1749,(R Z5421 u91 91),Z1749,Z1749⟩,⟨Z2592,(R (R (R Z5849 u112 112) u117 117) u127 127),Z2592,Z2592⟩,⟨Z3670,(R Z6821 u4 4),Z3670,Z3670⟩⟩,⟨⟨(R u20 Z922 20),Z4996,Z7554,(R u20 Z922 20)⟩,⟨Z1894,(R Z5525 u112 112),Z1894,Z1894⟩,⟨Z2825,(R Z6168 u74 74),Z2825,Z2825⟩,⟨Z3861,(R Z6898 u74 74),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4092 u109 109),Z6934,(R u1 Z16 1)⟩,⟨(R u20 (R Z995 u4 4) 20),Z5027,Z7596,(R u20 (R Z995 u4 4) 20)⟩,⟨Z1959,(R (R Z5559 u109 109) u112 112),Z1959,Z1959⟩,⟨(R u64 Z2887 64),Z6256,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z289,(R (R Z4344 u91 91) u112 112),(R Z7068 u74 74),Z289⟩,⟨Z1212,Z5265,Z7820,Z1212⟩,⟨Z2189,(R Z5716 u127 127),Z2189,Z2189⟩,⟨(R u126 Z3198 126),Z6572,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4588 u127 127),(R Z7213 u116 116),(R (R Z544 u76 76) u91 91)⟩,⟨Z1568,(R Z5369 u117 117),Z1568,Z1568⟩,⟨(R (R Z2396 u109 109) u112 112),(R Z5796 u112 112),(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3519,(R Z6761 u4 4),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z745 71),Z4925,(R Z7474 u104 104),(R u71 Z745 71)⟩,⟨Z1788,(R Z5461 u91 91),Z1788,Z1788⟩,⟨Z2655,(R Z5872 u127 127),Z2655,Z2655⟩,⟨Z3733,(R Z6847 u4 4),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4228 u112 112),(R Z6957 u116 116),(R u65 Z32 65)⟩,⟨Z1077,(R Z5047 u117 117),Z7627,Z1077⟩,⟨(R u7 Z1992 7),Z5578,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6332 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4391 u109 109),(R (R Z7090 u74 74) u104 104),(R u71 Z325 71)⟩,⟨(R Z1282 u91 91),Z5283,(R (R Z7846 u104 104) u116 116),(R Z1282 u91 91)⟩,⟨Z2224,(R Z5736 u112 112),Z2224,Z2224⟩,⟨Z3319,Z6664,Z3319,Z3319⟩⟩,⟨⟨Z599,(R Z4627 u109 109),Z7254,Z599⟩,⟨Z1659,Z5388,Z1659,Z1659⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5816 u127 127),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3568,(R Z6789 u4 4),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z840 65),(R Z4944 u109 109),(R Z7499 u116 116),(R u65 Z840 65)⟩,⟨Z1819,(R Z5479 u91 91),Z1819,Z1819⟩,⟨Z2672,(R Z6016 u4 4),Z2672,Z2672⟩,⟨Z3780,(R (R Z6864 u4 4) u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4276,Z6993,(R Z87 u74 74)⟩,⟨Z1121,Z5205,(R Z7723 u104 104),Z1121⟩,⟨Z2044,(R Z5671 u127 127),Z2044,Z2044⟩,⟨(R u121 Z2964 121),Z6404,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4484 u109 109),(R (R Z7132 u74 74) u104 104),(R u71 Z361 71)⟩,⟨Z1358,(R Z5303 u117 117),Z1358,Z1358⟩,⟨(R u12 Z2246 12),Z5755,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3380,(R Z6723 u4 4),Z3380,Z3380⟩⟩,⟨⟨Z652,(R Z4664 u112 112),Z7287,Z652⟩,⟨Z1724,Z5405,Z1724,Z1724⟩,⟨(R u121 Z2542 121),(R (R Z5837 u109 109) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,(R Z6807 u4 4),Z3632,Z3632⟩⟩,⟨⟨Z899,(R (R Z4965 u91 91) u127 127),(R Z7529 u116 116),Z899⟩,⟨Z1859,(R Z5497 u91 91),Z1859,Z1859⟩,⟨(R (R Z2740 u54 54) u61 61),Z6092,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3825,(R Z6886 u74 74),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4310 u127 127),(R Z7040 u74 74),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z5225,(R Z7762 u104 104),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),Z5695,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3046 121),Z6472,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z436 u74 74),Z4534,(R Z7169 u74 74),(R Z436 u74 74)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R Z5325 u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨Z2271,Z5777,Z2271,Z2271⟩,⟨Z3445,(R (R (R Z6743 u4 4) u74 74) u104 104),Z3445,Z3445⟩⟩,⟨⟨Z705,(R Z4706 u127 127),Z7400,Z705⟩,⟨Z1753,(R Z5425 u91 91),Z1753,Z1753⟩,⟨(R Z2607 u116 116),Z5854,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3675,(R (R Z6827 u4 4) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R Z966 u84 84),(R Z5001 u127 127),Z7561,(R Z966 u84 84)⟩,⟨(R Z1920 u117 117),(R Z5534 u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2836,Z6184,Z2836,Z2836⟩,⟨Z3866,Z6904,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4104,Z6940,(R u65 Z20 65)⟩,⟨Z1038,(R (R Z5032 u109 109) u117 117),Z7608,Z1038⟩,⟨(R Z1971 u104 104),(R Z5563 u109 109),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2908,Z6272,Z2908,Z2908⟩⟩,⟨⟨Z294,(R (R Z4355 u91 91) u117 117),(R Z7073 u74 74),Z294⟩,⟨Z1224,(R Z5270 u112 112),(R Z7824 u104 104),Z1224⟩,⟨Z2207,Z5720,Z2207,Z2207⟩,⟨(R u64 Z3219 64),Z6588,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u12 Z552 12),(R Z4595 u112 112),(R Z7222 u104 104),(R u12 Z552 12)⟩,⟨(R u96 Z1581 96),(R Z5374 u109 109),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2407,(R Z5800 u112 112),Z2407,Z2407⟩,⟨Z3527,(R Z6771 u4 4),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z751 71),(R Z4929 u109 109),(R Z7480 u104 104),(R u71 Z751 71)⟩,⟨Z1796,(R (R Z5466 u91 91) u112 112),Z1796,Z1796⟩,⟨Z2659,(R Z5968 u4 4),Z2659,Z2659⟩,⟨Z3739,(R Z6852 u4 4),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4243,(R Z6969 u116 116),(R u1 Z40 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5053 u117 117) u127 127),(R Z7632 u116 116),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z5585 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2952 121),Z6356,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4404,(R Z7095 u74 74),(R u71 Z329 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5288 u109 109) u117 117),(R Z7851 u116 116),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2233,Z5741,Z2233,Z2233⟩,⟨Z3324,(R Z6688 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z620,(R (R Z4635 u109 109) u117 117),Z7262,Z620⟩,⟨(R u65 Z1689 65),(R Z5392 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2462 64),(R (R Z5820 u109 109) u112 112),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3574,(R Z6794 u4 4),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z849 65),Z4949,(R Z7507 u104 104),(R u65 Z849 65)⟩,⟨Z1824,(R (R Z5483 u91 91) u109 109),Z1824,Z1824⟩,⟨(R u20 Z2676 20),(R Z6030 u74 74),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3787,(R Z6868 u4 4),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4284 u109 109),Z7000,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5212 u91 91),Z7729,(R Z1127 u94 94)⟩,⟨Z2053,(R Z5679 u127 127),Z2053,Z2053⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6416,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4494,(R Z7141 u74 74),(R u71 Z366 71)⟩,⟨Z1394,(R (R Z5309 u117 117) u127 127),Z1394,Z1394⟩,⟨(R u12 Z2252 12),(R Z5760 u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3386,(R Z6727 u4 4),Z3386,Z3386⟩⟩,⟨⟨Z663,(R (R Z4669 u112 112) u127 127),Z7293,Z663⟩,⟨Z1734,Z5409,Z1734,Z1734⟩,⟨Z2560,(R Z5841 u112 112),Z2560,Z2560⟩,⟨Z3644,(R Z6812 u4 4),Z3644,Z3644⟩⟩,⟨⟨Z910,Z4970,Z7540,Z910⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5502 u91 91) u127 127),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2745 u61 61),(R Z6112 u74 74),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3837,(R Z6890 u74 74),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4316 u91 91),(R Z7046 u74 74),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5231 u117 117),(R Z7768 u116 116),(R u71 Z1165 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5699,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 Z3088 64),Z6492,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z459,(R Z4551 u127 127),Z7174,Z459⟩,⟨(R (R Z1470 u30 30) u61 61),Z5331,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z5782 u127 127),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3454,(R (R Z6747 u4 4) u74 74),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z714 7),(R Z4715 u117 117),Z7412,(R u7 Z714 7)⟩,⟨Z1757,(R Z5429 u91 91),Z1757,Z1757⟩,⟨(R Z2612 u116 116),(R (R Z5859 u117 117) u127 127),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3691,(R Z6833 u4 4),Z3691,Z3691⟩⟩,⟨⟨(R u20 Z971 20),Z5012,(R Z7576 u116 116),(R u20 Z971 20)⟩,⟨Z1924,Z5540,Z1924,Z1924⟩,⟨Z2857,Z6200,Z2857,Z2857⟩,⟨Z3886,(R Z6912 u104 104),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4192,Z6947,(R u65 Z24 65)⟩,⟨Z1051,(R Z5037 u112 112),Z7615,Z1051⟩,⟨Z1975,(R Z5567 u112 112),Z1975,Z1975⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6292,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z298,(R (R Z4367 u91 91) u127 127),(R Z7082 u74 74),Z298⟩,⟨(R u57 Z1239 57),Z5275,(R Z7830 u116 116),(R u57 Z1239 57)⟩,⟨Z2214,(R (R Z5725 u109 109) u112 112),Z2214,Z2214⟩,⟨(R Z3237 u61 61),Z6608,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u12 Z559 12),Z4604,Z7226,(R u12 Z559 12)⟩,⟨(R u96 Z1638 96),Z5379,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2423,Z5804,Z2423,Z2423⟩,⟨Z3534,(R (R Z6777 u4 4) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R Z782 u32 32),Z4935,(R Z7486 u116 116),(R Z782 u32 32)⟩,⟨Z1805,(R Z5470 u91 91),Z1805,Z1805⟩,⟨(R Z2663 u116 116),(R Z5984 u4 4),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3756,(R Z6856 u4 4),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4254 u91 91),(R Z6977 u104 104),(R u1 Z44 1)⟩,⟨Z1103,(R Z5193 u91 91),Z7639,Z1103⟩,⟨(R u71 Z2021 71),(R Z5656 u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),Z6368,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4416,(R Z7103 u74 74),(R u71 Z333 71)⟩,⟨Z1316,(R Z5293 u112 112),Z1316,Z1316⟩,⟨Z2238,(R Z5746 u127 127),Z2238,Z2238⟩,⟨Z3337,(R Z6712 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z628,(R (R Z4646 u109 109) u127 127),(R Z7270 u116 116),Z628⟩,⟨(R u65 Z1698 65),(R (R Z5396 u109 109) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,(R Z5825 u109 109),Z2472,Z2472⟩,⟨Z3593,(R Z6799 u4 4),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z856 65),(R Z4955 u91 91),Z7514,(R u65 Z856 65)⟩,⟨Z1832,(R (R Z5489 u91 91) u112 112),Z1832,Z1832⟩,⟨Z2680,Z6044,Z2680,Z2680⟩,⟨Z3805,(R (R Z6875 u4 4) u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z180,Z4291,Z7024,Z180⟩,⟨(R u7 Z1135 7),(R Z5216 u91 91),Z7742,(R u7 Z1135 7)⟩,⟨Z2083,(R (R Z5686 u109 109) u127 127),Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z6440,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4503,(R Z7154 u74 74),(R u1 Z389 1)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z5313 u91 91),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2256,(R (R Z5767 u109 109) u127 127),Z2256,Z2256⟩,⟨Z3425,(R (R Z6733 u4 4) u74 74),Z3425,Z3425⟩⟩,⟨⟨Z682,Z4676,(R Z7302 u104 104),Z682⟩,⟨Z1741,(R Z5416 u127 127),Z1741,Z1741⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5845 u112 112),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3654,(R (R Z6816 u4 4) u116 116),Z3654,Z3654⟩⟩,⟨⟨(R Z914 u84 84),Z4976,(R Z7544 u116 116),(R Z914 u84 84)⟩,⟨Z1879,(R (R Z5507 u91 91) u127 127),Z1879,Z1879⟩,⟨(R u126 Z2815 126),(R Z6128 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3854,(R Z6894 u74 74),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z259,(R Z4330 u91 91),(R (R Z7051 u74 74) u116 116),Z259⟩,⟨(R u71 Z1172 71),(R Z5251 u112 112),(R Z7798 u104 104),(R u71 Z1172 71)⟩,⟨Z2163,(R Z5703 u117 117),Z2163,Z2163⟩,⟨Z3107,(R Z6516 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u12 Z499 12),(R Z4562 u112 112),Z7193,(R u12 Z499 12)⟩,⟨(R Z1495 u94 94),(R Z5356 u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2310,(R Z5787 u127 127),Z2310,Z2310⟩,⟨Z3472,(R Z6751 u4 4),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4720 u117 117) u127 127),Z7428,(R u7 Z722 7)⟩,⟨Z1761,(R Z5449 u91 91),Z1761,Z1761⟩,⟨Z2623,(R Z5864 u117 117),Z2623,Z2623⟩,⟨Z3710,(R (R Z6837 u4 4) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u20 Z977 20),Z5018,Z7588,(R u20 Z977 20)⟩,⟨Z1937,Z5548,Z1937,Z1937⟩,⟨(R Z2874 u117 117),Z6224,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4068,Z6919,Z4068,Z4068⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4087,Z6928,(R u1 Z11 1)⟩,⟨(R u20 Z988 20),Z5023,Z7593,(R u20 Z988 20)⟩,⟨Z1955,Z5554,Z1955,Z1955⟩,⟨Z2884,Z6244,Z2884,Z2884⟩⟩,⟨⟨Z271,(R (R Z4340 u91 91) u109 109),(R (R Z7063 u74 74) u104 104),Z271⟩,⟨(R u20 Z1195 20),(R Z5260 u109 109),(R (R Z7810 u104 104) u116 116),(R u20 Z1195 20)⟩,⟨(R Z2186 u74 74),(R Z5709 u109 109),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6560,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4579,Z7208,(R (R Z540 u76 76) u91 91)⟩,⟨Z1553,Z5364,Z1553,Z1553⟩,⟨(R u126 Z2391 126),(R Z5793 u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3509,(R Z6758 u4 4),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z739 71),Z4921,(R Z7442 u116 116),(R u71 Z739 71)⟩,⟨Z1767,(R (R Z5456 u91 91) u109 109),Z1767,Z1767⟩,⟨Z2637,(R Z5869 u117 117),Z2637,Z2637⟩,⟨Z3718,(R Z6844 u4 4),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4221 u109 109),(R Z6954 u104 104),(R u65 Z29 65)⟩,⟨(R Z1074 u117 117),Z5044,(R Z7624 u104 104),(R Z1074 u117 117)⟩,⟨(R u7 Z1986 7),Z5575,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),Z6316,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4384,(R Z7087 u74 74),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),Z5280,(R Z7842 u116 116),(R u121 Z1271 121)⟩,⟨Z2221,(R Z5733 u112 112),Z2221,Z2221⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6652,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u12 (R Z570 u4 4) 12),(R Z4620 u127 127),Z7244,(R u12 (R Z570 u4 4) 12)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5384,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R Z5813 u117 117) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3563,(R Z6785 u4 4),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z814 1),Z4941,Z7493,(R u1 Z814 1)⟩,⟨Z1816,(R Z5476 u91 91),Z1816,Z1816⟩,⟨Z2669,(R Z6004 u4 4),Z2669,Z2669⟩,⟨Z3775,(R (R Z6861 u4 4) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4271,Z6988,(R u65 Z67 65)⟩,⟨Z1114,(R Z5200 u109 109),(R Z7676 u116 116),Z1114⟩,⟨Z2041,Z5663,Z2041,Z2041⟩,⟨(R u121 Z2961 121),Z6390,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4478,(R Z7124 u74 74),(R u7 Z342 7)⟩,⟨Z1346,Z5300,Z1346,Z1346⟩,⟨Z2243,(R Z5752 u127 127),Z2243,Z2243⟩,⟨Z3375,(R Z6718 u4 4),Z3375,Z3375⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4659 u112 112) u117 117),Z7280,(R Z649 u109 109)⟩,⟨Z1712,(R Z5401 u112 112),Z1712,Z1712⟩,⟨(R u57 Z2518 57),(R (R Z5832 u109 109) u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,(R (R Z6804 u4 4) u116 116),Z3611,Z3611⟩⟩,⟨⟨Z882,(R (R Z4962 u91 91) u117 117),Z7522,Z882⟩,⟨Z1846,(R Z5494 u91 91),Z1846,Z1846⟩,⟨(R u20 Z2685 20),Z6068,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z3820,(R (R Z6881 u4 4) u116 116),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4303,(R Z7037 u74 74),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z5221 u91 91) u127 127),Z7753,(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),(R Z5691 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),Z6460,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4524 u109 109),(R (R (R Z7165 u74 74) u104 104) u116 116),(R u65 Z428 65)⟩,⟨(R u12 Z1410 12),(R Z5321 u91 91),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u12 Z2261 12),(R Z5772 u112 112),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3439,(R (R Z6739 u4 4) u74 74),Z3439,Z3439⟩⟩,⟨⟨(R Z702 u94 94),Z4698,Z7329,(R Z702 u94 94)⟩,⟨Z1750,(R Z5422 u91 91),Z1750,Z1750⟩,⟨Z2593,(R Z5850 u112 112),Z2593,Z2593⟩,⟨Z3671,(R Z6822 u4 4),Z3671,Z3671⟩⟩,⟨⟨(R u20 Z926 20),Z4997,(R Z7555 u116 116),(R u20 Z926 20)⟩,⟨Z1895,Z5527,Z1895,Z1895⟩,⟨Z2826,Z6172,Z2826,Z2826⟩,⟨Z3862,(R (R Z6899 u74 74) u116 116),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4096 u112 112),Z6935,(R u1 Z17 1)⟩,⟨(R u20 (R Z996 u4 4) 20),(R Z5028 u127 127),Z7601,(R u20 (R Z996 u4 4) 20)⟩,⟨Z1960,(R Z5560 u109 109),Z1960,Z1960⟩,⟨Z2888,Z6260,Z2888,Z2888⟩⟩,⟨⟨Z290,(R Z4350 u91 91),(R Z7069 u74 74),Z290⟩,⟨(R u96 Z1217 96),Z5266,(R Z7821 u116 116),(R u96 Z1217 96)⟩,⟨Z2194,(R Z5717 u109 109),Z2194,Z2194⟩,⟨(R u126 Z3204 126),Z6576,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4590 u109 109),Z7217,(R u12 Z547 12)⟩,⟨Z1569,Z5371,Z1569,Z1569⟩,⟨Z2401,(R Z5797 u112 112),Z2401,Z2401⟩,⟨Z3522,(R (R Z6762 u4 4) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z746 71),Z4926,Z7475,(R u71 Z746 71)⟩,⟨Z1790,(R Z5462 u91 91),Z1790,Z1790⟩,⟨Z2656,(R Z5956 u4 4),Z2656,Z2656⟩,⟨Z3735,(R Z6849 u4 4),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4231,Z6958,(R u65 Z33 65)⟩,⟨Z1079,Z5048,(R Z7628 u116 116),Z1079⟩,⟨(R u7 Z1993 7),(R Z5580 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),Z6340,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4392 u109 109),(R Z7091 u74 74),(R u71 Z326 71)⟩,⟨Z1288,(R Z5284 u127 127),(R (R Z7848 u104 104) u116 116),Z1288⟩,⟨Z2225,(R (R Z5737 u112 112) u127 127),Z2225,Z2225⟩,⟨Z3320,(R Z6668 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z609,(R Z4630 u109 109),(R Z7255 u116 116),Z609⟩,⟨(R u1 Z1663 1),(R Z5389 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R (R Z5817 u109 109) u112 112),Z2459,Z2459⟩,⟨Z3569,(R Z6790 u4 4),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z843 65),(R Z4945 u112 112),Z7503,(R u65 Z843 65)⟩,⟨Z1820,(R (R Z5480 u91 91) u127 127),Z1820,Z1820⟩,⟨(R u20 Z2673 20),(R Z6020 u4 4),(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3782,(R Z6865 u4 4),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4279,Z6995,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1123 u94 94),Z5206,(R (R Z7725 u104 104) u116 116),(R Z1123 u94 94)⟩,⟨Z2047,(R Z5672 u109 109),Z2047,Z2047⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6408,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4485 u112 112),(R Z7134 u74 74),(R u71 Z362 71)⟩,⟨Z1363,Z5304,Z1363,Z1363⟩,⟨(R u12 Z2249 12),Z5756,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3382,(R Z6724 u4 4),Z3382,Z3382⟩⟩,⟨⟨Z653,(R Z4666 u112 112),(R Z7288 u116 116),Z653⟩,⟨Z1725,Z5406,Z1725,Z1725⟩,⟨(R u121 Z2547 121),(R Z5838 u112 112),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,(R Z6808 u4 4),Z3633,Z3633⟩⟩,⟨⟨Z907,Z4967,Z7531,Z907⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5498 u91 91) u127 127),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6100,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3830,(R Z6887 u74 74),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4311 u127 127),(R Z7041 u74 74),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5227 u109 109),(R Z7764 u116 116),(R u71 Z1158 71)⟩,⟨(R Z2131 u109 109),Z5696,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3047 121),(R Z6476 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4539 u117 117),(R (R Z7170 u74 74) u116 116),(R u12 Z452 12)⟩,⟨Z1447,(R (R Z5326 u91 91) u127 127),Z1447,Z1447⟩,⟨Z2276,(R Z5778 u127 127),Z2276,Z2276⟩,⟨Z3446,(R (R Z6744 u4 4) u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z707 7),(R Z4707 u127 127),Z7401,(R u7 Z707 7)⟩,⟨Z1754,(R Z5426 u91 91),Z1754,Z1754⟩,⟨(R Z2608 u116 116),Z5855,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3677,(R Z6829 u4 4),Z3677,Z3677⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z5006,(R Z7562 u116 116),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5535 u112 112),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2848,Z6188,Z2848,Z2848⟩,⟨Z3868,Z6906,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R Z6941 u104 104),(R u65 Z21 65)⟩,⟨Z1044,(R Z5033 u109 109),Z7612,Z1044⟩,⟨(R Z1972 u104 104),(R Z5564 u109 109),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6276 u104 104),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z295,(R (R Z4356 u91 91) u117 117),(R (R Z7077 u74 74) u104 104),Z295⟩,⟨(R u96 Z1228 96),Z5271,(R (R Z7825 u104 104) u116 116),(R u96 Z1228 96)⟩,⟨Z2210,Z5722,Z2210,Z2210⟩,⟨(R u64 Z3220 64),Z6592,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4596 u112 112),Z7223,(R u12 Z553 12)⟩,⟨(R u96 Z1582 96),(R Z5375 u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2412,(R (R Z5801 u112 112) u127 127),Z2412,Z2412⟩,⟨Z3530,(R Z6772 u4 4),Z3530,Z3530⟩⟩,⟨⟨Z754,(R Z4930 u112 112),(R (R Z7481 u104 104) u116 116),Z754⟩,⟨Z1797,(R Z5467 u91 91),Z1797,Z1797⟩,⟨(R Z2660 u116 116),(R Z5972 u4 4),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3741,(R Z6853 u4 4),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4248,Z6974,(R u1 Z41 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5054,Z7635,(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R Z5586 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),Z6360,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4406 u117 117),(R Z7097 u74 74),(R u71 Z330 71)⟩,⟨(R Z1312 u58 58),(R Z5290 u109 109),(R Z7852 u116 116),(R Z1312 u58 58)⟩,⟨Z2235,(R Z5742 u127 127),Z2235,Z2235⟩,⟨Z3326,Z6692,Z3326,Z3326⟩⟩,⟨⟨Z621,(R Z4639 u109 109),Z7264,Z621⟩,⟨(R u65 Z1692 65),(R (R Z5393 u109 109) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,(R (R Z5821 u109 109) u112 112),Z2463,Z2463⟩,⟨Z3575,(R Z6795 u4 4),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z851 65),Z4950,Z7508,(R u65 Z851 65)⟩,⟨Z1826,(R (R (R Z5484 u91 91) u109 109) u117 117),Z1826,Z1826⟩,⟨Z2677,(R Z6032 u74 74),Z2677,Z2677⟩,⟨Z3789,(R (R Z6869 u4 4) u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4286 u112 112),Z7003,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5213 u91 91),(R Z7732 u116 116),(R Z1128 u94 94)⟩,⟨Z2054,(R (R Z5680 u109 109) u112 112),Z2054,Z2054⟩,⟨Z3018,Z6424,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z368 71),Z4496,(R Z7146 u74 74),(R u71 Z368 71)⟩,⟨(R u20 Z1396 20),Z5310,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2253,(R (R Z5761 u109 109) u112 112),Z2253,Z2253⟩,⟨Z3388,(R (R Z6729 u4 4) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4670 u112 112) u127 127),Z7294,(R (R Z675 u30 30) u46 46)⟩,⟨Z1735,(R Z5411 u127 127),Z1735,Z1735⟩,⟨Z2563,(R (R Z5842 u112 112) u127 127),Z2563,Z2563⟩,⟨Z3645,(R (R Z6813 u4 4) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R Z911 u84 84),(R Z4971 u109 109),(R Z7541 u104 104),(R Z911 u84 84)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5503 u91 91) u117 117),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u126 Z2809 126),(R Z6116 u74 74),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3839,(R Z6891 u74 74),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4322 u91 91),(R Z7047 u74 74),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z5232,Z7772,(R u71 Z1167 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5700,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 Z3089 64),Z6496,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z465,Z4555,Z7179,Z465⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5333 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2292 u76 76),(R Z5783 u117 117),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3456,(R Z6748 u4 4),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z716 7),(R Z4716 u117 117),Z7413,(R u7 Z716 7)⟩,⟨Z1758,(R (R Z5430 u91 91) u127 127),Z1758,Z1758⟩,⟨Z2613,Z5860,Z2613,Z2613⟩,⟨Z3696,(R (R Z6834 u4 4) u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u20 Z972 20),(R Z5013 u109 109),Z7578,(R u20 Z972 20)⟩,⟨Z1925,(R Z5541 u127 127),Z1925,Z1925⟩,⟨Z2858,Z6208,Z2858,Z2858⟩,⟨Z4060,Z6914,Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4197,Z6950,(R u65 Z25 65)⟩,⟨Z1054,(R (R Z5038 u112 112) u117 117),(R Z7616 u116 116),Z1054⟩,⟨(R Z1976 u104 104),(R (R Z5568 u112 112) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6296,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4368 u91 91) u127 127),(R Z7083 u74 74),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),(R Z5276 u127 127),Z7831,(R u57 Z1242 57)⟩,⟨Z2216,(R Z5726 u109 109),Z2216,Z2216⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6632,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u12 Z562 12),(R Z4607 u117 117),Z7235,(R u12 Z562 12)⟩,⟨(R u96 Z1640 96),Z5380,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2425,(R Z5806 u127 127),Z2425,Z2425⟩,⟨Z3545,(R Z6779 u4 4),Z3545,Z3545⟩⟩,⟨⟨(R u96 Z787 96),(R Z4936 u127 127),Z7489,(R u96 Z787 96)⟩,⟨Z1808,(R (R Z5472 u91 91) u127 127),Z1808,Z1808⟩,⟨(R Z2664 u116 116),(R Z5988 u4 4),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3758,(R Z6857 u4 4),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4255 u91 91),Z6978,(R u1 Z45 1)⟩,⟨Z1105,Z5194,(R Z7641 u116 116),Z1105⟩,⟨(R u71 Z2022 71),Z5657,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z6372,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z334,(R Z4420 u127 127),(R (R Z7105 u74 74) u116 116),Z334⟩,⟨(R Z1336 u94 94),(R (R Z5294 u112 112) u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2239,(R Z5748 u117 117),Z2239,Z2239⟩,⟨Z3339,(R (R Z6713 u4 4) u74 74),Z3339,Z3339⟩⟩,⟨⟨Z631,(R (R Z4648 u109 109) u127 127),Z7275,Z631⟩,⟨(R u65 Z1700 65),(R Z5397 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2476 u46 46),(R (R Z5827 u109 109) u127 127),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3594,(R Z6800 u4 4),Z3594,Z3594⟩⟩,⟨⟨Z864,(R Z4956 u91 91),Z7516,Z864⟩,⟨Z1835,(R (R (R Z5490 u91 91) u112 112) u117 117),Z1835,Z1835⟩,⟨(R u20 Z2681 20),Z6048,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3806,(R (R (R Z6876 u4 4) u104 104) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4292,(R Z7025 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R Z5217 u91 91),(R Z7743 u104 104),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R Z5687 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),(R Z6444 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4510 u127 127),(R (R Z7158 u74 74) u104 104),(R u1 Z392 1)⟩,⟨(R u20 Z1403 20),(R Z5315 u91 91),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u12 Z2257 12),(R Z5768 u112 112),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3427,(R (R Z6734 u4 4) u74 74),Z3427,Z3427⟩⟩,⟨⟨Z687,(R Z4679 u117 117),Z7303,Z687⟩,⟨Z1743,(R Z5417 u127 127),Z1743,Z1743⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z5846 u112 112) u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3658,(R Z6817 u4 4),Z3658,Z3658⟩⟩,⟨⟨Z915,Z4991,Z7545,Z915⟩,⟨Z1885,(R (R Z5508 u91 91) u127 127),Z1885,Z1885⟩,⟨(R u126 Z2816 126),(R Z6132 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3858,(R Z6895 u74 74),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z267,(R Z4331 u91 91),(R Z7054 u74 74),Z267⟩,⟨(R u71 Z1174 71),Z5253,Z7799,(R u71 Z1174 71)⟩,⟨Z2164,(R (R Z5704 u117 117) u127 127),Z2164,Z2164⟩,⟨(R (R Z3118 u116 116) u128 128),Z6524,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4564 u112 112),Z7202,(R u12 Z500 12)⟩,⟨(R Z1496 u94 94),Z5358,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5788 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3501,(R Z6753 u4 4),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),(R Z4727 u127 127),Z7436,(R u7 Z723 7)⟩,⟨Z1762,(R Z5452 u91 91),Z1762,Z1762⟩,⟨Z2629,(R (R Z5865 u117 117) u127 127),Z2629,Z2629⟩,⟨Z3712,(R Z6838 u4 4),Z3712,Z3712⟩⟩,⟨⟨(R u20 Z979 20),Z5019,Z7589,(R u20 Z979 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5549,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6228 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4076,Z6920,Z4076,Z4076⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36414 ok36414)
