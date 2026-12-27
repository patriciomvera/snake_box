import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s36404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 7969786163542802956324) (lf 57349)) (node (lf 10671579287) (lf 900805693421453340) (lf 10671579287) (lf 10671579287)) (node (lf 5570617411) (lf 109957203279944) (lf 5570617411) (lf 5570617411)) (node (lf 1099005867797004452) (lf 6493992579054663139336) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 13490069641) (lf 3309935) (lf 111063023042628) (lf 13490069641)) (node (lf 10847144904496058220550) (lf 12885426216) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127556839325832) (lf 9150593983432754987092) (lf 127556839325832) (lf 127556839325832)) (node (lf 7315693613) (lf 8191020978444014092300) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288604689) (lf 136348770959412) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 1008900880974135340) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 666609718516678668) (lf 14295916691) (lf 14295916691)) (node (lf 2105581) (lf 6494019607249497178132) (lf 2105581) (lf 2105581))) (node (node (lf 14563942537) (lf 737287) (lf 14563942537) (lf 14563942537)) (node (lf 1531963) (lf 1117015860944044084) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 1103509463195516966) (lf 6241820749) (lf 6241820749)) (node (lf 3326231) (lf 972859988790345750) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335429) (lf 3260753) (lf 101166210383910) (lf 1335429)) (node (lf 15100813471) (lf 8265096193911231774748) (lf 15100813471) (lf 15100813471)) (node (lf 1630279) (lf 126457259802696) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 7305676339897124077576) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000834017453136398098442) (lf 3391869) (lf 1044957171689521246) (lf 81000834017453136398098442)) (node (lf 57727649128457) (lf 1026937269984591912) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162635) (lf 1117015860944044118) (lf 59928820162635) (lf 59928820162635)) (node (lf 974947) (lf 720652911562194956) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 105559156588555) (lf 12013707411) (lf 12013707411)) (node (lf 16040583343) (lf 11543593004) (lf 16040583343) (lf 16040583343)) (node (lf 1098999269653364884) (lf 1103475377126588436) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 15973728446) (lf 909808493958610964) (lf 15973728446) (lf 15973728446))) (node (node (lf 102815008792731) (lf 1117019160485757030) (lf 102815008792731) (lf 102815008792731)) (node (lf 855786745484361882) (lf 112162668904506) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321423) (lf 118759604838488) (lf 15101321423) (lf 15101321423)) (node (lf 3162407) (lf 8191210137324945391642) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3342681) (lf 7969786166841337839658) (lf 4630585349)) (node (lf 2886000675) (lf 1116978477548650524) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 1117004865827684428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500754985) (lf 891787497708224520) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 253969) (lf 1008892084880637963) (lf 999917870841004100) (lf 253969)) (node (lf 26941055131661) (lf 15301640232) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 868442) (lf 1695823) (lf 1695823)) (node (lf 134155586912434) (lf 7969786150348663422988) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 10537312403) (lf 112159514902604) (lf 10537312403) (lf 10537312403)) (node (lf 105564995944592) (lf 1008916274136809524) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287332425) (lf 1103503964563554326) (lf 53332287332425) (lf 53332287332425)) (node (lf 3350935) (lf 828753600967917590) (lf 3350935) (lf 3350935))) (node (node (lf 10478164980977407000588) (lf 1008892084880736284) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575611) (lf 12483117114) (lf 12953575611) (lf 12953575611)) (node (lf 141302345490593) (lf 1103509465343000646) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178801) (lf 101165807829024) (lf 3178801) (lf 3178801)))) (node (node (node (lf 188423) (lf 3391845) (lf 7305766433879904206896) (lf 188423)) (node (lf 29139809902597) (lf 1116987273641295912) (lf 29139809902597) (lf 29139809902597)) (node (lf 57729796874309) (lf 1117004865827848268) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117020816129425608) (lf 8560262102494514708488) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695883) (lf 11543863340) (lf 8560289168072744091736) (lf 1695883)) (node (lf 130303739125901) (lf 864785693569187884) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 134699302215688) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583256) (lf 972854491232206860) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805764245) (lf 1117009265149542484) (lf 10805764245) (lf 10805764245)) (node (lf 12819308711) (lf 116555346772020) (lf 12819308711) (lf 12819308711)) (node (lf 51133398212635) (lf 134701180813348) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162383) (lf 7969849206241004863510) (lf 3162383) (lf 3162383))) (node (node (lf 8117414157133615890572) (lf 918820090991247388) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 175926223028256) (lf 12885770304) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 630578719991365640) (lf 15369789603) (lf 15369789603)) (node (lf 3522875) (lf 972865486348484640) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548869) (lf 3260743) (lf 1044936279626416164) (lf 548869)) (node (lf 14966579351) (lf 109961632350236) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 13422477384) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 7969732104954111623176) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 221195) (lf 3391859) (lf 108863999836230) (lf 221195)) (node (lf 15503515811) (lf 1026930672914726952) (lf 15503515811) (lf 15503515811)) (node (lf 58829979623499) (lf 126458065109076) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 6493929530858903093260) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 954865384644313146) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 1008900880974168108) (lf 4228243495) (lf 4228243495)) (node (lf 51133264076869) (lf 1103469879031496716) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007261) (lf 7305703368091958116372) (lf 2007261) (lf 2007261))) (node (node (lf 972865490509791368) (lf 15033491552) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11585104751532957909018) (lf 868404) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305037) (lf 134702523875376) (lf 15101305037) (lf 15101305037)) (node (lf 3326235) (lf 8781623039076013375510) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597575) (lf 3391829) (lf 972878685722574886) (lf 1597575)) (node (lf 106113677893777) (lf 9150539909450900865052) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687899719) (lf 954875277229064268) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008828350631) (lf 7305703361494888349704) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479126669) (lf 3506557) (lf 7969885257028256448574) (lf 112710479126669)) (node (lf 90067113590792198824411146) (lf 6040502312) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 1117018059967332438) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007699) (lf 8560027917512914272268) (lf 1007699) (lf 1007699))) (node (node (lf 14161207443) (lf 918844280247222279) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605713) (lf 102260353220660) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106488855) (lf 134700107071508) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018081) (lf 8560289130689348747284) (lf 17249018081) (lf 17249018081))) (node (node (lf 711654513434574986) (lf 136348502524010) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953559213) (lf 1026922976333447226) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018385) (lf 1103500668712976446) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309863) (lf 8560027928508030550048) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3473755) (lf 891806190077001770) (lf 2483200005)) (node (lf 15235063971) (lf 125354795368476) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 13690945612) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 999873890375729160) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 385035) (lf 1116978478823964700) (lf 972886377069412422) (lf 385035)) (node (lf 59926672416805) (lf 16643981352) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747535) (lf 125359358771296) (lf 7449747535) (lf 7449747535)) (node (lf 958549) (lf 891813890684928012) (lf 958549) (lf 958549))) (node (node (lf 14295474325) (lf 13691347020) (lf 14295474325) (lf 14295474325)) (node (lf 3557187603) (lf 954875276826345524) (lf 3557187603) (lf 3557187603)) (node (lf 12691792317210438565960) (lf 1103472079396962336) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3178761) (lf 792716002353086486) (lf 3178761) (lf 3178761))) (node (node (lf 86322065875085) (lf 1116978477548240924) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575599) (lf 109964048269376) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564941984) (lf 134705073340496) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326257) (lf 7305766425083811184672) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1237127) (lf 3539301) (lf 96762392510512) (lf 1237127)) (node (lf 125905692565667) (lf 6040223784) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259970569) (lf 1026937269984608340) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930564976683) (lf 5903624713299868942348) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1433759) (lf 116557292929076) (lf 1433759) (lf 1433759)) (node (lf 103915460010125) (lf 9150485875051465343020) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553310987325458780586000) (lf 1103472077786349576) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153058410180968632) (lf 8560289126291302236172) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10805764233) (lf 123154631229526) (lf 10805764233) (lf 10805764233)) (node (lf 12819259543) (lf 123151745466420) (lf 12819259543) (lf 12819259543)) (node (lf 104576584825608357357961242) (lf 1103500666968145956) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293455) (lf 909809593067536406) (lf 3293455) (lf 3293455))) (node (node (lf 4228128799) (lf 1026906483658752028) (lf 4228128799) (lf 4228128799)) (node (lf 106115288670369) (lf 918844281186779208) (lf 106115288670369) (lf 106115288670369)) (node (lf 55531981545509) (lf 6124994647185017716744) (lf 55531981545509) (lf 55531981545509)) (node (lf 3309887) (lf 8560262115688654241824) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548875) (lf 3162443) (lf 1044925280483409956) (lf 548875)) (node (lf 10625612834976808796176) (lf 918820091930968092) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 46734412161093) (lf 13422510152) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 828753600028393480) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269899) (lf 3424633) (lf 111063023091786) (lf 1269899)) (node (lf 22542605918217) (lf 112156226453544) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455107) (lf 123151745499222) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503516619794991923246) (lf 675616915288408076) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11879587985) (lf 1026922976333217803) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 8412724198492798189612) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632900) (lf 792710508485935116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1810621) (lf 1044936278552674324) (lf 1810621) (lf 1810621))) (node (node (lf 972878685320413320) (lf 1117015861950873696) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105016045559963) (lf 7822284280641524072506) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832738461) (lf 134701986218032) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 7305631313796454940698) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3539285) (lf 891803990382641190) (lf 1335443)) (node (lf 15100813457) (lf 1035913683047989276) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 116561923440716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1044962122311188646) (lf 101164197117960) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 112711552835717) (lf 105562176487435) (lf 108857020432452) (lf 112711552835717)) (node (lf 102815948431523) (lf 704552) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793849485) (lf 136347495776342) (lf 121509793849485) (lf 121509793849485)) (node (lf 679987) (lf 7453250294686092181516) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 109957203165195) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681310224) (lf 105558888153140) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 103367511405016791359471638) (lf 1103509461987557396) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3187075) (lf 8559982887014198624278) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 774704900767809564) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 1008908577555562554) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 16442327108) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195179) (lf 7453250305681208459296) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 8781623050071129653290) (lf 10000343173)) (node (lf 12013887651) (lf 837764092583575592) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 1008918473831350348) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757367775272) (lf 7969885227341442498568) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 81605370723245044590002182) (lf 327687) (lf 8560262136579375169606) (lf 81605370723245044590002182)) (node (lf 11068532859376786292772) (lf 1008900880973856812) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6375989319) (lf 1117015860944126048) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 1044936278015803404) (lf 2007253) (lf 2007253))) (node (node (lf 1237015) (lf 116554273030155) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 1026932871938015284) (lf 12550824099) (lf 12550824099)) (node (lf 15101272277) (lf 1103500666699710496) (lf 15101272277) (lf 15101272277)) (node (lf 3293449) (lf 8781442895090918227990) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 7822194192156302082076) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564859) (lf 1008911876090413120) (lf 1564859) (lf 1564859)) (node (lf 6913040483) (lf 1103509466550960216) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 972865486348386336) (lf 3473717) (lf 3473717)))) (node (node (node (lf 40134926016521) (lf 3228009) (lf 8781541988576371720240) (lf 40134926016521)) (node (lf 1026915284114751620) (lf 864793387331960872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745161) (lf 1117009263874195540) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288176133265261412394) (lf 6493920523659648335884) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1187857) (lf 9328836660) (lf 1187857) (lf 1187857)) (node (lf 8707655931444491223180) (lf 8412634126500250615852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632368042000) (lf 134702523547656) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1007723) (lf 828750302298767380) (lf 1007723) (lf 1007723))) (node (node (lf 14563860617) (lf 1106006) (lf 14563860617) (lf 14563860617)) (node (lf 104465954128022) (lf 136347495612468) (lf 104465954128022) (lf 104465954128022)) (node (lf 1810525) (lf 1103478676869480486) (lf 1810525) (lf 1810525)) (node (lf 3227925) (lf 1071939182068793366) (lf 3227925) (lf 3227925))) (node (node (lf 6375596059) (lf 837755298638151708) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595480224) (lf 9150503904843137646664) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 107598678076773038304280644) (lf 693629113969360904) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440961) (lf 828753601907441700) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 7305703377987562766374) (lf 77978150488493595035746308)) (node (lf 10625756967207516209168) (lf 112160655638556) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 55531042086981) (lf 9150593976835685220424) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777123) (lf 7969741112153366380552) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 42334217805837) (lf 3539321) (lf 127555697705040) (lf 42334217805837)) (node (lf 57727112241161) (lf 13690830888) (lf 57727112241161) (lf 57727112241161)) (node (lf 112163810721930) (lf 1026943867054456918) (lf 112163810721930) (lf 112163810721930)) (node (lf 131407076245678) (lf 828747003226963980) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812111379) (lf 12482723851) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 1026915280154820652) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530389) (lf 1103509461450686476) (lf 119311307530389) (lf 119311307530389)) (node (lf 17181819102) (lf 1071938082557165588) (lf 17181819102) (lf 17181819102))) (node (node (lf 50031738740763) (lf 15301959780) (lf 50031738740763) (lf 50031738740763)) (node (lf 855787295844221098) (lf 918836584336949306) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690001951) (lf 16443179076) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244321) (lf 7453250302382673575962) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1089541) (lf 3490135) (lf 828759099868315690) (lf 1089541)) (node (lf 1335331) (lf 1008892084881145884) (lf 1335331) (lf 1335331)) (node (lf 127007083520195) (lf 1026932871938097228) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755045) (lf 1044936277747367944) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046280383705464964) (lf 837755301926486044) (lf 1071965570347876420) (lf 7527046280383705464964)) (node (lf 837764100167843978) (lf 737320) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 129756131049612) (lf 1117015860944044122) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007219) (lf 7010555458514021908492) (lf 2007219) (lf 2007219))) (node (node (lf 46732801122309) (lf 13422878792) (lf 46732801122309) (lf 46732801122309)) (node (lf 105564995961004) (lf 918844280247222324) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426882133) (lf 1103486372377247766) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260675) (lf 720658409120333846) (lf 3260675) (lf 3260675))) (node (node (lf 18143888187405) (lf 918820090991149084) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732417495893935505438) (lf 1026922976736215098) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025212121) (lf 134706147213380) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440941) (lf 7305703374689027883040) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 101166881570864) (lf 11074183301)) (node (lf 29139809902627) (lf 1008900880973791272) (lf 29139809902627) (lf 29139809902627)) (node (lf 57730333745223) (lf 125358016593996) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835899593) (lf 972852292208951304) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1433745) (lf 900814492802809900) (lf 1044953867785797712) (lf 1433745)) (node (lf 97318390292621) (lf 7084387488397454164012) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 136354743648356) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 1071933684510654476) (lf 2039929) (lf 2039929))) (node (node (lf 1252047977422446598) (lf 14228185172) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 11363716796102272647188) (lf 116554004594740) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101272265) (lf 1103478676735262756) (lf 15101272265) (lf 15101272265)) (node (lf 3244301) (lf 972878684648833046) (lf 3244301) (lf 3244301))) (node (node (lf 8117288054694580748428) (lf 8486276978811053899804) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564831) (lf 1116998268757950528) (lf 1564831) (lf 1564831)) (node (lf 6913024067) (lf 1103512766159634536) (lf 6913024067) (lf 6913024067)) (node (lf 3391803) (lf 7969885240535582031904) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205152082650513412) (lf 3391851) (lf 972881985465417790) (lf 9740205152082650513412)) (node (lf 1368103) (lf 102261695397928) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 14227816532) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742821) (lf 7305577262904345001996) (lf 7315742821) (lf 7315742821))) (node (node (lf 5435957261) (lf 1105972) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 954857685043019820) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 134699301863432) (lf 6107619411) (lf 6107619411)) (node (lf 1007709) (lf 8781370836397368541204) (lf 1007709) (lf 1007709))) (node (node (lf 12416360585) (lf 123151745499147) (lf 12416360585) (lf 12416360585)) (node (lf 1581241) (lf 136347495645236) (lf 1581241) (lf 1581241)) (node (lf 6241869853) (lf 134701315031078) (lf 6241869853) (lf 6241869853)) (node (lf 3211543) (lf 8781541974282720559126) (lf 3211543) (lf 3211543))) (node (node (lf 10805829787) (lf 7379562406379015110684) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 8412670170690432434248) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304034852) (lf 7305631303900850290696) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3178821) (lf 8781397866791225835556) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 8560081973902582349860) (lf 90117)) (node (lf 12819095707) (lf 8265042150715703230492) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 1008916274136924232) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260004) (lf 828752500516749320) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 900799099506311300) (lf 3342703) (lf 12348686404) (lf 900799099506311300)) (node (lf 10847144907794660253702) (lf 1116998268757737512) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1044953874296258696) (lf 1026937270387376212) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7315497005) (lf 8559955859918876213260) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 900822184887795723) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 1026915279752052780) (lf 3154468903) (lf 3154468903)) (node (lf 116562394103954) (lf 1103463281961631756) (lf 116562394103954) (lf 116562394103954)) (node (lf 2105565) (lf 8781415872393642328084) (lf 2105565) (lf 2105565))) (node (node (lf 14564139169) (lf 737291) (lf 14564139169) (lf 14564139169)) (node (lf 34638576050203) (lf 15301640244) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820701) (lf 1103512761730449446) (lf 6241820701) (lf 6241820701)) (node (lf 3162395) (lf 999881586957221910) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597573) (lf 3293521) (lf 891813892429758502) (lf 1597573)) (node (lf 10805813393) (lf 8412670146501176623132) (lf 10805813393) (lf 10805813393)) (node (lf 43435608825923) (lf 13422641224) (lf 43435608825923) (lf 43435608825923)) (node (lf 128108608413863) (lf 765686708812726280) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000834017453136196747268) (lf 3416479) (lf 1071984267011932264) (lf 81000834017453136196747268)) (node (lf 10920940892388331913224) (lf 116555346772008) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 44535388921869) (lf 1035953265466703958) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 8191075021639542636556) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 12886007872) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 1116987273641803820) (lf 1450033) (lf 1450033)) (node (lf 1098999269854716052) (lf 1103478675661520916) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 2105593) (lf 972858889278717972) (lf 2105593) (lf 2105593))) (node (node (lf 102814874558611) (lf 1106026) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559227) (lf 954865381624414266) (lf 12953559227) (lf 12953559227)) (node (lf 15101321375) (lf 134705745166440) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 891797393312874522) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 8560081977201117233194) (lf 1409392645)) (node (lf 11208532131) (lf 8412724189696705167388) (lf 11208532131) (lf 11208532131)) (node (lf 1035937878814244998) (lf 1008918473160212556) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500738633) (lf 909801896486141960) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385041) (lf 10470088732) (lf 1044953867785797700) (lf 385041)) (node (lf 24741897609229) (lf 1117018059967332392) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 136347495776346) (lf 5436465227) (lf 5436465227)) (node (lf 2007157) (lf 8560081960708442816524) (lf 2007157) (lf 2007157))) (node (node (lf 14295408787) (lf 1008918476045942860) (lf 14295408787) (lf 14295408787)) (node (lf 1466419) (lf 1026930672914726964) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 1103509462121775126) (lf 66526963769429) (lf 66526963769429)) (node (lf 3449251) (lf 6494019608349008805910) (lf 3449251) (lf 3449251))) (node (node (lf 10478164982626875768844) (lf 1026906483658653724) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12953575599) (lf 1116994970223198266) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942040) (lf 1103512763877933126) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211569) (lf 972878685319921696) (lf 3211569) (lf 3211569)))) (node (node (node (lf 319495) (lf 3424613) (lf 855780691592855600) (lf 319495)) (node (lf 55528894308389) (lf 105557411659816) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120437257) (lf 136353133035596) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080093896) (lf 8781695088973470040072) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302663) (lf 102258474123275) (lf 8781695132953935151192) (lf 1302663)) (node (lf 97318390243469) (lf 900814489514475564) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 1103458883646619656) (lf 53331750412361) (lf 53331750412361)) (node (lf 1693419988130267224) (lf 999876089399083020) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10134659209) (lf 6040502283) (lf 10134659209) (lf 10134659209)) (node (lf 12819308695) (lf 14227767348) (lf 12819308695) (lf 12819308695)) (node (lf 52232909840411) (lf 1103490771363348516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 8191210135125922136086) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 954848888547082268) (lf 1302559) (lf 1302559)) (node (lf 175926222913568) (lf 1116998268758081600) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007363) (lf 666607516205088776) (lf 15504007363) (lf 15504007363)) (node (lf 3162431) (lf 999887084515360800) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 155655) (lf 3293511) (lf 7969849213937586257956) (lf 155655)) (node (lf 14966841503) (lf 9150485866255372320796) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 1117002666804428872) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 8560027915313891016712) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 352267) (lf 3252619) (lf 972886383511928902) (lf 352267)) (node (lf 15503581351) (lf 13422362664) (lf 15503581351) (lf 15503581351)) (node (lf 99739700883462732043010058) (lf 14227947604) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 675616914483101708) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 954865381221548043) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 94565114265644) (lf 7449468967) (lf 7449468967)) (node (lf 51133264076821) (lf 1103472078054785036) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007229) (lf 8781442893991406600212) (lf 2007229) (lf 2007229))) (node (node (lf 972878685320429716) (lf 15033171979) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11585104751532957843482) (lf 136347495776308) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101304989) (lf 1103486374122078256) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 8560289131788860375062) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3424597) (lf 999900283486847014) (lf 1204363)) (node (lf 123705863938193) (lf 85767947468828) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687948871) (lf 8265096220299510841420) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 792708306576998408) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 3539325) (lf 8560262132181328658494) (lf 112711552868493)) (node (lf 90068884478223274941366282) (lf 123151745466408) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 126450951569494) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007667) (lf 828753600296828940) (lf 1007667) (lf 1007667))) (node (node (lf 12013756563) (lf 918844284475113544) (lf 12013756563) (lf 12013756563)) (node (lf 35737416572945) (lf 102261695397940) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232641372183) (lf 1103490770289606676) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018049) (lf 7010456384819777716246) (lf 17249018049) (lf 17249018049))) (node (node (lf 837756402579759242) (lf 16644104312) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12953559197) (lf 1035930175722405946) (lf 12953559197) (lf 12953559197)) (node (lf 53332690018337) (lf 1103509464806129726) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326247) (lf 828753601639006240) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 8781541985277836836906) (lf 4630683653)) (node (lf 11476983971) (lf 126454307012636) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 1117004865827717196) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196222757368004680) (lf 1044909887320522760) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 385055) (lf 9060401192) (lf 999907975236288582) (lf 385055)) (node (lf 59926672416781) (lf 864785690750517292) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302214727) (lf 9150612004428334268512) (lf 5302214727) (lf 5302214727)) (node (lf 958517) (lf 909828289194442764) (lf 958517) (lf 958517))) (node (node (lf 14295408773) (lf 1117004866834595916) (lf 14295408773) (lf 14295408773)) (node (lf 1532083) (lf 112155958018100) (lf 1532083) (lf 1532083)) (node (lf 12691900407449987481672) (lf 134702523744288) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3211529) (lf 7305703369191469744150) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230805) (lf 774704901304713244) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953575583) (lf 112163071557696) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564909216) (lf 134705744511056) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375413) (lf 855771895499833376) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1368199) (lf 3359079) (lf 972874282441408560) (lf 1368199)) (node (lf 125905692565637) (lf 123151745187880) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 1035944469373567060) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076604459) (lf 6051198665889813790732) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 116553870114827) (lf 1695903) (lf 1695903)) (node (lf 130303739076749) (lf 7822338316140471222316) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396576851988690042896) (lf 1103473177297993736) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1153058410180837560) (lf 6493929535256949604372) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12416458903) (lf 125351037157387) (lf 12416458903) (lf 12416458903)) (node (lf 12013854871) (lf 125351037157428) (lf 12013854871) (lf 12013854871)) (node (lf 104576584825608357357895706) (lf 1103509463061299236) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326223) (lf 82468741349398) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 10469408796) (lf 6375612447) (lf 6375612447)) (node (lf 7121298999747529801888) (lf 8265060189303468556360) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 59930430971973) (lf 675614715459846152) (lf 59930430971973) (lf 59930430971973)) (node (lf 3350935) (lf 8781623044573571514400) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3195211) (lf 8781695104366632828964) (lf 286739)) (node (lf 10625756950164884652048) (lf 8265060165114212745244) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55530505183301) (lf 1117002666804461640) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798918) (lf 747672309497905160) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1400971) (lf 3449251) (lf 1044946176573243466) (lf 1400971)) (node (lf 57727112241189) (lf 1008918473160097832) (lf 57727112241189) (lf 57727112241189)) (node (lf 927853687049044106) (lf 125351037190230) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1648378493358686254) (lf 8559964867118130970636) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 792721505079361672) (lf 102261695397899) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12819243183) (lf 1008900881645305900) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400632852) (lf 134702523580428) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153055660864929980) (lf 891794094777991188) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1269787) (lf 1117015860944044043) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 864793388808405050) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 1103500667773452336) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 720660608143589402) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3359063) (lf 91264834371622) (lf 1597587)) (node (lf 15101075617) (lf 85769021210652) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821735768226848774) (lf 9150539935839179931724) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071984270166769830) (lf 891813890416492552) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 112711552966797) (lf 1105931) (lf 972886377069330500) (lf 112711552966797)) (node (lf 6862972516324592599178) (lf 136347495612456) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886871693) (lf 16643981398) (lf 130305886871693) (lf 130305886871693)) (node (lf 111830139851395718072385586) (lf 8560054939110678544396) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 29139004465171) (lf 109960491647048) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751783085) (lf 1026926274868150324) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 1103472078725873686) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 6493974572352735019030) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 85765396955164) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244527) (lf 102261695660090) (lf 35738356244527) (lf 35738356244527)) (node (lf 12986944728738600517712) (lf 134704670638148) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244331) (lf 8781415878990712094752) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3342687) (lf 101166881472560) (lf 11074084997)) (node (lf 15235113123) (lf 864785690750451752) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852103) (lf 123158993305676) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835916005) (lf 8191246156226359771144) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187979) (lf 1105960) (lf 8781623065464292442182) (lf 1187979)) (node (lf 11068532857727317475340) (lf 94565113954348) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731143) (lf 136354475212896) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 7453340366678639755276) (lf 8121147495) (lf 8121147495))) (node (node (lf 1252017190627065862) (lf 1008922873824018516) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12550824083) (lf 112157300195380) (lf 12550824083) (lf 12550824083)) (node (lf 136903762026697) (lf 1103503965234642976) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326217) (lf 101165136642070) (lf 3326217) (lf 3326217))) (node (node (lf 103914654638221) (lf 774704903586414620) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325103) (lf 12885606464) (lf 12819325103) (lf 12819325103)) (node (lf 7181475939) (lf 1044953869060997208) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 999887084515262496) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740061023700435124228) (lf 3309929) (lf 8560262124484747264048) (lf 9740061023700435124228)) (node (lf 125355399856260) (lf 102260353220648) (lf 125355399856260) (lf 125355399856260)) (node (lf 99135754527527676485877828) (lf 1008922871206723668) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 109412288167125515646877738) (lf 828743704692031500) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1140957193) (lf 6040223755) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 918828889097732140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 1103486371437723656) (lf 1728595) (lf 1728595)) (node (lf 1007707) (lf 720657308803399700) (lf 1007707) (lf 1007707))) (node (node (lf 14564139159) (lf 704523) (lf 14564139159) (lf 14564139159)) (node (lf 101167016493206) (lf 123151745499188) (lf 101167016493206) (lf 101167016493206)) (node (lf 6510321755) (lf 101166210785318) (lf 6510321755) (lf 6510321755)) (node (lf 3277077) (lf 7453376400973216923670) (lf 3277077) (lf 3277077))) (node (node (lf 4228112407) (lf 8264979100320919928860) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933327044768) (lf 954873077937373256) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 107598678076773038304280612) (lf 7305604282303086018568) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506497) (lf 7305658340891777351716) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 7969786164642314584102) (lf 1106053)) (node (lf 10805829789) (lf 9150503880653881835548) (lf 10805829789) (lf 10805829789)) (node (lf 97926090784102505085681668) (lf 8486529204579442917448) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643271) (lf 8560036922513145774088) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 130854232637520) (lf 80999653353768227677749252)) (node (lf 26940786647049) (lf 116554004594728) (lf 26940786647049) (lf 26940786647049)) (node (lf 113263322349706) (lf 1035951066443415638) (lf 113263322349706) (lf 113263322349706)) (node (lf 958563) (lf 6493974566855176880140) (lf 958563) (lf 958563))) (node (node (lf 1812127763) (lf 12483387450) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 125355869110316) (lf 16040452267) (lf 16040452267)) (node (lf 1098999269854716114) (lf 1103512759985618956) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 17181819070) (lf 891794095449096212) (lf 17181819070) (lf 17181819070))) (node (node (lf 85231410240267290920763402) (lf 15436144742) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844221082) (lf 918836584605384762) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 52232909938719) (lf 134703463465030) (lf 52232909938719) (lf 52232909938719)) (node (lf 3277089) (lf 7305703371390492999706) (lf 3277089) (lf 3277089)))) (node (node (node (lf 872488965) (lf 3178841) (lf 7010555475006696325162) (lf 872488965)) (node (lf 2617548835) (lf 1026906483659063324) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 1035940071327055948) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498697) (lf 855758700554993672) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7527046286980775231620) (lf 900805696709787676) (lf 118753162035268) (lf 7527046286980775231620)) (node (lf 837765199679471754) (lf 1026943867054456872) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062970472097464460) (lf 125351439925338) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1859795) (lf 792710504794947596) (lf 1859795) (lf 1859795))) (node (node (lf 10182836931262867980292) (lf 13422362635) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 97318457409680) (lf 954873077803057204) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287348809) (lf 134700241289238) (lf 53332287348809) (lf 53332287348809)) (node (lf 3285391) (lf 7969714098252183502870) (lf 3285391) (lf 3285391))) (node (node (lf 51129505521677) (lf 954848888546983964) (lf 51129505521677) (lf 51129505521677)) (node (lf 1432179870104141854) (lf 125356808634426) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 123710025212065) (lf 134703462613062) (lf 123710025212065) (lf 123710025212065)) (node (lf 3457325) (lf 7969786161343779700768) (lf 3457325) (lf 3457325)))) (node (node (node (lf 738671712145571973) (lf 3490145) (lf 972878686393663536) (lf 738671712145571973)) (node (lf 29140078338083) (lf 1026915279751708712) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166964745) (lf 9150611993433217990732) (lf 48933166964745) (lf 48933166964745)) (node (lf 1117020816129425608) (lf 999873890375827464) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695889) (lf 94567328989228) (lf 1071975465952673872) (lf 1695889)) (node (lf 103915460059301) (lf 837764095804915756) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714443) (lf 15435907174) (lf 16040714443) (lf 16040714443)) (node (lf 66528440295513) (lf 891789697402585100) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10256777031044682629126) (lf 14227767307) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1387172460461588500) (lf 116554273030196) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711950553) (lf 792723702625468452) (lf 16711950553) (lf 16711950553)) (node (lf 3260685) (lf 1044936278686892054) (lf 3260685) (lf 3260685))) (node (node (lf 8117414157133615939732) (lf 774704904928591900) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581121) (lf 123158187999296) (lf 1581121) (lf 1581121)) (node (lf 6913024035) (lf 5460866824533992112136) (lf 6913024035) (lf 6913024035)) (node (lf 3440955) (lf 8191246169420499304480) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740205152083120300038) (lf 3441003) (lf 1044939579503476798) (lf 9740205152083120300038)) (node (lf 56628003282983) (lf 12482723880) (lf 56628003282983) (lf 56628003282983)) (node (lf 128107668906121) (lf 8412724220483030745172) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742797) (lf 7453151215494289850380) (lf 7315742797) (lf 7315742797))) (node (node (lf 2214731785) (lf 425995) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 954857686116761644) (lf 3288719403) (lf 3288719403)) (node (lf 6107586627) (lf 1103500665089097736) (lf 6107586627) (lf 6107586627)) (node (lf 893021) (lf 7969732111551181389844) (lf 893021) (lf 893021))) (node (node (lf 14563844233) (lf 123154631229530) (lf 14563844233) (lf 14563844233)) (node (lf 16711688377) (lf 1026943867054456884) (lf 16711688377) (lf 16711688377)) (node (lf 6510321749) (lf 1103490771497566246) (lf 6510321749) (lf 6510321749)) (node (lf 3227927) (lf 909809593470238742) (lf 3227927) (lf 3227927))) (node (node (lf 10805829783) (lf 7527172387765978988572) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 954873079279550536) (lf 5033730115) (lf 5033730115)) (node (lf 130307766132901) (lf 720650712538939400) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195205) (lf 828755800930730020) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 891813892295540772) (lf 155653)) (node (lf 14966579355) (lf 8412616103305648078876) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 1026930672914841672) (lf 14161600707) (lf 14161600707)) (node (lf 1099008067021611172) (lf 738665110243147784) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1138699) (lf 3482023) (lf 118759604551748) (lf 1138699)) (node (lf 10847144907794593103878) (lf 918844280247222312) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127557845983368) (lf 125358553464916) (lf 127557845983368) (lf 127557845983368)) (node (lf 15906676941) (lf 8781316788803793485836) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436219409) (lf 900822189384204346) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 11543429164) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 666609718919331852) (lf 1744981) (lf 1744981)) (node (lf 2105533) (lf 7010555462912068419604) (lf 2105533) (lf 2105533))) (node (node (lf 14564139145) (lf 1138778) (lf 14564139145) (lf 14564139145)) (node (lf 32439015923739) (lf 1117018059967332404) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241755165) (lf 1103478677137915946) (lf 6241755165) (lf 6241755165)) (node (lf 3195163) (lf 1044917583902015510) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204359) (lf 3342673) (lf 909828290939273254) (lf 1204359)) (node (lf 12953329821) (lf 954848890023739420) (lf 12953329821) (lf 12953329821)) (node (lf 47833655337027) (lf 1117002666804592712) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143526599) (lf 828759097586614280) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112709673787525) (lf 3441021) (lf 891817184522174526) (lf 112709673787525)) (node (lf 1400875) (lf 14227767336) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 125351439925334) (lf 51132458688581) (lf 51132458688581)) (node (lf 974899) (lf 8781370831999322030092) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 12885426187) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622121) (lf 136350985551916) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232775721031) (lf 134702523645972) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105569) (lf 1071938082557263892) (lf 2105569) (lf 2105569))) (node (node (lf 102815008776339) (lf 868363) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107373) (lf 954865382698156090) (lf 12685107373) (lf 12685107373)) (node (lf 123160269275294) (lf 134702925643838) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227943) (lf 891797393983979546) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 1044936280029069354) (lf 2483134469)) (node (lf 11476967587) (lf 123155772080156) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177416278150) (lf 1026932871938129996) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500738601) (lf 74772159954952) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 647185) (lf 10469212171) (lf 1044957166320730180) (lf 647185)) (node (lf 59926403964965) (lf 15435874344) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465223) (lf 16643981402) (lf 5436465223) (lf 5436465223)) (node (lf 991349) (lf 8781442889593360089100) (lf 991349) (lf 991349))) (node (node (lf 117108525670547) (lf 112159515033676) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 13422362676) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865737) (lf 1103469879971020826) (lf 66526426865737) (lf 66526426865737)) (node (lf 3514795) (lf 8781415873493153955862) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397525) (lf 85769020833820) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575583) (lf 136351925076026) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764448) (lf 1103509465611436106) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244337) (lf 1044936279357980704) (lf 3244337) (lf 3244337)))) (node (node (node (lf 581639) (lf 3457381) (lf 7969849220534656024624) (lf 581639)) (node (lf 55528894341157) (lf 109955995041832) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745221) (lf 116554273046612) (lf 57730333745221) (lf 57730333745221)) (node (lf 136355080077512) (lf 5534689831825006821388) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1433735) (lf 105557411659787) (lf 1433735) (lf 1433735)) (node (lf 130304007577765) (lf 8265042159511796252716) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 1103464381204840456) (lf 53331750395977) (lf 53331750395977)) (node (lf 136904835801273) (lf 1071933684510752780) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416376981) (lf 123154362794070) (lf 12416376981) (lf 12416376981)) (node (lf 12416508055) (lf 1117009263874179124) (lf 12416508055) (lf 12416508055)) (node (lf 50033349713947) (lf 1103492970386636836) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 8781505945485701529622) (lf 3244303) (lf 3244303))) (node (node (lf 2214846491) (lf 85767678754844) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 136352327729216) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 7305577260705321746440) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 1044923081460154400) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 891802891542118436) (lf 155659)) (node (lf 1318945) (lf 7822338307344378200092) (lf 1318945) (lf 1318945)) (node (lf 55530236715075) (lf 1026930672914874440) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731273252903) (lf 8781388844198808289288) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 614411) (lf 3375481) (lf 1044943977549987910) (lf 614411)) (node (lf 1035923583015338118) (lf 954875276826345512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 1117009263874359380) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833871) (lf 7305586270103599759372) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10805715081) (lf 102260353220619) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 11543461932) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 1103473177566429196) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941725) (lf 101165002424340) (lf 1941725) (lf 1941725))) (node (node (lf 972878684649324680) (lf 15033524320) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11585104749883086422042) (lf 16643981364) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832804045) (lf 134701986119728) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 828750302701420570) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3473749) (lf 1044936279760633894) (lf 1335435)) (node (lf 123708011454621) (lf 1008892084881113116) (lf 123708011454621) (lf 123708011454621)) (node (lf 98530627489893313900199942) (lf 8486457149184428113996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071984270166999238) (lf 7969786148149640167432) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 95118293049477) (lf 3383707) (lf 8781623061066245931070) (lf 95118293049477)) (node (lf 90068884532267569981440010) (lf 126450683002920) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132458639373) (lf 15435874390) (lf 51132458639373) (lf 51132458639373)) (node (lf 811091) (lf 6494019602851450667020) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 109960223178824) (lf 14161240211) (lf 14161240211)) (node (lf 11215841098488869093392) (lf 12482723892) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151174) (lf 1103492969312894996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248821441) (lf 693636811356061718) (lf 17248821441) (lf 17248821441))) (node (node (lf 837755303000948874) (lf 16643981323) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12684992669) (lf 102261695627322) (lf 12684992669) (lf 12684992669)) (node (lf 53332689952801) (lf 134703462531140) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457321) (lf 747685504442744864) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 909820588586516522) (lf 4630814725)) (node (lf 12013854883) (lf 10469851164) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964805) (lf 8412724216084984234060) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282128667113555558440) (lf 7453376393276635529224) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 647199) (lf 126453166161960) (lf 1044943972181082182) (lf 647199)) (node (lf 59926403915789) (lf 918828887084269612) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989323) (lf 126458870415456) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 101164465651724) (lf 2040053) (lf 2040053))) (node (node (lf 117108525670533) (lf 116557292945492) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466531) (lf 112156226453556) (lf 1466531) (lf 1466531)) (node (lf 123709622493385) (lf 1103486373048336416) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227913) (lf 792716003158392854) (lf 3227913) (lf 3227913))) (node (node (lf 103914386186381) (lf 6862963500321660567580) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325103) (lf 9150503900445091135552) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214430691488) (lf 134706147213392) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3391797) (lf 891800691847757856) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1630343) (lf 3457383) (lf 891809488611885104) (lf 1630343)) (node (lf 94569074278532) (lf 426024) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852041) (lf 116555346788436) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288176133265261609034) (lf 6124985642184786214924) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695919) (lf 9060401204) (lf 1695919) (lf 1695919)) (node (lf 6936768500368374268044) (lf 918828888023990316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396644407632502292496) (lf 1103475376321282056) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1121530463204868280) (lf 8559964871516177481748) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14563942551) (lf 125353654517846) (lf 14563942551) (lf 14563942551)) (node (lf 12819161239) (lf 126450683002932) (lf 12819161239) (lf 12819161239)) (node (lf 104576584816600607743361050) (lf 1103512761596231716) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178773) (lf 972859988790247446) (lf 3178773) (lf 3178773))) (node (node (lf 2080595991) (lf 1116978477548339228) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545776) (lf 8412634141893413404744) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731139018789) (lf 7305586267904576503816) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375425) (lf 8560289137286418513952) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3244363) (lf 828755801064947750) (lf 548883)) (node (lf 87046201075363972919820304) (lf 8412634117704157593628) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042054213) (lf 1008916274808094792) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 7305658325498614562824) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1663115) (lf 3473785) (lf 118759604551760) (lf 1663115)) (node (lf 26940786663433) (lf 1026932871938015272) (lf 26940786663433) (lf 26940786663433)) (node (lf 927853687049044106) (lf 7114276950) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040911055) (lf 8781325796003048243212) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 102263910383674) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 123156845821996) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726246480931749908) (lf 134699570200588) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248936127) (lf 81369229721620) (lf 17248936127) (lf 17248936127))) (node (node (lf 50029859676187) (lf 15301927012) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015911211163) (lf 105565599039546) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 1103509463866605616) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 828753601236353050) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 3408215) (lf 891803991053746214) (lf 1597603)) (node (lf 123708011454609) (lf 10469687324) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768159698950) (lf 112156226535500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071983720075411622) (lf 101164197216264) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 6346382602072256233604) (lf 85765396856843) (lf 999907975236206660) (lf 6346382602072256233604)) (node (lf 783720904639398026) (lf 123151745499176) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 129757137707210) (lf 123152416637018) (lf 129757137707210) (lf 129757137707210)) (node (lf 2007267) (lf 8781415867995595816972) (lf 2007267) (lf 2007267))) (node (node (lf 46732801122323) (lf 109960491778120) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751766673) (lf 105560230330420) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348821) (lf 1103478675795738646) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227907) (lf 720658408315027478) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 837755296490520604) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244511) (lf 12482986042) (lf 35738356244511) (lf 35738356244511)) (node (lf 12986944728738600517664) (lf 134705073340484) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309867) (lf 7010555469509138186272) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 891813893100847152) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 954857684640038952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874311) (lf 9150593979034708475980) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608659657) (lf 8560181037701221892104) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1187975) (lf 327691) (lf 1071967769371213898) (lf 1187975)) (node (lf 11068532859376786243596) (lf 11543150636) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449862223) (lf 126459138850916) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 891789696731480076) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777031044682629126) (lf 1035944471588290644) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1387172460461703204) (lf 13690830900) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14564368585) (lf 1103509462792863776) (lf 14564368585) (lf 14564368585)) (node (lf 3178765) (lf 891813891356016662) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682637) (lf 774704903854850076) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325087) (lf 1116998268757917760) (lf 12819325087) (lf 12819325087)) (node (lf 6778806307) (lf 1103512765085892696) (lf 6778806307) (lf 6778806307)) (node (lf 3522869) (lf 1071944679626932256) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740205138888510980100) (lf 3342697) (lf 8781623053369664536624) (lf 9740205138888510980100)) (node (lf 1026915284114751620) (lf 102260621656104) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906183) (lf 1026937269984641108) (lf 128107668906183) (lf 128107668906183)) (node (lf 109412288176132714901618730) (lf 7010429357724455305228) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 2214731789) (lf 125351036878859) (lf 2214731789) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 112161729380396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 134699301765128) (lf 5839167571) (lf 5839167571)) (node (lf 1007675) (lf 7305631310497920057364) (lf 1007675) (lf 1007675))) (node (node (lf 10805747849) (lf 1138774) (lf 10805747849) (lf 10805747849)) (node (lf 104465954029718) (lf 7114276916) (lf 104465954029718) (lf 104465954029718)) (node (lf 6241869909) (lf 134702523793446) (lf 6241869909) (lf 6241869909)) (node (lf 3326229) (lf 891795194960723990) (lf 3326229) (lf 3326229))) (node (node (lf 6375596055) (lf 837755299711893532) (lf 6375596055) (lf 6375596055)) (node (lf 9445602263833815416992) (lf 954873078205808712) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 107598678058756990325784612) (lf 693629114774667272) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522881) (lf 7969741127546529169444) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 8560081975002093977638) (lf 1138821)) (node (lf 123705863954589) (lf 954848888681562140) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926681079912863791333380) (lf 125357748158536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643239) (lf 8781397851398063046664) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 1044953873154637912) (lf 81000833945388945089052676)) (node (lf 57727649128485) (lf 116554273030184) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679437) (lf 123152416637014) (lf 1679437) (lf 1679437)) (node (lf 958547) (lf 828750301761896460) (lf 958547) (lf 958547))) (node (node (lf 10134659219) (lf 1116994971229945914) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 9150611975841031946284) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406036) (lf 1103472078591655956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17181687998) (lf 7969885233938512265236) (lf 17181687998) (lf 17181687998))) (node (node (lf 85232590831888008332066826) (lf 15435874315) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855787295844155546) (lf 8265060181606887161914) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 105784551419033653416149022) (lf 16443179088) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326241) (lf 101165405175834) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 7305703380186586021930) (lf 1409359877)) (node (lf 2885984291) (lf 85769021243420) (lf 2885984291) (lf 2885984291)) (node (lf 127007486173379) (lf 112157300277324) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273498665) (lf 7305766411889671651336) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 139275) (lf 85767678558219) (lf 127550328799300) (lf 139275)) (node (lf 1417261) (lf 15033172008) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464460) (lf 15301640282) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1859763) (lf 7305703363693911605260) (lf 1859763) (lf 1859763))) (node (node (lf 10182981046450943836164) (lf 13422911560) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 864788446912544912) (lf 109956934729780) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769431) (lf 1103490770423824406) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293443) (lf 8560009908611962896406) (lf 3293443) (lf 3293443))) (node (node (lf 10478164982626875818004) (lf 85767678656540) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1432179320012783646) (lf 9150611983537613340730) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 141302345490649) (lf 1103500669249847366) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506477) (lf 8781442900588476366880) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1044936280431722544) (lf 1105927)) (node (lf 29140078370853) (lf 94565113888808) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 126457528238156) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080093924) (lf 1044909887320621064) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1302667) (lf 11543830572) (lf 1044957166320730192) (lf 1302667)) (node (lf 95119232770189) (lf 102266124582956) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 136354877866086) (lf 14966972615) (lf 14966972615)) (node (lf 13872496543863466164312) (lf 7969885229540465754124) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1237139) (lf 14228217940) (lf 1237139) (lf 1237139)) (node (lf 12416606375) (lf 1008922871206674484) (lf 12416606375) (lf 12416606375)) (node (lf 16711885001) (lf 134702523777060) (lf 16711885001) (lf 16711885001)) (node (lf 3293453) (lf 1071957876451164182) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615939724) (lf 94568469331996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738356162593) (lf 125357211287616) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 630578719186059272) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 8560181050895361425440) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9731907717) (lf 3457387) (lf 1071961177267748926) (lf 9731907717)) (node (lf 10846892702916925472774) (lf 1116994970222805032) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127557845983430) (lf 8486511196778003169364) (lf 127557845983430) (lf 127557845983430)) (node (lf 7315742765) (lf 666609716033650700) (lf 7315742765) (lf 7315742765))) (node (node (lf 3288473609) (lf 1138740) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 116559775957036) (lf 3288719399) (lf 3288719399)) (node (lf 6107586579) (lf 1103509461182251016) (lf 6107586579) (lf 6107586579)) (node (lf 1711434936395595868) (lf 8560027921910960783380) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14564139157) (lf 125351037190155) (lf 14564139157) (lf 14564139157)) (node (lf 2039993) (lf 123152416636980) (lf 2039993) (lf 2039993)) (node (lf 6510321741) (lf 134701315129382) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 8560199059796312801302) (lf 3277079) (lf 3277079))) (node (node (lf 12819112095) (lf 7822320292945868685340) (lf 12819112095) (lf 12819112095)) (node (lf 5570601027) (lf 116561655005256) (lf 5570601027) (lf 5570601027)) (node (lf 1099008067021611234) (lf 7969714090555602108424) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3227973) (lf 8560054952304818077732) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 101166076264484) (lf 286725)) (node (lf 12819095703) (lf 900805694495195164) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 109958277021768) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 7305649318299359805448) (lf 1892455) (lf 1892455))) (node (node (lf 106507) (lf 3359091) (lf 127555697705028) (lf 106507)) (node (lf 11745419427) (lf 954873077803057192) (lf 11745419427) (lf 11745419427)) (node (lf 1663051) (lf 9150611997831264501844) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 5903633720499123699724) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940489) (lf 918836587893719098) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 1116987273641639980) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 1103466580496564236) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007277) (lf 792714902841458708) (lf 2007277) (lf 2007277))) (node (node (lf 828750302433935496) (lf 1026943867054456843) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11585104751532957909034) (lf 15435874356) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305045) (lf 1103509463463952426) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 1071939182068891670) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335431) (lf 3375445) (lf 101166210482214) (lf 1335431)) (node (lf 15100813469) (lf 116558702215196) (lf 15100813469) (lf 15100813469)) (node (lf 47834058006599) (lf 136352864600136) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526567) (lf 792708305771692040) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293082253) (lf 3473789) (lf 891817185193279550) (lf 95118293082253)) (node (lf 58827831877675) (lf 1117009263874179112) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928551710789) (lf 15301640278) (lf 59928551710789) (lf 59928551710789)) (node (lf 1007715) (lf 828752500785184780) (lf 1007715) (lf 1007715))) (node (node (lf 12013723795) (lf 12886040640) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605737) (lf 918836583665713204) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775720983) (lf 1103486372243030036) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105537) (lf 8560262109091584475156) (lf 2105537) (lf 2105537))) (node (node (lf 6862900449933387776138) (lf 1138794) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107357) (lf 116560715481146) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 1103490773108179006) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 7969732118148251156512) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 7453340383171314171946) (lf 4630618117)) (node (lf 12013838499) (lf 9150593952646429409308) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177349128326) (lf 112157300310092) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731139051561) (lf 972852292208853000) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 253963) (lf 10470121500) (lf 909835981749305414) (lf 253963)) (node (lf 26941055082509) (lf 868392) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 1026943867457142880) (lf 6376005711) (lf 6376005711)) (node (lf 958565) (lf 101164465553420) (lf 958565) (lf 958565))) (node (node (lf 10537312389) (lf 13690830859) (lf 10537312389) (lf 10537312389)) (node (lf 3557187619) (lf 1117002666804314164) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769417) (lf 134702523695130) (lf 66526963769417) (lf 66526963769417)) (node (lf 3383707) (lf 7010555464011580047382) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397517) (lf 10469310492) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581247) (lf 7527172407557188288576) (lf 1581247) (lf 1581247)) (node (lf 9445746397716005191840) (lf 134704670638160) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3309873) (lf 855771894694527008) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122439) (lf 3506533) (lf 891809487940780080) (lf 1122439)) (node (lf 88255274378863047984037892) (lf 5771788328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166948361) (lf 1008922871206690900) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030211084363) (lf 5682263784414951669772) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1695879) (lf 109955995041803) (lf 1695879) (lf 1695879)) (node (lf 130304007577741) (lf 109962706092076) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750363153) (lf 1103469878763061256) (lf 53331750363153) (lf 53331750363153)) (node (lf 1153058410180968664) (lf 8560262104693537964044) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 14563860629) (lf 123151745466379) (lf 14563860629) (lf 14563860629)) (node (lf 12819259559) (lf 6040502324) (lf 12819259559) (lf 12819259559)) (node (lf 104576584825608357357961290) (lf 134701180911652) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260687) (lf 891795194289618966) (lf 3260687) (lf 3260687))) (node (node (lf 2214846487) (lf 85767947190300) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 7822338331533634011208) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 666607517010395144) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 1071944679627030560) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286731) (lf 3408201) (lf 8560199067492894195748) (lf 286731)) (node (lf 53330676293661) (lf 918820091662532636) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412128323) (lf 109958277054536) (lf 46734412128323) (lf 46734412128323)) (node (lf 65428391780423) (lf 6494001586253917896712) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1155211) (lf 3408249) (lf 1071965575314260038) (lf 1155211)) (node (lf 26940786663461) (lf 112155958018088) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 136353669906516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833839) (lf 7453160222693544607756) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879456905) (lf 102260621656075) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 1116987273641672748) (lf 11879702699) (lf 11879702699)) (node (lf 51132995510293) (lf 1103478675124649996) (lf 51132995510293) (lf 51132995510293)) (node (lf 1941693) (lf 101165002522644) (lf 1941693) (lf 1941693))) (node (node (lf 972878685320429704) (lf 1117015860944044039) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105016045559979) (lf 7527136375461634375738) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832803997) (lf 1103490772168654896) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 720660607338283034) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3490133) (lf 1071957877524906022) (lf 1597579)) (node (lf 12953329809) (lf 1026906483659030556) (lf 12953329809) (lf 12953329809)) (node (lf 98531217785703672605851654) (lf 954875278302806092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071984270166999206) (lf 8560081958509419560968) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 112710479093893) (lf 9060024331) (lf 8560289153779092930622) (lf 112710479093893)) (node (lf 102816082665643) (lf 7114244136) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827939107644646129676) (lf 868438) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811059) (lf 828755799320117260) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 109960223211592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681342992) (lf 1116994970222805044) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151126) (lf 1103500665894404116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 8191048005539336503318) (lf 3162371) (lf 3162371))) (node (node (lf 837756402512576650) (lf 16644137080) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 864795044787617948) (lf 12482953274) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332555735073) (lf 134703730999364) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162411) (lf 6494019613846566944800) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3277151) (lf 7969903260431649685546) (lf 9463472261)) (node (lf 15235080355) (lf 136349911810076) (lf 15235080355) (lf 15235080355)) (node (lf 57729259987013) (lf 8486511192379956658252) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751456828358694338600) (lf 891787498379329544) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 647215) (lf 9329000488) (lf 1071965570347958342) (lf 647215)) (node (lf 11068262641749675245580) (lf 94563771777068) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731147) (lf 15033253984) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 972878683977744396) (lf 2007269) (lf 2007269))) (node (node (lf 954848892909928580) (lf 116554004594699) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466515) (lf 1008918473160097844) (lf 1466515) (lf 1466515)) (node (lf 136904298930389) (lf 134700912476192) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260681) (lf 7969786155846221561878) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230797) (lf 7527046286976412385308) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325087) (lf 116561118134336) (lf 12819325087) (lf 12819325087)) (node (lf 1859683) (lf 1103503968992739416) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 87966299488288) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3178857) (lf 7969885249331675054128) (lf 1122313)) (node (lf 125355869642914) (lf 136347495333928) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729796874249) (lf 14227783764) (lf 57729796874249) (lf 57729796874249)) (node (lf 109412288176133265261609002) (lf 6272559594774731063308) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7600842271574581133446) (lf 5771788299) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486564) (lf 8265060173910305767468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632502259728) (lf 1103478674856214536) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9445854496202495295672) (lf 828747003763834900) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12416376969) (lf 126452897726550) (lf 12416376969) (lf 12416376969)) (node (lf 104465954128038) (lf 704564) (lf 104465954128038) (lf 104465954128038)) (node (lf 104576584825607806998102042) (lf 1103475378334548006) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195157) (lf 1044917583901917206) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 7527109337371195686940) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545760) (lf 112163608428616) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 59930162274341) (lf 675614716265152520) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408193) (lf 6494001601647080685604) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548899) (lf 3342667) (lf 828759099599880230) (lf 548899)) (node (lf 10625756967207516225552) (lf 918820093004709916) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55530236715013) (lf 123158724870216) (lf 55530236715013) (lf 55530236715013)) (node (lf 108203214755541699262988326) (lf 747672310303211528) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1155085) (lf 3506553) (lf 122058139484240) (lf 1155085)) (node (lf 57727649128487) (lf 112157300195368) (lf 57727649128487) (lf 57727649128487)) (node (lf 113263389532298) (lf 737366) (lf 113263389532298) (lf 113263389532298)) (node (lf 16040911023) (lf 6272586616372495335436) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 12483354682) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 9150593961442522431532) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400518164) (lf 1103490769752735756) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040845503) (lf 972858889278619668) (lf 16040845503) (lf 16040845503))) (node (node (lf 50031738724379) (lf 15301640203) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816351084699) (lf 109963645616186) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690001999) (lf 1103512762401538096) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211553) (lf 828755800259641370) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 8781695105466144456742) (lf 7158066364012550996100)) (node (lf 8265006124671624773776) (lf 1116978477548617756) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 113812943986883) (lf 1008918473160179788) (lf 113812943986883) (lf 113812943986883)) (node (lf 1908841) (lf 972878683709308936) (lf 1908841) (lf 1908841))) (node (node (lf 7526974222789667537028) (lf 837755296490422283) (lf 1044943972181000260) (lf 7526974222789667537028)) (node (lf 837765199746654346) (lf 7114276904) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 120960038027404) (lf 15033172058) (lf 120960038027404) (lf 120960038027404)) (node (lf 2007251) (lf 828759097855049740) (lf 2007251) (lf 2007251))) (node (node (lf 46732801187861) (lf 13422362631) (lf 46732801187861) (lf 46732801187861)) (node (lf 864788446912544912) (lf 12885426228) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106603593) (lf 134702523662358) (lf 48934106603593) (lf 48934106603593)) (node (lf 3252619) (lf 7305631311597431685142) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 900805692213231644) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893935505438) (lf 123157785346106) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12986944727638820388896) (lf 134705744511044) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391789) (lf 792721499911225376) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 909828291610361904) (lf 11074117765)) (node (lf 1351717) (lf 94563771711528) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 1026932872340865100) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915977) (lf 8781541966586139164680) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1302673) (lf 1138728) (lf 8560262138778398425162) (lf 1302673)) (node (lf 97318390292645) (lf 1116987273641361452) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 15301689444) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 972854491232108556) (lf 7986798679) (lf 7986798679))) (node (node (lf 1252047976952643590) (lf 14227767303) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1387172460461703188) (lf 1117004865827602484) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16711885013) (lf 1103473179177041956) (lf 16711885013) (lf 16711885013)) (node (lf 3195149) (lf 101165136740374) (lf 3195149) (lf 3195149))) (node (node (lf 6936696433977169445004) (lf 8412490002516081475612) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564847) (lf 12885639232) (lf 1564847) (lf 1564847)) (node (lf 7181492323) (lf 1103509466953613406) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 891800692518862880) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605864921497911300) (lf 3359083) (lf 8560289146082511536176) (lf 79791760605864921497911300)) (node (lf 125355869642884) (lf 1008908577555300392) (lf 125355869642884) (lf 125355869642884)) (node (lf 119310502125705) (lf 116555346821204) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 666609715228344332) (lf 1941613) (lf 1941613))) (node (node (lf 3288473613) (lf 425991) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 9150503889449974857772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107603027) (lf 1103490769484300296) (lf 6107603027) (lf 6107603027)) (node (lf 1007725) (lf 720657309608706068) (lf 1007725) (lf 1007725))) (node (node (lf 14563942549) (lf 136348502523990) (lf 14563942549) (lf 14563942549)) (node (lf 104465551376534) (lf 737332) (lf 104465551376534) (lf 104465551376534)) (node (lf 6241869901) (lf 101166210834470) (lf 6241869901) (lf 6241869901)) (node (lf 3162391) (lf 7969885235038023893014) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 102265050841116) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 8265096218100487585864) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 720650711733633032) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 8560036937906308562980) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 855785095410728998) (lf 1204357)) (node (lf 12953329823) (lf 954848888949997596) (lf 12953329823) (lf 12953329823)) (node (lf 97926681115943860034904068) (lf 9150611991234194735176) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407277777095) (lf 765686708007419912) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 1071975470918910040) (lf 81000834017446539126980612)) (node (lf 57727112224777) (lf 1008922871206674472) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921925) (lf 15033172054) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007735) (lf 7305631306099873546252) (lf 1007735) (lf 1007735))) (node (node (lf 10403094675) (lf 918839882200645639) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 126455380754476) (lf 16040452263) (lf 16040452263)) (node (lf 1098997070630109332) (lf 1103473178103300116) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140753462083774) (lf 8781541973183208931348) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 85232590957989897410068490) (lf 15436177510) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 846779546229620890) (lf 918836585679126586) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12913153249393488019486) (lf 134704671424600) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309861) (lf 1044936278955327514) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 7453277332776530870314) (lf 2483101701)) (node (lf 3422855203) (lf 10469720092) (lf 3422855203) (lf 3422855203)) (node (lf 927851487757353094) (lf 13690912844) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500755017) (lf 855758701360300040) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 139271) (lf 85767946993675) (lf 130849266335812) (lf 139271)) (node (lf 26941055131685) (lf 1117015860944044072) (lf 26941055131685) (lf 26941055131685)) (node (lf 129757137707148) (lf 15435874394) (lf 129757137707148) (lf 129757137707148)) (node (lf 1728691) (lf 7453277316283856453644) (lf 1728691) (lf 1728691))) (node (node (lf 10182981059645083369476) (lf 112156226453515) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105564995960976) (lf 109957203165236) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526426882121) (lf 1103500666028621846) (lf 66526426882121) (lf 66526426882121)) (node (lf 3318163) (lf 8560027923010472411158) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875817996) (lf 85767947091996) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953575611) (lf 126456320278586) (lf 12953575611) (lf 12953575611)) (node (lf 123710025179297) (lf 1103503967784779846) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522861) (lf 101165807730720) (lf 3522861) (lf 3522861)))) (node (node (node (lf 73735) (lf 3375461) (lf 1071957878195994672) (lf 73735)) (node (lf 55528357437477) (lf 11543085096) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852101) (lf 13691076684) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108541542600) (lf 1071931485487497224) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1433739) (lf 11543085067) (lf 1071978764487606352) (lf 1433739)) (node (lf 130303739125925) (lf 8412580083304722071596) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714439) (lf 16643981418) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264583272) (lf 8781541968785162420236) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302679) (lf 1117009264881107028) (lf 1302679) (lf 1302679)) (node (lf 12416606359) (lf 1026937269984591924) (lf 12416606359) (lf 12416606359)) (node (lf 1117015867454554312) (lf 1103486373316771876) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326221) (lf 855766397941694486) (lf 3326221) (lf 3326221))) (node (node (lf 8117414155484147122316) (lf 9150359765465805717532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 175926223028272) (lf 126456722931776) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 7305541231908302716936) (lf 15369789635) (lf 15369789635)) (node (lf 3506491) (lf 8781541979780278698016) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13490004101) (lf 3285391) (lf 108863999754308) (lf 13490004101)) (node (lf 88859811084653856798556166) (lf 1026926274868150312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118760746303624) (lf 123159530176596) (lf 118760746303624) (lf 118760746303624)) (node (lf 7315693645) (lf 7969660049559096819724) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957257) (lf 136348502523956) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 9150539918246993887276) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 1103512759717183496) (lf 14295916739) (lf 14295916739)) (node (lf 2105589) (lf 828753600833699860) (lf 2105589) (lf 2105589))) (node (node (lf 12416458889) (lf 9329000538) (lf 12416458889) (lf 12416458889)) (node (lf 16711688377) (lf 15033172020) (lf 16711688377) (lf 16711688377)) (node (lf 6510321693) (lf 1103500667102363686) (lf 6510321693) (lf 6510321693)) (node (lf 3293463) (lf 8781559988681230073878) (lf 3293463) (lf 3293463))) (node (node (lf 14966595743) (lf 900805693153017884) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 9150539933640156676168) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041039229092) (lf 6125057697579801018376) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260741) (lf 828759099465662500) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p36404 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c18780ee892f025424b525b80be03443b0889b0e9201dc0039238900f017c92d476581a21d843b2889b11161d24403925b80ea0024216449b812a126a92cc06b062203ba92bc46309d149560f7808923d9494e06d80ed067527e61ee89f8a4a300ec04f524f86ee05ac1b7476981a21da4926c85111021a4a925c0db067d1ece8f187b2a48f130c02f83ff248d492602f924788ae10ba922c0d10eca478c03b476b8ed60342921c05f02a9490606b80e90675123e335848ea47f478c40f523d8ec2034291dc383077948e68cd827e9113228c44486b2a46f0ec41bb523580be0a4401f8072a4670e0c1db52318efa01ea917c05f008211a403a522d87ba0cc2915c5ad09dd48a60f180d701d20eec8e3c3db067d469e02f91c710a21ea413e8013000e469a8e3c05f0ea21dfc8e3522790fe1f9a8d5c0d12356085a912c2bd066d46be00c80d1235e1cca3dac8510f69444e2d684c72225488e40d84ee8ffb222c3fe5221848a0bca406c7eb1019487e1f2833ea37f46fc068521d80ae0b7490dc24504d948663b180d0a3630e0c06891b10335444e06884ef22261d8290bd1f907c548568f28210a42701648f5521180be03cc04d8075241f478c3ac42a987060aa2906c57309f216542b4520381d2480a905c08b0551482619383e28fb3228c3ec520780be03ec0f3821102a648163bd8798a407035c19f520182220cfa8ffc8250fd61d7a8fec311067d4766047810b05c647628fdc2330b9947e644887f08e7f1cfc412473d90a21cf28fbc2e3067547d636f91f38dfa223c45188a08f5b22143d647458e8a20ba42cc8590b69211645188449123224c44851f18ed20342414c8a310511f5e365834506ad1d1e3a387d6a3df0d141aa51bd821246f23b7c76f113a1d2a8f6c11b02b51e8608387a0a3d7090c136519381ae03748c947af91361eba8f4c2410c220a128f3c88b0f4947963cc91e391161d328eec063052a47728e0c06102a5056e03080d12382056a8f0c10501a1477e45687d68f871b2c1aa91830dbd1ec63d887c30659477601e80728eaf22743ab51dba32e0cb2882c6b30dfa441444351d980ae02d239bc0d10eca1cdc3d28282a3af22743d851cb80c6472a8eac1e5036a034404e91bf8ec2226c3aa47a1811e013c05a4741901a1cfe06887410ed51cc63d087a90e621cfc3a4880b237d474e3b280d0a37f46fc03b51d181a210bc3b291cf9116201a8e6c7a910a2202a8e5c24104fd472608d91c2a38f01cc00281528f8722743e151c5a38203428e1c73b01a11dee445877aa3831dec44587648e771cec3b347c78e7e1f1a8dfc009085d46f604781d123251dde44d8776a377098c56a51b980c200fc07d919580e61df606891950e911cee39d877d02a5468e8d187a0a36f07b40a951b58caa09ca8d9c89b0f411e1644e87849007226c40151b18f0a46be44e8762a35b1cc43ca8212a35746543ca41ab812206aa8d4c77d10fe1e9a8d3c15300e646963bb91a391361d228d0c797233f22743b74277812609da894c0952251467639f87a890f3228c43c519b8f52034439f876884ef0c6415b426f84de008413b41af812206ba8ccc24104f906be09281aea32f03443e0919591361d828c9c05501694646011803504d9227e44f86fca31f02440d7518d8da2163428d5179a2f21f5a8c5c24d049e1b028c4c6cd0aa6195c37347458e8a225a8c3c0a9097d46160cb81bca307223c3e6c8a30f991d0e44887430fe20f7a8c0c731103613aa8bfc6d7085214b2375c6cd0e560dec37547ed849200da3a3c7470fd945f62d988291146215a8bdc20f07c11f3e3e783e10e861fc28bcc8ad0f9545de1ab912d8dfa44b43e746e18d8a1b82415c8931055210e42188ad0f1545d6425885d0fbd45ce4139171915a210a8b7c843115a22328b6c52d104e20ce4568832a2d70e6c1ce8351056945a63c7916791261f3a8b2c591015208ac0ee516384a60c6c15a516186320aca8afc317056945762c6915b8d0a12d227ec4f709fa106c00c87f911361cba8acc6dd0b662166448889310b1455e39186e8a2ab1b2429b84f50a21454e1238245073d45461cd839f0126091418c82b4a29f091416d82b2a29b137489044938806124a8a5c09509ae100c24d46ef8e521bba8a4c32d0f42226c3e05147874a0e7a8a2c0d72287036c2d2514189ba44fe10485a48fc7226c3f1513d8e4e44ee1d48712887f01b421f5139901244de43f877ca26b110430dc61b0d8144ce07080e7006d44c636385f9225f1bf4431912d91262292124c24704921b02895c06d09ae10fa894c4d90935449e59283a51789449627080eea247162425d512183fe169288fc72b0ddd44762c484bea2371b34375511980ce043c0415117822244561f4833ea227226c40d4493812a135c24951118dfa0f7c45088a30fdd443e2c883ad0e2544362c88712a21715dc37984890cf644262b391078dfa210c882c8ad113d440e18d82b68ce31bcc33d84890ce1440636286df0be643fe44788619146218287ec2d121f71bf43dd8885114d43e635b868921ef162438950f58d7e08041018370a1e71bcc2bb84890ad943c62b98568a1df04b40d450eda1da31fc29c8c9ea1db14f42a18c6ea1d713fc2808036a1d31b1437086a506a9439e33e8ac6a1cb15cc379859509f2159a36ec6c50db9) (ReplayFast.packedGroup 6 0xf740f491dca5e307cc8e052ef81f2011c255809ea5db014c23d8082a5d700cc0908123088e189631286c0a5d3163c38952e786be4b9620384050d8146c6045830523614b8e8d1827ea5c313dc2b3528f84764a3c91a52df898e204296ec069040e03ba96dc03b08c612ac03a92d9a41e027296bc82509dd4b562b98738a5a70c5419d527b80d249ea968c58d0e254b3e1c181ef03354b361f28313067d4b2e1059124a59316c427452c787f210b2962c033087d4b0e109809d25831d5c3cb52bf84fe005c21752bd89ba111a95dc2fd0c161a42892c32122494ae626e8444a56f1dc43ac52b5a47e13a2959d1e504254ac626e843ea55f00ec03952ad868a0e1a955c21325531e643bd8152a54f12ac04e52a58b62084a951c61f088d46a60aa91a9050900660aa913700310bae17582e90e254a86408876b0e92203403b8009085948162d58527042648140aa529f85fa182c8a4827ea53b14ac0aa529b8a1a04f294cc20b0b490e161c29104a52f181c22352958702066a946d28d23dd4a4e1248274a523478c03b528f8e9246cc13e528d8d661f2a945c60d25130fe421742f189be03ba176c2f10e1e0bb2943c81b09d149c602b810905d2074c05a526fa2e2159a92bc7590ef6470292ac6fd24a31fd41f0524983e22042921c073247b46948db5239899213aa916c723223548ae3a492118eee47023d8c2fb057e08f43d882aaa3d3229442d85b2a3ab11e42b251b98ef646da89ad1cd085d43c6043926e915b018c91c473780c61cda27ec0f523a913ee27d84fc915701b489a474189961d02398c0650e6122a60f391b887e7018c1f942a981160aa2453c0ff24ad228e263922a91430bfc916448f811a123a44ec30924a9226e03291e89127021c908415383ce054a445c06d24e122160f39242910713149244881810e494203bc05f00ed01ce02f807280f3017c03c407580be01d203dc05f00f519d637886748ce71bc4339466f8de219ba336c6f10cd915be379856e8ad71bcc2b545678de6159a2fac6c70be917de36385f6833702240cd427d80c609f204fc087013d028e04380a28557022c155419d811206720cfc089033d10c60328430885f0194217409b810e026a246c08d091910b6032842c886b019421a443380ca10ca140c06305010a16031828484ff018c13f428380c60a0a0aac06102a9055e030815682b301840ac448b811a122a04ec0870139028604380a086b31b2c1ac43578d960d5a1adc6cb06b5145e36485168a2b1b2428a45138d92144a1aac6cb06a90ab604582ac8dbf1b1436f43878dea0e1a2b6c6f30ad915a6379856890ff1bcc878438d8dea0e321c5c6f507150e2637a83888dc71b1437145118d9214422fcc6c70bf117c636385f08be71b1c2f94837912620da431c89310c521c645188a08f6f228c3db478d91461e3239ac88b0e69217644588708ee3222c3b84811913648f2397c89b0e5d1fde44d88108feb1fdc3fa47e18fee1f823eac7f70fa91efe3fb87be8f271fdc3c9485b90ba216a425c85d109520e642e8838905f2174417481990ba20623c8c85d0f2121f6442887c90db22144364865910a2192359c8ad0d6521de456887690d722b443547eb8fd6220a43ac7eb10e9214e3f5885290831fac42048258fd62092400c7eb10012146428888090e72144439479f90a21e7a427c87f109d20fe43f883e8f3721fc3cd4733913a1cca3fdc89d0ff51bf645586fc914b22a437e48a191421bf2443c8a70df91ce645286fc8d67221c35940198e72006239ac73500311cce39980188e5f1cbc00c51dd81f6017c8ee51b7823601848db51ef8d9647ba906c6f32419458e0499162a2bf024c8af5161812645828abc6cd22ad1bbe36686eea29f024c8a7511f8d9a447a05dc08f017502e604780b88bff1b3c2ff4495812a125224cc09509310a36035828c8577024c15d42b381260aca15ac09305690ade04982b68573024c15c46e78d9a1b9a28ec6d10a3911060368440816f023c05b40b5811e02d22fec6cf0bf9181636786048c031b3c30046038d9e180a291c6d10a45147e368851e8a371b4428d45218da21482041c06701051ba636686e88ddb1b3437650ef812243ba0d4c0910351069e04881a6835b02440d6444380da110a222c06d088944ae201912aa50b014c88c52158e4a1c4a8f0c6850e25477690a80728f7722143dd474d8e9a222c3e2922c83b303f48ee41d783b21c440eb51ad8d120bba8ccc68909690cbe17f832e888f01b422347e98ef61f923d2c8510fd10fce18481ef070646641de87a511161f921f5c3f30e0a0faa40bc7eb102d1ea63aa878391361e0a39ec0190e7a1ea23b0c101011a47842d891ad0ec1054e08b8152a507043c188927ca5030bd493fc10b067d49f61bc833ea4f707ec0775103848609ca097c15d025d09c612182708fcf0de41f747678126440a2b2c06700a6020a2b0c5650ac24412068c0d10ece21fc3f383baa4f3169c10b52778ece034293ac16f06ed478626191e0a4e715642e6527188f2020a937d1bf013d49b618a833e8ee721fc3b9526b844a0fd239dc05f01a2017c39d526987ba0842933c295234d4996045815aa30303448c08760a4c7200c3a4474180be02343a09246a4c3452c31a476381a2204c3b1525fa40a085a247c3ff091d204e44e8812a4bb)) (q (ReplayFast.packedGroup 6 0x25c4392870f0fba1c64345869501de32bca128c3f0aee4db6244867b110e21f433647dd8e1e0ec44ba89710b261684077856f995e442c61f941107121f7c42585690ade15e42438a350152448a338c6d50d421a8c35286d326da2f4c656897512e21c9434f86c50e3a1c6c2c985a30b421a2c34b80ef195e1f745d78671074a0e9c5b78b05146a19f42bc86fd110e227c3fa87d510fa45c41aa83570cde15a415f81b307c519c61a58caf12ea25c41cc839b054a064ca108c3f21e619c4424c87d109150860779427056a02ac3449420a84f03bc018828903520ddc1b7821d0152059498147dd995e442c61f94250e1e1a2458287dd0326065c8b28a34a84b32bca0887dd160a508e05594219e5e448aa08c193032e28d40548f2f28214db6656897512e21c949e883c70b46168438d868b0d2e03bc657823528422ebc9b683ab075228d458281970fb94db63928cad078e4f442d1871b0d2e16844ba897101de08d465783db0b4e0fc419a8ab116de2c1412e867d06aa4db443b87caa8430e8c3f3536d993e2f4c4b88975195a4f441e385a30b421c6c64b868b0d2e03bc657866d0cde12241528c3f26da2c141538baf26cf0e8c9b3541f80d60a3401680ee9087223c43085f0837f210c0df541d87461c4aa0ac67f282944ee396913aa8371054a0cc5d30be14f5e35186a527ad505e2c585c8a7a30f1c9e854158826190c2f845078d5a141c2fb49018bba2402a09c21d028a4c0aa08c5890152459438784baa81f1b2c9f3540d9c2240842289022a8174054812866b205d502639586e8a80f1cac2ab911aa80b023c048822503ad4b8e9718076a807411476882c120b914be41388330a5d50062ad911a920319542fe48c9920204dc46453ff858e3aba9fec25f0bf13a2e9fe8e91093e3a2a9fec4a309523daa9bbd3770b694fee4178510a7f3160499349458d06251238fc5a50e3d3bbe7788eef036a39ca9fbc88f0f9a1f5a9fac7d511321b8246dc67b11b54fce047809305e60bb434393c2a7e3153428d53ef8be64fb643287d0a7c30eac047809127c14fae8b391eea7d3235c3228998a7cf44b48f753e58f9a47ba9f1c5d30be54f862c5822d03b9251633e8944a7bf12242b353dd89ee144a9edc65304e54f662be8738a7af144c1ab93d58faa20c29e9c01d005a09b29e8c7270e394f3e30c86c0a79b0ea4047801d012600b489e93cba6120bd23eec67d054e0e34337887d0fb94f2644388650be14f1e43e866ea78b0bcc06f80d3067d4f0e00e802d04e54f0615393bfa66219ba9dec9a70cfa23829ddc6f5070d4ea63ea93a8a7730d148bb53b7807601d49078880a76b08941f753b3811e02442c5822703b94ec63a28512a75f037c069833aa6774cec39c53ada69a14429d5c6c50dba223c43088710d4e17ca9d4c8990dbd4e9e18b824b05194e96915922ea7470c449ce4aa195422a342098a86a7431a84356852c859b1b2c3e68871059a0d6a1c3c67d054e227c8ef838684a7094412986c0a73f022c17d91f0a73b090c146539b811a13344085399861207dc8e9459f8b52167a860d0c10b5216c47e950c1a18216b47e8539782160b6405c539584060e540d35393822207f4077539187d20ce29c7c111271b07fc077538b89be11129c4c30f05ae091415953879da2010c78850e987c21fbc3f887cd112243a29c2c64318414e0e31f863918394e0687f86dea6ff174c2fb537d8946127c73b52ffa5fe10b29bdc1091cf91ec633587b0a6f348fc275537790b6229294dc04b25354dd6049831901dd1dbe233850d0ede01d29b9c1170236399a3b7c76f02794dc6095918e8f671ecc905536f8bc61b029b6c33507521a2405582f2a6d703b406d828d0042020a9a8c4d726a147160f391c502b10d061ca916086730d0406c8338a6d3459c3f85367877e0d2c1cc53658b2202cc0f05363971a29b43228b82a6c308cc2c385cca6bf17442f9535d89ea14d4289535b8b0e146a9acc11f034d4d5e3c68856a6ab4d1428d535386fe446a9a8c40308814d3e431887aa69b20bc452534b8ae616d29a4c679263d4d1e443887d0ce54d1635d85fca6871f6c8b387d6a67f14e499f8512a6831e44452533f905e4cf644b86e0a67720ac2895339883a1fec40e53378bc2177c01b53258afe4c9299ac3a50e254c762ba931ca3f31b54370822ba3f20f8210ec22b043a03ba0e0c13703814cce29c9326a66321f4443532f8dfa1a7c370532da3e61b72995c34507194ca612282b4a63f0234045931ea64f47cc37053258112021c10781bea6474834423932191221b8298fc5d30ce54c7627b856ca637018c40591cf233a474c007827ea63302342678810a62f023c08480eea62b007c1364fa18e1e1c4425a4f6384224b0404d4f2fa23a125a795cf2b03da3d8a795cf2f1e5607d47d04f2f83e607bc0fb8f2e9ec707c40f78f62a6271d5c4025311885e498c03b4eb986020c3475c530f89ba07e4877822b0b494c36021806101ea4c2c0a987770ea94c2e0dc809a876f0bfc1ee83b6a6131b3c1395307808203f4150846900ed4c1607b84a9008e027a981c58b03c14c060208451085e4bfe9318074a5fb16240d4801f016d4bee02780b6a5f3080409281a6a5ef1a2425e45cb8ab217162e587030b894bd6189833aa5e7026c9608212a23f447c3778236a3bb) (q (ReplayFast.packedGroup 6 0x381c6ef4de58b5a3792703c06700da01a46f681e7022e05543bf87c701aa006c05a82bd1c2a381c7104e158206019c03680691bda079c08b81550ef61e643bc91d700d63854071802501160c0c120815b2416138c1c08213034e06cc6f94e0781aa006c05a82bd00d601b40338e1525560b647038e29051e0bf4080832c9c9b06e472652ab81aa006c16e80b49ca7022c12087329c9b03d404e45b980da019c2dc81831ca116e60368067292d00a6033806d1c9e00a4a4a8e5081cf010c0db813c8053019c0368e4f296a38cc6f180e701c6035401480250036060c95594390b7216242c58e530352125405b8df31c8239346ef87a980961ea2955cde300ce01b471994b50306393c6fc810300d237b40f385a700ba16f472984c7255652d4396806700da01a46f681e71c9e169c0358e151bc6039406a801b036206e46ef80b7093a4c0408182fd00ba22cc39f54399bc6019c03694b50b4e37e47278103287233dc06a801b0e2652ec0d881b91bbe02dc34480b4a977378c033806d1c9e040c0348ded03ce52d42d3805d255550e6033806d00d237b40f3805d255601b403381b91bbe038c06a806d00ce009400d81b1036650e405a52c383724b0a95bc04301ea4adaa5cc5fd296f1aec29054b580ce01b47278e3300d237b46fd8e51030637e4a5a85ad131152d66f289889bf7149c29d853f287a26426fbc06d00ce37dc6fd844b1bf1385e03680671c2e390472784611ca9385e6f78e4b089639726f0c44b1c2d37766f0844b1bb952ce713844b1c555216718844b1c6937be22a94849bd701a40338deb089637baa58d13702b14ace9598072a8eb01b4a3a54af858e027aa56c5dd0bf9214e44a86e28b3b167442987808e7f1cfc27654ab847609f2a54c3a70351529e3ea835aa94b1b54370548b88b6522aa51c4572175526e36f918306ad523e07e829505fa20440ad8749000a01ca6f1cde3291e526ca50c45708a2116c85d549f848222b22fcd3ed0bf1526e6f1948f00da526ca4ec46708da42c2a4dc06d2933432423190b2a3970c0c8e5528f85224a3aa47cde300da019ca478e51292f393ca4ac45f1c81523e033948f292739642258e46a91f019ca45c453089a3912a1ccdf3074a069a9d0c28f2871390e0f382169bc7378ca4593a100ce523c225817d1c613816262806700ba524c70f808b060620443aa866501ce0354033802900361a1434385fb017212547028ddd1c860b0c251809ea927039401382b50d0e1992a48c0e501aa0ceaa47cde32916019c0be8e34a743522c6f1806d00ce05f47194613a742184aa46c57527b9522e6f1948b08c601b40be9474a917378c036817d28ba420a9fad3f50fad52267e684571f9d3c5614890069bcf1a941ab4de380da379c6f18f1a9bcf379c22884571e29379e0338de31bcd521e40491cf226e474c0068154a90b113c72254838ba619e42f954818bba17fa717ce2f1c3551fe33286630bba180aa3ec0e501aa1994343833a89fb022427e547b8612469aa3cc7cd06b551de0f38e64a8eb4224a1fc4512105392600884349bcb01b40338e491bca51aa85ac13d0a0a157a6f2ce491bca118c036943f21694ade0dc92b69caf16342904e3d861247126f2d43d1bca151c29d89769bcb3924033806d1ca622cc0348ded09c6139c02e8e5102fa060c6f28df9022e079c8e1806b00da019c70a830b0612395c38b8e3ca8e71a2405984be9c93112c22b80e701c6019c2d28e48a8e350f42af546f87fe122a8f6c1ed23d951a644794658f9a0d52a29c26323dd4fde9fb86e2a88b099434085f8a56f027495b813ca87b5114a29946528ce1b94a3480e501aa01b4035946f2046234c19f943ca8df019c22b946d889638c2a35d45d1c6551a6a29855d12714c4600b80072621519e1be9156a8cb0dfca1d5463808201d420e87fb0e954ff634093fca8c313d48bf545f83ce20426f1c06d1bc6115c2318f129bc701b40338de50896378aa2ec45708c641faa2dc687227951661bd9408a8af1a1c389545589ea1442a29c37d24594c0619f8e28a0330fe49804ff380da01ac0338e151fe60a6c80c4e2d851e0a447165451a7da0d52a27c7fb0835513629489709c5f0a3c7175365875a4d92a25c0e501aa0cfaa24c06b00d20f441a58376a88f0a541488ffea88b0df4a1f9096a88701b403594418bba18c2a1fc0e701c61692a1ec06d00ce38cc14a9054a87701ac03483c706e94f2e38593ca900f1d3c4048457100d0ede0f483b6a8730bf445647318e6209faa1bc6bb0d7e0952a1ac2bb056a50ce1a59425874a0e6a3d4c0f903e206dc2b192a70f525092a18c3f9089a10b2a17c23b285b0c2c13f542b89d24a46948881ea853137c22054278c464e72a12c119036e0672886c3a72219067e2b1819ea84307dc18683bca82707b408d8154a82301840fa91f0a777102c360536d86060a128b2c107010508ae11586e28fbb0eb40ee93030ce3047c8c7456f89b6102c24a43878daa325c36986d5195a1a94351869f0d421b1433883b107ae0f641e88baf0fba0e1c2c985a112ea25c40778baf195e15bc8858c3f0d122c149dd85750af231bc51a80a922ca504c8c7438792ea25c439287190d161a5407783870af228d410e9416870f32bc352869f0d420e1c582936d187e1a24a12536d8d3e1a849b647dd92ea) (ReplayFast.packedGroup 6 0x4e8638393ca900f03fc4034331820a0cc29ccc06327314e7e07d82128b3f131c2cf523b860a48ea975c4df25d54a7e14b929e8e8303fc3a04fa38cf23e8a711c08f1c45039e08c80e6808b0114a574def88ba37ba0cfc1f1033d4e4e33c941aa70b18e49c252a781f24a9a9c1c31327254bf62c592fca617010c98552db81f24b6a154c3050551228e08188a291430404450448f8996123a44dc3071135224e01d8892a6ff161c9f8448b8986122a9b6c205035139360218e4ca6bb1644a39533d8cf24dfa998c37f280d4c7e2bd935c82a701840a95311821e222a440c0f3110146163939184938708144e14df78c3a37da6eec3191bb94c0639186e691b71a0c46d5165809e459297dc20521dd4b0e391871aa567184439852ab8d5a15b2954c08901164caa3ddc9a50f7623ea94ec4e1063603ba3ddc6cb253a1bc433b88df110e021c04587bb05a6097446a529d8de219dc343899726624c7a933c32307e1495e13282d2a41715342e15207845a505a8f5c34b06dd46161e3871a827f143409f515f8062007c13947658eca000c00892fea29f1afc1b95125a34a01d285ac05323d541861fc8430a093136c18d86988e634c44398503584824db2819c7250e3940c602c814e9cbf15d472f500da126428c33590449f4710649bf4f639ec6335c33f8c5e9ec719ec33c8c589cbf160c2c08a109cb7161c28e4e5388ae377a71fc5dd0c5938ee087833e96870e7c16b9150940b2d0c5fc813714092a1620c84151509306e60f93831835388e03381072249387e11d830904f9385e08392fa9c2b15e48c249e98bca00da245c3fb093e122a4ebc61f2851272e125915e938704b48c749b3809a11842f6841c936326c44d989cb04c6275a4d9c25d04be27a24d8c9b1138609944d94e07812a01a41b5918b0d82102c01b4e05844a0eac39383ee9bef1ad435d918b06220a324b2c67f0be1254e4b289530a7a25324b2c5430a7225926fac611285937ae2c881e0813706e404d405d852a0bf48ca4029805201740348deb08a2115c7b54df38aea13dc2884df19052215c2db4de580864b0a6f1c23b274137862518df889db20942764ddd871e453a458c1e70202056a1dbc26d0c0501760148e151bc2019c7b194b305fa381c6f981831bee040470b86e503ce378c08b844900ba40c46ee8df1076e112c6f282171f46022c0018e1f1c0a4874a3f43b79bc20bf40c18df70202079c08b80e300ce009445892f10efe1dec3d28799076e08441c081b10366069c6fa48b180ce391402583f9030637dc6f08e3f06f2079c08b806700ba22c47d18211206a40347118e53243137c60338e151ec600a4a598e071be6060c6fb83dd1be2134c26284d11cbe396c71f4df180ce38547b180292966381c6f981831bee0f748188ddd1bc20bf408081e71bc6038c06a805d004a006c819844b1bca38ec8248213036206cc05a8df1057a069c9ca83811c3e090490587b5273d412602e92a8a067060c6fb83dd1bc20bf40808e170dca079c08b844900ce01747228e3f07f2012c4598fa32432394c71190350426169c819503580ce00940d881b3272a37d2819c11710221db485a5031805238546f080671ec652cc17e8e071be6060c6fb810103ce378c08b805d010e010c0dc8fa3042608446f283dd1c8a38fc80688111bf21db4208813ca01b019c26984d11cbe396e38b8e5a9f471e643ca877b1022109c0aa4f639c2a381c6f981830052378c22480671bee385c0f386e528fa5244a25947f057a0f6c1718ddd008606e4709c0f51ec5378603580671bc2384a710c451217938566f180291be6381c22884571c2a0de4a2590689c2b115c2288e1500d60a548194e1581fa00f4039874908ae11440c1806b00ba22bc46590331f9e109c17e945e9c0f00a4a508e07289a00a2703c02900ce524a6fdc3e30b6e216c3f94df38052019c6f994849bf3010c08b81e724ae39326f9c02908ae51d26f6c069031907660fa929c805301b401481d928ba422204dc2c7013520e60fa91c083b30764014806d030620e26efcddf08c611a48664ddfa16211bc85b4839a93a52620e9c1d30e251ece2348dac83b300a40ec806d1fae01b4231948883b300a403680690f66377c0ec81e71eea118c7b341d98052378c07d803d089201b403580691bda40d47ba906d022e076414a82fd0e924acc3bb85a7110a37ec86488af107137b60148de301f601b403584631bca084c3cc91e31bda07648184ded80da419a6f2c5a71bc9377e6f180290f6637b42318ddf00da01a47b34ded8f6600a46f1806d00d23dd46efc11728960f6c903483983ce045c07d803d00ba1d243a5874f0eee20448cf879b110a04f410985050b4e165ca3847b38052378c07d80e301aa01b40358069004a006c0d881b9036620e481a8f751db63e940f380b5034e0af41c08ddf23b20b648069049246a08ec18187b29bbf01a40368f7500d640d48368ddf24cd20e66f181b10052118c41c80e3004a06a26efc06d004a0bf4184830320c24e5481e4839836601b47d145b98daa14b441c933c805301b40338de31c6600a42dc8df91bbe393c2d3806700da01a46f681e7022e05543bd879901c600940818213036206cc0d48df29bbf019c03680691bda378c71980290b7237e40f3811702aa1dec3cc8e4f0206379410981b10372)))) (q (q (ReplayFast.packedGroup 6 0x684ae782b52ae6094aae7c3d106960e64076831b0b4a4ee28b5c727078245ac1ce95cd86361c6aae5c34b07a255b41bb55738d7e163c1d383d12ae557261a593b907a2458e1cc91630d8152be35f93b907a20e6418d94aeab8f1c9c1e0871cab8b227c8b890f2a95f1afc38e83990e0252baae1c6cf06a21784360557d8b1e55f2ac7d58f0cf619f457a51c980c24722ae0c4e5182156fe2728c2298c3330433e8b0c9647337c33e8b2495ef2c8c33d867d15ed2c8e591868318c156f632986ecab77563c33d8c48ab73163c0a495b78aaa148a114c22907e156d62998522a9cb13cc35894e4ab670d0c1aa5557877e555aad8c25d06a956be279851aab5b18c431784df087d56ae3428900ab531b3c342910ca9cb539429055a7849209b2ad2c1930ad955de1a583a72aed55f62ab957cab371b2cacd55a3832656861a583d10735567e1a583d1073156762ae86ecaa7f1bcca9f559b90e256663f783e2ab2f083cabd81c2ab2b177431b8600aaef0e644e59576ab271a14301513184ca44c2ac8c2c706b5563e62f8683164156363918718ab17064ca91558999ae1a0459055878a6655f2ac2c6d52a115196880888f0d5e5192ac1c6a528a1560602a80b4aaff5304371557d8292148aabdc6cb0f1e1e4c8b386fd0d560d5aa3ec57f28f9301e29e8547180d55e627c8566aaef0df48f5557584ca098c52c4c4b989615dc2b98c54989732e42be8c4aaae70e644e5837723d60524ab8c1730a4555be132826314c129065208cb90af2291a520c5730afe29025b9cb4f0aee2dcaab6c9cb073153fea7f811f073d55ae05784beaad30e7c1cd83190569559e3629326aacb13942d9532d8d8a4cb2ab1c46b08ca1164858555daaba0d62ab0c53f19312aee12e8abaaabf54a499e55338cf254caaaec1310a414fbe9f7835a989b31342be857f142927062c289c0989b31342c28a42987319ec61c555b80b21482aacc327222152bea5782b4aaaf0de48f547438e861b7aaaad0e518e1554e1a583a0a70319e49c09418a7270c8c9c95551a1ca2d62aa7c68110e145ce2ba9172aa9b50649fdd3fb10cd294e132826314a5461e2c89186a2e710648b954f7a9ee1b72897d12f283152be2f094aeaa771f54a9d554b8aea15ec65a554988324eb2aa3c541082a1442aa2c67d1149550e0c982a5073d55063699508aa7f13dc9d6553da2ce54ee3528354aa7315d42bd8b72988715d42c0857b188554de2a1933aaa6b042405a54ff86960e7ca7f81a8aa6719f456f55318d6a18b2a97c52b1d01545609b85832a2a4cf2a96c37b06dd54ae1318a54a9bf537c63d5529a7da0d6a9d6c6c92759549e370888f10c21f3499e850f06b550b64e591eaa72708341f14fa38c864e4a40cc7190d1619b205dc057017512be20c867b0d92229439c942d1032218c25782c31f454eee20493baa94f529c37e55258a72150c64c55218cf25482566c67d0cf62b32a91c3a306960efc1cd4c578b5a331a579cc570d0219fc5794c5796321a0c62b55218cfa19ec578551f8a86547609b94ceaa37546ca8e8a0d0afa2882a8ec57f0b0a30aaa8dc5810af6160c50955198a7a287292ac20f24a9545643388690faa20bca8a8358aa2f150ca67d3d7299d54563588514a307460c36e551384c64d7aa88c09705ed543e1318aa2aa1b1f4c3ea882f0dfa1aa428a550b87a21c72a1cd4390a2954263659326a69b4d3428b550786964dbaa82c6f10cf64442a81c67910e1540629c8a2ca9ff0d2ca7ec3cf073153ee37885d30cf253e689785f2a9df035ca7754f7911e211487254f581b6126aa79c53d192953c68c186e2a9df06a406d8033093553b636286c7170932762a3853f193953ae391871ca9d351fc30254e78d8a1b2c47f5175a2ea0e32a03c6d5280d4cae0c9932aa9cb04c41ab54e38d9a1ca438954e186460f8a90bd2170dc1537e29e8c68a99b086c077440b8816126a9dcc3d10e414d1e393871891131bc42eb86d311125332956c4f5192d45e68bc92aca5571bd434ec6cb27711a6e955869b0d3a19cc424856ca557227c9a391712555537629c8545180d536e29c8545181153662a194d78a8a305aa6ac37129a7080409281a8a9a3095c30154cf8dc2513644787cd10525132a34d4690dc5533644786de9bcf21c439c888f22ce379c36f54cb841e070aa64c6532959531e9a68514a98b0f3c1b854c38a7a151c5f954c1a8f2223a8b9c4f7263a45cc28854bf826e28f29b4d36907c552f60829180a67f13d499f54bba2e22152a5ac02304e552ce0fc83f0a95f091430154a1882a45526f8c535026e083c6f8931ea67f04dc36a933ea93b09ac3015499949e04dc64754978d8a1b245b251c580c24712a4ac53519614d1e3789346a9270de41ba5491861e0cfaa44c1370a2e4f541ad54858d8e50b2a3ec20f037951d6125831705753bc609b820f1de151ce1078be4981715042a18535181551c652686791491517e08291daa83719e46644d53a83616a42d88d52a85b1bc433c942ca89b144ca1cc6b106ad50b62e99346a3e747cc37149a3934619e44ca542b8daa4c9a595c6f50de22caaa14c5430a6a2dc2a0dcd510b5a373aa03c53d264d4fc65c1867917114f2e07f942a8fbb162c3ee52f381ea4bca902c1eb240946c60f791b0827f012c09f409b8202026a6f2c0f51bc9) (ReplayFast.packedGroup 6 0x2c3e08284ea90a721944294b0ba1fe1b8a570c5930d161c82207d557081d12be152868b0cdd103e20780af18fe12bc5708cb52aea5624587954b0aea2c2c36a8c90961f55d436396112a7a1ce2585d5270a12142caaf4ae1881e31fc25786c716fa2da437886792a724cca257cb1719a5103e05795892bde15ec363840f0a8612bcafe826516164ccc58244afabde103c2a1857b0d8e2c5c0578b7526c647ca207cae12bde15ec3638b17074e330c207873922ce218c257853519622c1c132933d0a1a0d6a257c6c70af62c5c66183a7081e22944258b17015e0e9c1a583d12b42572ca16956d032605cc587826f06720994ae8900a881f330c2bd86c715ae2dc45bc9429171655142ca84af105e212c9bb887f16ae4c7c10681930b22103a570c0af166a1a04a998ae0966b57bc5ea8b17015e150c1d381b106960f44ae5942d2ada05cc1b2816502de09bc19c8b3514a63fd47048fa71df6402c800803d052a477259acacb166a2cc453193630daa097c9f14bd5abde15ec3638b17074e2f545f186f10cf2229442595a1032648345ec55ef815e0e9cac48b612bf256840c986c72bdd584e15282d0a7c71b7487fd0ff27c5584687686c7264d550eaa190f2ac1f52543e54229845203bab06c419082a2fba937d26f10bd12be37884aeaadb0d2cab691eaac1732dc2ba8c7e956b2a4c2bb8ab4ac131c8c38e95e90b49581e0c981da895f12242575589ab1219f433c8b1a8a3b05242ab851cac0b174c337560186fa446a897c6f1225d2d862bd8b6096171bcc3788b0aa8a351449f155f38de61bc46604cbb8de61bc465d53c7910e174c9e355ef914a212caf755e98e464b0cae1c4e10e3956ee26c85a4ab47136c9dd849a85e301b41785521882a2ce2579d52115e555de9728446a9f71b1ca7d557388325532aa2c6f12a894c8e36a93228ec71d8c24655558d16164cac6471f81da0c6c38f555189c2169238fc7270e3d54fe26c8496a95f121c25a5497a33e2012a4ad1710ad145f620884e50a8245f46f9516b8de61bc462340af962e02ba668c59319730ec4a754c8186fa1ba2639c3610731310634285fc96c315cc63c4b53806200d42814b1787a255da57bc0352b852bae2be857b16912b4e1e0916a931f136424a440f8262076a0cdc41122a902be05795731856066ca4b8acd081e2de4ab98b5b16ea4ccc5b3440faae6066c2078b65015e2d5c5c0949709ee2e2caf4910a881f02bc0cd9573292e103c5ba95731856263ca578acd16921224452884b2aa120662c9881893271a2c38c498faae652bc5b0440faae630ac5ae8acd16ea4ccc5b4419b815e2bac6628cc315ee1b2cab98c2b074e22944258c7309ee066c207898f2b42064c620498faae630ac66186cb15ee229442583a72b4632e2207d49519a1066e63984f72ae630ac3658cc315ee2294417953f0a2604c409a8139190252bc27b86cb15ee55cc6158cc30e72459c452884b03620e0462a8993131e2c5c65c840f2216064c0f88ad303360d0c1aa8b530f0d320663986cb295e3342639d5731856330c3658af7114a212c6408c8d18661224aaa4aeb815e2bacab98c2b2b7631ccaf985432b761b2cab98c2b074e0f44acf82a5265e1f5466086f1113e1ce4993887711221a8435286e30cde0d5431b868b04ae1c6c3808604abe755cc63c4c73996a55cc63986cb26663242575c0af2be62baaafbc72f0ff21072af9d5f30d9652baae4c5dd0c0152be379957318560e9c36795a10326563c452884b10fe164ca5795c895a70e9c56955f3999e314427b86f30d9655cc61583a7114a212c62995a321e54cce36a93329887164c38e4aebabe6310cab98aeb0de61b2c61583a72b42567c0c982a5114a212c906960118d957ceab98c30988755cc63f4c2b988630aa5a9c25b0e692bae57586830cf62bea575cc2f0cfa2baa569d5f722a255a430180210e1a5812566cacd16a62b4a43fc4f710fd32e662a95f3197243cc668560583b6077c08480b8ac0713dc8795557a6ce272caab4cb58de61bc465a560189121a6a615cc2b0afa15cc6144c2b985615dc63955ff8d9e17743604bf797ce15f45fb55fda65e1f541aa86ab0d4a4c9a628cc510cf619f45774c5198a21a0c58955fb991619f457e55f98de61bc463b556b8b221a14ab555f78d7a1784ab455f5864e0f7aaf9ccb909ee3202a61d165030d37b604780950975302e0338dec876f0edc60594c32be557be63c920d18dd576686c8fe90b5a4382ae1c0310a06570aa6bd5d707310ede1db94d72bb10ede6338c810a7e2fda057c6852ae60edca2480aeabb3306429b8ca0815f164434284bf2bde023c05795c32bb157ce638853b17fd57c68c88602abdf0e9c35d86bf0a06180c0d19150876f00d401185df076d57b629e8b3cabd7136426d958c96eb1bcc3788b74abd316545b855e3abc629b2af3c1fd03b5579653686491689578e3208b86abc31b148f94b538d062d4aaefc57d0ae62d32aeec39b073a024caeb55db8122024c1ce55d9874e575c01b81a32ad150b61e895cb073205aca164939805224e2587cb0f241a2c1aaebc35106a600daaeac091011e077aae9c5e104a957467d383dd200145ae1ce809322d545de3659176ab9f0f041f74c41a1e648346204cc38de61bc4661532f91324cbaab9c3a70d9e0d2c1e895a10732)) (q (ReplayFast.packedGroup 6 0x3a6289ac44d07f2090426991349f1b06dc7c646398c725ae45644a6f958629bc1328a60ad7b097412f8b848c735af4560863915895af6320864519a95aee02995a6ad73336431e8cdca583191c66c421981ea06e472692c104315ade150807aad6b00fc03a56b384a60acab58c24b0c420a32b57c11503515ab636c8664a3570bfc8d556ab8a521522b54c03b00e95a9e2c396a0ad4b2b543eb8adcad470db41b283eaad4315442e651978992134c76d43318602465c198525f83ce497c8e0569f90021d7ab4ec05304e65a6e13696998d0e17f2952c10325495a5e2ee86530bfd5a5608791fca8cb135c2018446a6374c6c2178011002e22b26fbcdf72746180a964c45325912de6a3286a116f15196a3286dead2704dc2c194cea69716549a556918e8a5292b47c4c309d54a361a2928cad1b1c04a64568b8afe4dda9d5c6c727561a8434f94f8ad13087c1e283eaa3e71b142c291f29973164c65c83e0a78f1b1c9e35687958e5a1633d8a98ad070abc05741d583f2069a0e9c1d503a5491602f92449367127c4d9568186ba55dab3fc1f50a4e585ab3ec4d1286159ee2628529286159e626583ff08594e7e2d581eb273d59de092936c8edf00f43b7567587f21134b39c50d083550ee1bc943aace3155c916566f8aba48b2407c829101d59b63eb966ba7aa4c7a621c3b1188559a607e8076accf1b549fa56658d0e2402b31c0fb02a600f48925661898a470aa8bc57b2a2d597e0cb920c87130d141c4565d8c0e406228bc5830a2d596e37a83450d6553963e686f5068a1acc438857129c94ec69d886dcac0b18c435e83769fe70c8c12b828f1fe5566634394b70c0526464a9895f0a6a264270fc62b2abd1cf611d873d1c3d026e021809a86630c04198523b83de48eaac8c7272b9d4bde05992f68cdb19e4336451d8b1e1472a76c6792c09481e3969206a90f1a24a4e54198cf25062711c20b1c45011607b8044a61703d498554018d9653b29b0c72906fa5002914c30d245138f60318e3ca38701848e152ff8e5a4d8225cc061290d12de25c870d096d44d630891351be92216231804100e9201e4038457226e221400a800525fd4da604491ec85970b2cac842cda6d21f5a165c6f705960b34acc559190e21ce43f791672b220f8aaa7c6c72a9d4d36364934cacb30cd419980eeacaf15dc39c56558bc610fab29c6970e3559468b282eca2df1b7c8b78568ac9f04dc3eb419b8b02066ab26c725280145a670a91690fad592e38d831b19220e74b24c12b0351396e2a88e5aac8f0fb4b22c315271d573e1d195ce8b6b083c2bf85b4ac87337c33d8c62ac830bdc17a83330575577e0ae83728173041c05c4b73abbe2dcab1fc5df0bf958f63c2874aac77010c0f48e12ac730eac116930297ef2fdc2bd858117d52f8e2be8be2ac6f14048c75635806e068caee5237a46e1d0ab19c1a3025f050409742d1854e0b42130c26123dd58c627f8520973b58c45d88577173958c62b9857d173558be0488093073d58b638281e0a7ff051c02d4ffba0724ffc7fd562b84160e6ab14c57b0b6d589e06a80e5066d589607680db066d4a9e02392a6ac47091415c56218d7a17f2b0fc203231d4c560189314ac3b177c301561b82aa58660068810ac2f045c0aa561586320aea597cb2f15ad584633582aaabdf102424a55d18aa2148aae6c6bb0c051f3e3e78354ab970dbc0b98376ab8b0c741464e2b9c5641a4228906cab07184480c5447aa961b02712ce251c06511c7f8557184ba47ba5c5d54b06dd2cbe59782a7171555b622a846f1c65552e1a6956c91131b144444e25aa963892ab6c34f006d557e18f828ca91f018ca4755578afa13942db554b85360a3c70850af9c72417414a902ca0ef41dc85783dd1fd9086e0f081df0436463a83cc17b03ad416e83c905b07ba3f0a712d017288e38923b2c0650ec9551609081230d81533611194ccaa7b537480b82991c494bde2c892f68fbb087407780a70fb9537614b82a11c214fe6362853927f14fbe5aa84e51689448e5b7853f16893cbe11385ca98db09949f74c018a72325a248d1231e5e12448944bfba9ba2fec29f8c6c97eb2fd42a2853918012fd6632853f17e954e627b8575264d17e62fc8354aa67174ca0a552b8c722e1aa93c2a5090e19caa4ac5c30b9a168410e466d8ba619b231dc63b19b950b6321864515154ab627b92aca4cf0ec4933500b8696402aa03cc790aee30c29f1c645150143fe20c90fea6a70994a95533d964a09945c65327a92a227a991c7290ab64d4a8eeccc50aea323a0d0c3a707aa06841cd50ff882a2fc2805c0af0e4a0e9c2c595cb07a250b4ab681730b993e9e11385cc9df7089c9394c9187a657341cc4be38d8a501a424c66d109215aa5ecc14917ab163c2904b7d8de215dcae24b79ab0617ca4f4c5e313d12d5eb03920c966b064c2078b6e9633040c8c0485390a617ca057c0af162f163c1d383d12b960524ab8956c9327164c4c9466f87a255b2207c53d264502be207866f015e3322337cb17081e02bc642857b0cde2c6437886c5166a2c0a337cb17015e103c642857b0d8a0e9c65d866f194a2cd6ac493328cdf32ec2a1857b0d8a19f41e895a12b3e064c1529333264e1a84351866f19252c5e20780af162e3362570d1ff09d119beaa2889f109621dc2b48ae10cdd) (q (ReplayFast.packedGroup 6 0x112c2288e5897671bc45d94e999d323bba705c3a51c152ece37986f517655bae2c884b49e435bac79084a91cf95bae255849f1cf54a4607f929118f54f866b48d331ac64f8468e56d389be5b4a881c6cf22055b4e70f862b006a111ab47c1e70a520562a9ec4c50b62114c277553780461102a02c11723854fa68eb82a8a7cf074450253e18a52142a9dbc0f3276d281602a814e936f1b3c36896d3140a19144db4fef893e31ec3358ccb903a204c2464c7b893e5a3a55dc0ff08da2aea55fc6cd0da22afc63d85350a7a2d9263dcabf0d9a3fbc63d4abf8d9e1b349f08c7b0a72332c1318abea7c31b3c36686d10a6a14f45534d418a5214946a04dbf8a4e142a695cd3d1b7a34ac6df850aa77b137c22350af8a7230127f7c53917012a1e8ff84ea936f26dc5434ebfa74e4e8c17a4dfb8afe37ea74bc15b0972383e00a842c9c07383c14c82931c05383e7f8829f1c2138362ad86e69c17451c10183989c0308842e34dffaa7a42ba5bec205035529fe14982991c19267e7058b7d1fde267c7058b7d1fde3802531ca6314a629fa5bece0b053a0a7c1498e0e933f0a5c6ff498d86fa0dd24bdc4570896392a493c4612191238633d8b7c91b7083c70a433dadf24fa44c286f32df21b1406f80d3012a023c04988db12f64ef4493849d0aee25744d388e109ee12244cf8e972dd6231c75888fd1d7e0b1c81f833d280a4f84098953713193afe4bd88db124e26144d38489133e246c2bb93bd0de65be436293e6933f23844ae8095011e00ac00e899f11fa053c46380992e09267e1d393b3015d249e4a497152b56249a4bdd7152cca249eb7c88d70c82267a46dcebf11b6249c4bd9709130a024449e95b9118e548c74b48db91b63afe31b86872e2a1554b8548dbae1a052409896f907b65c244c286f30d8a037c0698095011e024c46d833d11fa25244d388e1118e15dc24480990e723afc7589167057e0d6ab86c6372e1a5c5649e897b92f65be2b86c5552e1a148a9fcc6d527f15c4e37a86f112295c4627a85390a255b2e09b96ca9d2f2384b758e9712915c263429708ae1f0a9c74bc095011e024c04880991d623a5c244819712295c36386970b81c200bc480844708f95c262c68dec92f7192446b49458b1648524a1c5870a9a148a4a0c945128615cc4a049458aee15f44bd48db928a236c57a57078c5e18e28f4c59523d15c1609b8e7aae070e8cb17510f8d12443ab80c02f088d49562bf92549bbf18dc22e8dde9fdf0a64150829f1fdd5bfe27c8568adfb0d2cb1756fb812602441a59146adf326bca33c63728cd5bde73585ed1ced5bd6049809107a2554ab79c1b504255bc68e7842eaddf1c0417956ed812602441d1839cadd723844d382a712355ba619f82eca96f1634a5b9592adcf1bc433d858510e15b8e37d93df8c8a4f7a5d8c57f0af6288a114c3ad045127ce4f98bb10afe27c24f9c5790ae627caa4ec68729395b462f082692b2555d61cb86c082670d240998356aa5715fc43842e38d9e0b8aa90ccfd193332646e552d7a41e2202897c4631b6d326622b8dc0986f54ac5c14b51aa422d425bdc16d06e1142eb71850b0d9a32ca285c50b0a865b425b8c0ff01fa3642588d2590c5d055e08b8156850308ec1488280954f321c1318aa6957701d4535d2d70ea529965358b7b04be2b42285c50b16dd28b6aba8abb162127fe13189c88a175b8c09b87090dfe142c5b885450a8627fc9398a2c8a175b8c366850b0a8632ca285c1312dc6143453286cf186e326465396e30a16143453286c304c62a3c33f912f155d326636793652dce55d464c56e78e121b3c37f86cd2dd130deb738c36add349cc3328db6adcf14cc38486ff0b9930de36786cd193232845bc86810cfe2c049b28c3685c70b8c13756e58d5e0d52b71c6d118dd5b8636786cd0cc95b7e0dc89b0adbb1b3c0298273048a09bc385870722ca4a1417956db900620ea63dc6cf0da231ec54f826316b908a6b2c8228ad871a04b614dc98eae39326a9c0ab05ed353e2998d531b92353ab6cc8030ff137262d585b11b915b5e2e893c8adab03fc4424b718d9a2dc2b69c6cd0da22ffc5a38a0b826e282a638c679225d2dc65b886cd0da231c409b8a3692c312246d748c982621c2438586cd0da257544648960ada3327c5b78227026e28d2532cab10d9a32cc3678645194d26de5328137136d5b3e38486ff2ceb08c42e64c67809659d2516c6d1145a2da409b8c669b7f14a42938dbe8663041419848498cf612242bb8848abd30d14153838cab230f04af494eb25860e8c3939590ac8f0e5c97d9162ab23591cac856cd823e4db2b65c58322ed5b2636883ad25d15b1e204849aaa8b551401b54f182621f5c29994f0ad8709945bc56458d820d9c31a562b8562451a9efc26316f1407634385fe9fef1384b224e2f840a58aa705cff71c5e382a7fbcff7052a0a448014ff79fee0a6c80e4e1b853a0a3c70d526f8e1a1c3c0ee51598daa16548ac40b9809e02e24b2c57509ee174c20c8965091249ba8b6d45509ea45b27c6c4f927bd3a66b618f8d1d31452616380f722915b163428604ad8706e474c56c186120a0a959c4d325655afe16184a915e95ae60798076ab87570c34c4e9d86360aea6a2c58d0a453426364858310e1341e6848d450372341a684c1b70366342274cce9d0366) (ReplayFast.packedGroup 6 0x3a4315939c8ecb03ec0f180d701d2117429584d10eca0bfc1828e711cde5e7e16b833aaf3b046c0f18ddb2f374e9473b5799823602240f1873aaf2f376c0618307061a0c047378e751ce2081c1018e651cce5e54735803f053e490abcac3cf2711378e036833d01de4dd418e83131cde39b46f18e70af270c2c2608692aa5f55a46ed464d849639bc1218e6b005a009cbc9862b0c9a54bc73c5793806a4ef473c852b2f231c5c740578f8c564ef2bc6d7311ce95e2e29491c11cfe079c0c18e68af1307ccb60578782065a3ca9e88250f015e16087831124fb49f4739527b822249eabc1c4c32f030fec246577f87f2040c2628065103e20948e7842f0c0e4e9c737808b060e5ce43b5577d801a4702bbdc4691ced5de61fd89b2aeef0c844eb84df005e03babbac1f300c246a48e9815b23ce004c14251a9801a003c8d4573983ce5dd2326c08b0c5639e403286211d0603c406d80d701b2034c3268ddb021a5d9473e8e691ce2131417d82bf053a476c19687c9104a5ce2326c62b1cf2188474180f1007e117414f80770e921d4432687c71ce20bec454c2bf0659193673e864d098a132473c862b1d0919360888e691cfa03c43bb88030c0e022c3268e791106005445480cb060a39d41b691c11cc922a602f88a910225dd673281e92ee30db473a464d9cfa00fc3118e8308de5cfc30382570e921d448d988732ee239b43118e83053e11bcb7b864caee308f4181829104fd468e8d18076a51f39f4bb780f1021e376c9478e6d01b25dd473c977105195dd60888e69021e376c0f3808b00be39f40788457100e14acb5a8e810e92478c40896c1060e39d4bb9c7171d095dc601a80db088d5dbe26184c52edb39eca328e78a51f0c0c947576b864608340408112a96352c4404561b903e206c3bd961aaed311e4311936b08815d9e00e809501a60cf473d8e83010639f423c91c71cf15d96033810f01dd4c0eb3b9303074e06babb1ce691716017c03780f103220d941bc83631cda39d418481e910224a3c0458e6b2ec339bcbafc2d706715d76740975d0a4a5d4c73f575d9d025c2c4018b8b01e210b400880091ce601d41b2836323c639b49cc8e74aeb739f40888e6901e2036c06b8e7726fa22142318753104a13a42d385ad0b4a3a02bacc1e905fe2042b60c08b060a474a5c5cb8b2ea65b04babc16b1ce55d4e0b98e72971739f40b78069098a130c2648e791cf63a1404a840328ca44acba9862b00fe2e2ab60c4c11a06376c0c8836506be39b4b6082991cfa3a0c26284c91cf23a1430f9576ad83376c06284c11cfe340c0c8835f06c639d473e84c508da39e403d95770e92181c8d996c0aeab09f48d1807aaea7130404a84c5098e132473c8e811d0a100c21f808125955d46148974f9ce60d94736574d808239daba5c1050896207c63d51c7ae8e471cba58e70ae73079c732953d2e6d471e08183ff0986019c087937d2e723a048e381e903ce079473a8e651cce05c40488e7f25964b24742881f239e10bc308836d1cd9471e9be810f2e52040c03284c3011a16c4964881b104220443cd82f9238e085ab9cd37d0206130c2d684e9103e473cb9c574bae96079cb7c8e64ae975ac4032808d0986040c408881b2ad2040ca9e8e7ead630be417d82fd060239bc73696b11d095c3617e84c500ca041427084db1d0239ec046970d1cd207ac8e991cf2e725d1e2299728ae7359e429585251cca5cde0b88e7eae1b023426280652e765ce48e791d303ea5cdaa55d73b1ce2041414d803f00ee1d248d9970d1cda0bf4a55570dae7639c4082829b007e01dc3a887c70e92200cb8686072e8e3a1427084db1d0239ecb3c852b0a4a3994ba4c16d1cfd5d1e738829b020a0c049d3832d057e39ba8b0c24b04860bb473e84c500ca0af4b968e6902065d1c1d482f50e1a07848b093e987ca39ca8b0c24b1cde022c1268239006239d41cc9161060a069c90c93e91ccd5d1e12582432d2a0bb252dc24f049639bc12b80db021e39c417682bf2e8e11e474186012dee0a7452d5747806a10faba2c43f01b6020aa97d2cb2a5d5d0e900974187d239cab9cd6792e6e14a4b9c573f81fe01dab9ec10509dd5cee22b84531bb65ce60c08e7ea2c307a40f99160ae6f05a4732573586ca39cab86d70d11055cce26c96c6ae630d84739572fa36e399aa4fc08b293d5cb60bf8e72ae5739f4b8dc61109a6041495d8ddb1ce606140bf8e7f1cd254f4229971b103d005e30884d3239e479c21780171be95ca673f9569830a39ca95dc10506160a54959c45725654a7e08081eb06811a4695d8e6f23961eac3f5929f0d214aee26e820b00ce4dd41ca810d1cd2079c0d78e649bc7182c14b91cb0f561fac6f1929f8cd6452c73d51619cca05a47344de3a57637762648e7c8683182c14b8341011602240078e6f1cce4a7c1ca8319057a0ada1a0c2fd00c622b46f191db0472090473582bd1cde37741a09161072655a2b93c85110455c968768ac8a5c7000c00792e2ae470234261925aae4344ac73d571f80f6376ab8ed1a71cc95c6e8e79719ae1a10bab8bce7506da3992b8ad3a71cdd4936304845506021314b86842f249a202ab86c3f91ced5c2e739970582de05cc6ed845b1cfd5be60b78e72a68718441fc84d308690e269a18388a9470eb405381e09ddf3bbca518e469ddf))))) (q (q (q (ReplayFast.packedGroup 6 0x8149b9827b0b624a0c92f40719cfa078c0fd8e6900e239d41038203041639949b98e81049a39fc293815524521e02126c64d2a5d01c673e827b049a19346ed889d03f639a40388e6d00c6078c18492770f36449473282091d0216b410b928381ae03a41ed83dd067e39c2892c0711cda018c73e827b113a078c18491d323ce0a1400991c2913b39f413d859f1cf201c473680eb011a02240648e7b1cce100c1008203040a399473a8e812eea149c21f84771cfd193673e827b0c9a0224001800d1cce08041018e651cea4494978464d83f639a473e827b00e239b444e8e8305321934740807b24571d4c914c825114522760fd8e691cfa09ec2cf8e7900e239b444e8e850c3e39dc9148309060639d4737820b20923a044428f210b5a4ad2914ce771cfa09ec0388e6d00c6078c8d2d1d314a3478c442489d9cfa09ec0388e6d00c6078c1858459a3a6478c162c8851ced07ee73e827b00e239b40f181fb03f207f49148e6484f703fc08182c4849b181c2cf8e791cfa09346ed972d1cd209ec23c84771d0639dc73f85b108b2167c73c94651cfa01c4736806303c603a473d8f2107f613a440f881b0ffa20444d9830305fa39ac7378e71048a0b5c15a427b8b3e39e40758444849b22740388e6d061209ec73a8a510499227673b8e7d00e239b403181e3110a1d243bb88110112003473391c10402399222cc08d08b1167e73e80711cda018c0f184c5113a39941038201041207ec73a8e671d0239a418480890b5a040c8e992771022473c913881b0b3e376c22b84e9234a3a14b8c86071cee3c84824923aa34b39f42cf8ddb08ae01c47368063113a39940fd8e69020613141008e670112078c1038e750612474c8f191cf0c22213e03a8009085d167e44e8e650b3e05c44274d0188964b1a427ce7d113a39940fd8e6904123a042d68e7f0b8a114c2928c028b3f39f4262889d1cca0804733808903c601c4736806303f639a408182071cea0c2493b884f23a6473c1048e81234a39fc292859e913b39f426280711cda078c44e8e69020634042958e8104160814914ce751cce4dcc184979aa34b112423d8e83251639da680ce7d113a39a42628103100e376c6809728913b39f426280711cda5cb40fc81ff03fa376c7338e811cea03fc295889c9a0339f426280711cda14a49418e692e5a07e40fe8ddb1cce39d407f889c94ef5be46ed4a71830a39fa528d1a500f51d9612982ba8c9b01c473681e30412082c732947b1ce91166a328e7a844311bc1104431820203f4162ce692e5a376a03cd77b00f1093610382032e5e3992038d735049a39946ed864d00e10936ab484588443131c92240719cd207f473a81ff1d0207e47338071044210c474291b709aa0c343bf97990f4a03f491442219cd207f473a81f91cce01c407580e901c603746808d05049a090c1258e6b1cde0e841c18221299a087c53b89b514e215fc0e187930f221bf43f982c514a25384176464d9bb601c407d922b1d0a10c41218e6b007e01cc3a487770c9a1d94bce464d83c6080c326937302a948ae6ed80fb03c637749158003000a00fc8e18e6b06020c1ca138e712f2a39ba915c07101f6078cbb78073001a48aabb7c05f00e2078c07d9243232a399c18682031ce91166b968e6900e2062c1b083791cea5e1473883dd150101c622c8e652df201c222cc45900e15da63c0880d0865116622c86072ed218843118e851cf239dcb968e691cfa134c1fc810308965e5c2178e751012080c105913726e60764740576985123a0cbc28e71053a39acba8c05304e61774b4e5283af0e39f222cc0d701d24e741468e6b004200d404184591d060a7473992831ce11166b968e6908f65da473f8e771cf239f4b4791392cf501c60f180e91bb601c49ce93a71cd65e9473797511d0a022c1838e651ce60d84bd08e7d1cd25dbc07f81f926e6470a038c4591d06376c02f81e30c0e18843118e851cf2134c0388e65040e08040fd8e751cce39a4186808901f61da2038c4591d06188474286231cf2134c6ed80711d02082c0ff97a11cd101c673c852b1d0a181c0f181590f022034bd1843500e2004400a91c3222b0c34bc644599bb6035c07482a11ce639c41b283611cca1d9488a8e68886303a414686211c3e39e422c8e8302be3994218852b1d02082c0ff8e692ad21d92218c0e902be3994741828d0c0e078c0ac8781226e20343a795691bb6117403c800908611166074828d0c423a0c70f8e790c0e078c73f845902be399429481590f0220348308e76af4b39ac14f979daf3a3a0a914d2291ce15e8e2958432a47748ec73757a18eca3a0c6ed80fb1cea03ac6818e732f3a3a14bcb8e790c465a02bcec0eb01d2188434c579783c60c3426997970a563a041028e6726e65e6e04491c2af2f12e48e2808b2c33004473784350c0e4e9aa13c7651d06376c07d80e9284e4e7473c86070c423a14269922fa03239da3b2cddb01f639d40f1922f1d0a586414f8e6b2f4239e43b28e81040a4dccbcd5619a45e3a146ed80fb03c65864735803f248601cc73387490e9608143bb87fb1d0205648e0852b002a39e431594651cee39ec4d98e7cac3348bc7428ddb01f639d4bd08e7908ba1d9403d8e810e9208143bb972ea45f376c07d979d1cce081474084d52f2e078c02f8e77245e4e94b0c8748af43) (ReplayFast.packedGroup 6 0x475c156866b2469005eba782a901b2007c00b82952e560a5c6ed8e7911163a0a00bcddd00c610c49c182a9024a399c0448129024e030c01991f10f8e46746f18e75002e376cb9688a11cd1005e9c18063024a399c04480c323a60aa407680331bea39e4b8580169beb111c21f86070892496a6f1c0ed01b20c6473782411bea378c73c5383855203b406c81251cce04a40938033004a00ac0f881e503de3a047348e7525965cb49c1831d1d0a376c7388e6d1bc639e495d8e7c9bc701c46818de31d06186c22342a9855258f673a83631ce550d60f780c30066527c91dc4cb246b126c73d478980e20a5c14c8e712eca376a154c1251cce049c1549227076200c43c4923a96874ef473c42a98552205c0928e6703de5cd47368063011204a409380c31a0649dc73e84c5098639e473d862528c90aa6154881784f639f2154ce85168604947338089018607bcb9a8e6d00c644543b58817246a3a0415486111cf2519473d8e7d0ac65aba91ad11500664af473c8e732e6a39b43088063024a399c04480c303de474c8f191cf02de5c144278ddaa22b134c267976c96873a1430382a9824a399c0f783b12e6a39b40318127018600c43c48e6f04822d0c1548e73057a05bc6ed8ddd293e0a4498a8e6a9687022406191d71bba48623c4c2bb284a0ad20cfc6290d81030e061819f222a3a12313c4572e8e376a0cfc0c305f200c40cf82bb1cde0c14bc6419f80560be401280c30066007c0188d032bae067c146838f8c4e1b020cfc2f9006204b41e894352aa5030e06182f9022a00cc00f8025005601c4736830b06120bf41818e851cea39c473787892eca376cb8b83812bae0e541c78e67168639ac38b8e81093639ec91a963d033d5c5e73682f9060639bc01882ba8f1339b41818e6f05f200c415d830b1d0a136c73d84e11d0239f41818e6f061239d408a8381072a399c2b1819f0f12205cb57c48b1ced46960fb83631ce9332e0fa81eb1cca5d5c7344c5780be131c13d91a4849f132473d8f21268619ac1fd8cca844300d42239465277a110c26084dd1cf63a14740808d2d5e39b41258e6f0cd6088423a84791cfe376c73b937d0b520fec66588a68443092c7378307048639ac1278e8104f63a0c62b8ddb053e00fc11081f503ee5c5a62bce831d025cb423b8e690b8a1804b7b8c56ad5f023426e8e810892130413d823900c60c2cb578e832d8e376cb968e692e2b07ac88956c78c160c2c14c827f0f561facbc956af889211d423c8e7f1bb639dc9be85a907f6010445393cb103a0a444098e6b091a09143358e6ea7471a2c11c80210c0e1794144862f1cda4c4418582851bb646cc3a493a31cf9597632e86391d0558460f991e300c209ecb608e6f0e92200c006801510220c2417f8e6d1ce25e146ed93a70c0e18ac4418e78ab0707cc030827b27461d248f188030eee470400680152a5e3a14b698e79098a220cb6086072e294e8e13d82c4801307cc030827b00060024002803f238239ac3c0877b2746203430388831cf218ac742952f89920c348e9550780c639bc0458749102239cca70ce7503e639940f4947b82d639a2a13c2952cd14a3e73c8449251e1844736977f11454a3e73c83f9098a112421791cf103e228a703ce771cf20fe42628065012a112413d807109b2509c742947b1cd2381c033810f2eca496492e83131cda39bc73a861103d25bc4b604e07812a1364a138e851cf239dc0388d031bb6538430386111cda4e8c18892591cd6016c9d3828d1cde00c494796c71c0e3992a70c4c504f64062a3dce79098a39dc13d80712e5a04446ed92592b0639b2a13ce791cee0c54a1397431cd1509e03884d9062a5d946ed84c504f65974262806504f6412438b8e6f1cea022c0f4830523494e4613d93912a7a39e29c8c4490b6209ec2789373893a124a9a1c27b1cf63c8426184e8a3db137c03883152eca007419e93111d0538f604684c704f6137cb968e6900ce01c42938e3d1cea0c843b08e71021e5d94bbb833d1d051d862938063011a07ac263827b00e20bf43b091ed02b606c4b578e6693670bf4080823b04fe1e8c8ce87fb13663a042639411011a5c824d9c4df257244ac21f861f1cf639dc1fb89b31d054ad673e972904f639b473c823b1bea1eac412972d2a7a39a2945d6c11cdd473607d8074a26b181cb968ddb1cda0c2c89a82911ce639ac9c882d71cde09040b58e651cee14a414291cd268544d67368e73222e0c3c73791351ced383e70781d8a507270cb22525f860e5842914c607245239b4188833f06760ea475f86870cba0dec73952298c0e184474284e10fcb0c5434c43bb861201a473281f328960f6c1dd87e5244e1decbbe9276a24b12e4216489da5622274741892980464c4473896b12e5a39a408084031cf6023473b84050066340c73e84b71e42130cab48e7f0b62117c274892910362044bac81e51cea399c95c95072c3d227695884031cee12dc7908e7d08c22fba326c07105f20c04bb28e7085270a4c14b8e6b250a39c22cfd19d206901c62cf8ddb00e239f473981851cfe117c73b459f80e239f40fdc4631ced01c673e827b00e2131c7408209040a399473381fb1bb646dc126d1370e9e0b120fdce7d00e2130c73d859f1cf207ec73f820788ee44aa0fdce7d00e2131c740820b1cea082473281ff1cd2)) (q (ReplayFast.packedGroup 6 0x378e73e972d1cd201c48f68a771cf2471c73d4b43ae5a39a4bb38b431cee39f4b968e6908f239e494791c71d02381c73d4b439cee5be473281851cfe2d0c29485271cf2227644e8e80968739f473f845f2e5a39a42d884c904f65be473281e71806171444e8e79238e0fe48928e7b09b2193253bc4db062a5d92441ce6900e207ac0f28e811cce136498185a48fd75cb473485b12e6d1ec60d38e668e9b079c29491248c4f1314225928881835cb473484c509c23a04ba385ad2e7901de73c8e6d00ee39ac3a68e8525764ad46ed407785fa019413d84c101b65c6c74284db09c239ec740808d07fe189c060931b23e220448e9860d233a1d248e78e83085a149473f807725da376a060c1eb03ea39a4732972d0182376cb3c880d0ea601ea3a6c2fd0646136c73d84e11d02189c046827b09825c346ed803f295649140f58e68849739c421884df09ae3a1473d828d0486092c7358e6f053a1ec239bce7d1ce618961b283611cca560c73a4317852a10c48f1807a82ab39940f9971c822b14ac0b98e64818b0c7c310941e81831494ba44079ae8239a2002cddb01f639a4bab8e65086239c41888e6d05320c54742860b061e39bc8e591b30e921e9c89b80c12382001403c40c383d64e6a00bc033018a39e400b84c12475005e73e8017022a39a200bc0c51cf25cec0aa8e850e9a3a0418b972d1bb6005c73280c300c2189440b8737254207cc2cfc7171ce90c5e0aa8e85062e39b43a68e81004a00ac08a8e692e5a3fdc6ed82951ce104560aa8e850e6e205c31280171cca030c08a81e702b505563a68e8102aa205c31280c51cf2005c73280c3022a00ac038859f1ce239f43f58e6903ce201c6ed976509b239ec046815a8fd705542cf8e710c4a005c73283171cda205c06180c51cf218443f5459f818a39e418b972b1cd9055631283171cda031473c80171cca030c0aa88831d0a1844bba8e7506265cac73841558c4a0c5c73680c51cf2005c7328115018210c47388315061e05547428e6f0efe18442cf48838c4a005c73280c3022a0c8418d8e751cde07cc9324625902e031473c80171cca14a473f83171cda1d3474081150c4a079c0f98e691cea5cb42df87171bb622ac7428e7b0c220ffc73e8883101244dcbc58e728c4b005c73280c3022a470c3a68e81006602348948e7a8c37466c81a43178e9a3a0430d83171cde022c06183111ce210c400b8e6500c20c7473a81f310221e5407680710c4a39a41ee81f324f21692312c61b002e3994076874d1d02031473c86250a5239fc39dc5bf2241189630d83111ce210c400b8e65063a39d40f983171cde022c06186248c3739f440b80171cca030c08a873b1bb65cb473481e70c363a1439b91c28c37186c733812d018a39e4019801f004a00ac0188d03051a511c30e888b9d065e149268e708e77005c7328e7d102e030c08a888b0e7607ccbc648ab89b24482445c0c51cf2115c3a68e81006601c404680031cf601d426c84950ea6169424e88250b4e13a23a6c74d1cda222c00b8e6503ea031473c852b0c36399c0618115102e056c0458e6f072a51d2445ce75018a39e408a80171cca07643c0880d0ef61d3473681f50a560184061881702b65b04b0c474d818a39e43a68e850c22005c73281f50a56030c08a88172352056a3f5d7751cea39cc1f292008e9b005c73281f5018a39e429580c3022a205c0ad87378066023473d84db0935189608a815a8c37005c73281ed0112031473c80c3022a205cb308e7c888f131473e42a98102227473e84c71d01049e020827b252213ac9b98e7a818b031426e8e81002e399426081f51cfa09ec08a80c309ae39ec04691c2818b00cc21f82a9226e1d3c3128ddb018a39b40938e711cfa04a621882c4824f00c40938311025103163128ddb055244dc3a7877f233a1124061861b088e39c406281268c4b0aa43c0882508925cb423b8e691cfa39dc73f85b127224d0a223c2c51cf901de22380768c370a54a138447800e09f2154c0171cca186c73a8737019a079c0f681271cd2399c738972d025604b46ed82a91cda0a5406180331a06111c303862505063a143d587eb0d250aa618e82a88e6f005c73281152381186e00b8e65022a4bc2156c29925c61cda093c0171cca01840618033055a0c44189830f1cda39d473781f30116049c40b91d2855b005c73280c3022a00cc012802b00e2340c077976501e2044473e8ddb1cd2079c8e091c3226e0224001874f1cce01d4095812d089211bc4558e82855300ac012807101de005c73280311a0607d40f381ed1d0239a4733930f0256067c14641299bba3a14315828c824f479c94b9034802f00cc00b8e85024e2d0c15480171d0a0c54738831f1cda04a41908e750862030c739816f1bb65c140b5807b0e9a39a2094c29514ed049e15480171d0a0c7c736831b1cde0c547388431064239d407681251cce04a40938d030c0e18949e78e791d060a5ca1a4017a7060aa40928e67011204a409380c31a06005c738830f062239bc73682ad0f46222c30391cb2df2376c14c8e831bc6186c73c4de39cda018c269921901f639a489a974891170ab415480171ce20c447368063024a399c9c180890186445490c96f91ce6376c07d947a855b049473382a9002e39c41898e75061e39bc1c183111cda090407680c30066) (q (ReplayFast.packedGroup 6 0x39ec26f8e79248e20343a9846f04f601d4008974d1bb503061f38e6880230aa4303801101821a4473840c19cfa00441548607049e39e41258e850ec23a0c19e806700e2131422a83f3063e03bc26d80c11cf6207c1ff96f080230aa4303824f1cf2092c74287611d060cf403380171a06043c7388e7d098a11543268e6d00220a747358e7300a6090c1ae8037071e0fdc2048e77085e39ec8e7974a8023193473687611d06043c7388e7d049e39e422a84c52e5a39a40088e650fd65cf441187c711425dc2008c7611d06043c7388e7d049e39e422a84c50552181c008973d103e473c3138e7680230aa41258e851cfa043c73880f10c0e093c73c87611d065cb47348d050b5a3a0400882ff0b3d00460f38455098a0194196880310220044217432d83ce115426287c1103621bc19684eb0ca21a0c5f184b9086519361278e790ec23a0c73e8455098a043c73880f101b603641548607067a5cb4734878905fa1dac44e42a9849e39e43b08e83067a5cb473482a91cda183432680d901b603c408787891ce239f444e82fd098a11543b5c7eb28ee4c6a326c24f1cf21d8474182a91cda18341258e85067a5cb4734806700e20fcc3268e7087e739b412787611d060cf40338071052e0fcc07780771cf90fce3b08e83052e093c73c860d04963a14b968e6906360c847378e7507e6472a348c24f1cf2092c74287611d060cf4b968e6900ce01c4326c31514ee0cfc73e80ef1cf60f6c13d84c508aa13841ff8e81085e07ac2d688090f36085a154c24f1cf2092c74287611d060cf4b968e6900ce01c418f93a72abe4e74b9c8e6f004239ac15480ef010611248b0972d1cd2092c7428e7d09c23a042d6827b0982022c1278e7900ca13bc889882105f61e6c738821707b65892154c08b049e39e403287611d0603c40878e711cfa0bec15f829d098a476a127c2a904963a1412784df01021112154c7611d06092c74291ed1ce239f4218833d00ce005c303862b1cda0bf414b82a90f8a1f248f3882504fe08e411d8e6b00a600dc2018e771cf6101e2308c7a85530aa4737824b1d0a47b473887611d0618ac736829705fa181c1278e7d08625cb473496f9065a399415e976b080e26cc735440780a6486a154c24b1d0a47b473887611d0618ac736829705fa181c12784312e5a39a4b7c8e6503ce0aa4a4f424f84963a148f68e7109be1d84741833d2e5a39a4033807101de0be418f831b064239b47378e75052e0904127860704fe0fce8f387c51141093eb968e6904963a141908e7503d20c6c737808b23da39c43b08e83063e39b414b806305f210c473e88a10f8220442618e7b08064ef2125c7611d060cf403380170496181c30586091cda39e49d38e6f1cfa09ec264824f1cd6014c121939d006e03641fb840307e639dc73d84491fdd093e3b08e830496182473c860b1cda181c12780d914b60a32127c7611d06092c30386091cf239f4264827b0c1639b49d38e6f060e0cf4b968e6900e20fcc22484771cee39fc2d884ef049e208c26b87c724b239c414e88a887e7020c9b595368497092c73e43419ce239ac198c30f2f3d0a4e18091d2850b0cec15e925e84975ca4142899d049639e43b08e8308aa09ec2698065067a5cb4734953d103e20948e7842f08660ffc29285291cf63a04732888309b219343b54285849639e434587610c661d84445424b8ec23a0c14284d71cfa39ec1258e71052610ec9428e77096e4df4ae496f708c22fb2149c2850ec23a0c73e824b1ce20cc4b968e6909ba3a042d68ccd0b8a11dc149936b1cd90cc656284d71cf639f43b08e8308764a14b7b84b726fa572454a424b850a135c73d808d2e5a39a426e8e8103d639f42d6827b09820c0412588d126fa1cfa125c32301b603b43b08e83052e0a747368e6b049610ec2b242858ec23a0c19e8067002e0cc41428e71052e0a747368e6b00a6090c01b84072d390a163b08e83067a1934b968e6900ce01c4087925d2eca496473783131cda022c1208e7500c607a473e828504f6479ca9743318ec23a0c19e8071068239b41988e71021e4962198c3411cda5cb473497311cea07a41ee8e7d099239f446a88d106610d063b08e83067a1934b968e6906823a040f583f31cea1a4473884310f4e2282348c3411d025cb473481eb09aa1d84741833d0c9a019c038810f24ba39bc40b949e87e713543b08e83067a5cb47348071253e39c4189976486831d84741833d0c9a5cb47348341019a07a40f28e750d22399a1a0c7611d060cf4326972d1cd20fcc73884310f4e228473a8ddd06811e9e03187611d060cf403380170f8a1f048f3931904fe50bc73d82391cd6100c029803687e71d84741833d0c9a019c038810f24ba5d9473783131cea472c3d39227002e01c41f983bd1cce0e048c7489d85fa131422a860d2e7a207c8e791e7257d1d8673e96f91cca1d84742889d1cf211e430f89d726a200d44948e7b1c3e3a047368e3d2e5122765a18e712d625be47328e7d2e5a39a413d97290e9b13140f384530a521d340088e968ec32d0c73896b11cfa09ecb968e692df239940f3806109921d8473c95691cfe54f4294961a8e9b114c3a6476188f222747398de31cda11e4b908b431ce239f4b7c8e652e5a39a43b08a709bc711e4311936b08892d0eb968e692ece378c7428b431ce5) (ReplayFast.packedGroup 6 0x474c8ca948f0e92479c003807b04fe11242148607088a39e2094c00f1cca001407880111bb6031c8d34115805e003c732800501e200446ed81111cd2079c8d3402f801e399400280f10022376c02f82951ce2044473e8e6903ce00bc4088749022900be0078e65000a044473481e7005d045600280d181e200441628dda8183003c7328e7503e6001407880111bb6017c73e8459005f001473e800f1cca03c40088ddb001a09348e0400fae9e0304738802f1cf2005c0388b8b000a03c40088ddb00be09e414a82fd01a218447428e7d0226115c111816b00f60c5c3a491b32eba09f4007871723a639d48f581ef0f6103460608e7105fa00446ed8295005e39e45c5800501e25c2c39840c1ac7a00140888e691cfa00bc73c8b8b01e200446ed805f03d25cd473680c10c0e18447428e772eb6221473d91e320924a2a060c00501e200449178dda805f5d4c73e8e7f1716001407880db0022376c681846d01823a140178e71022239a40c8862506c60d7c7368e752aee0c240f486070c3e0ab474140c1818200bc73840c18022376c73f846d002e001407880db01aa034c681811103220d7cbb1957725ca1d249d18037007201d2017c011000a0c8cbab8112800b39f40178e79000a092c73682fd0022376c14a80d10e9246cc13e8283000e181ca328e7b018239da068ce7d0022376c094800480f3112489540778082118cb9f402f9cfa1084002824b1cda0bf40088ddb052a10c403892bb00ee115c2628e85005e39bc049831b01de01a473280d1115e01e2068c1f31cea07d4bc8407980be48c2017c24b1cda09040088ddb08ae00141258e6d05fa0a542189754800b00446ed82a91cfa39c403c806d00e2034400284c909863a1473d8315012a03ba002c115000a39bc181808b0022376c73e827b1ce200bc02f861a822b39cc73892cd29c103460028e6f04820c0c0088ddb1ce639f413d8e7100f2017c07684c109ba135c26f8e811cf63a1406891a503ea3992068c08b23e21ed414240058022376c00282910681001673e827b1ce201e4036802f00e239cc002925d01a2130426e84d709be39ac7408e7b1d0a08ec046942f0616467411088ac800b39cc73e827b1ce201e4036802f000a3a0c0088ddb00be01c4737808b0606472c8f3919d0332045407784c109ba47c47408221a34a504473241159cde025446681151cf50666737808b04f600446ed805f062a0c4c7428e7529c254ba08ac61f1d0a19ac46740d1866239c2062c041018101e61108e79005e01c473e80d11cf60314737809324ba4964736826700d239940088ddb00f21d04184811480f3079c0f98078818b39e401780111bb639f40688e7b248e202c8ce80c5206a39b2062c281054a39e401780111bb639f40688e7b248e20144098221000a3a0c03880c524b24d9c7428091060e19ac2478e670e82066448a428181a239ec73c8e7d050247f47364281805e00446ed9247100a475c12083030e8249b47398e8529c2497c189922481a339e473e84c50022376c13d822100be01c404a92591cda03441338e6f067e49b473983131d0a39d4a7096c123ce226a133c07128964972068c22100e2025492c8e6d1cf2131413d802f0022376c02f80d11d0a0c54077802704ce39bc15d83c1077639d2133c4c50022376c13d805f1ce60f9473a94e12d82479c81a40d1898a00446ed845704f600bc02f830b01a20a447358e7307d20f947348e7503d20cc473795072d82473c427422181da49f208ad3e91ce903460088ddb04f64aca060c463252101e60608e74805f00bc9368e85049639b43088e79049639b4017926d1d0a0c2c73e8e7700f201c4036925d1cde181ca328e7d099209ec0088ddb1cf63c841fd866b091a294440a407989ba135c7408e7b011a0882017c24b1cda181c0088ddb005e4b4c19d8e8501da0be4189830f0c2239bc73c8e77008201e4220935107ee39ec73e84cf0022376c13d84631fdd01e60088ddb089239f413d84c92a0e473403c402f849639b43038071066639f401780d11cf201b408a8e6f01160c0c1108e8109ba5c0407742219cee00446ed8ccb18ad04560368011002e01c416b925d00b610dc110913281a300bc002824b1cda181c74192291d020344133965c81a339f42628421089209ec15e80111bb6179c0688e6b05ae39dc23f8e6f07f2022c9f48e752732473c7398115085900be00283330c0e3a0c331802f1cf248a4133d3e929d50346148823b007e5cfc133879f0ea100be303824b1cda39f40389351005e137406884df1d0903467408e7b0986023413d83db0022376c02f830b27d239d40fb80d0805f01b4077802f088100160088ddb000a0aa2125c0110e6e376a002c005067a01c4305860d1d0a39e418a82f082ab0a0401f91a2800b39cc002815501ca487a0aac0111bb601ac736829900d2205c73a830902a9001619e80111bb601c41258005053239b4739925906c2130440b8e77065a406473c432d89ba1c82002c0111bb60014154c7371cd9093e8c5828c800b092c742833d002201c4127925d01de39bc00291cb23661d240088ddb2ef60044b8f424f861600446ed84c1102e093c73c84dd09ae39f47408e7b08de5c8cb6381f103ee09047338e751cde0e549c4823b1cd5093e22e873084970cf4038831501de39f40088ddb09b6)))) (q (q (ReplayFast.packedGroup 6 0x3aca89ac4c9297944ce2699018a24b587c0eb5115a272504a889c33920b1443604582fb23a53e9e38687011f4d2156a3e857f2681203e34484be88e714dc8aa880f08e5184e30988550b6543ee12b91eea163144431a5049a31a1aecac950458aaa3512821d3d5291940de3638c70a0271c44808c70f097d403e8c187d69bcf1b146f34ff98e3a216c2c985b490ff21fca5d85b490c704342b246438c8619fc4314fa98da6190436f4f8d8caa52027b4cc8b0cf630c279fc5dd02513cee33d8b549e432f0433d8ba09d87006c01280671d853bf6133949a9ddf065cb0787d69d87053c0c64eb3800e42726fecdfd02de3cea754c0f3255d3a5e25184c321e13a162be85851489093e35e824e9bbb0d141318ddc8d3b160c09b869c9d073a0c5d34e819d022e22741c9f7026e2cb2740c9f5026e2e9273fc67917c139f61848305202939ee6699473149d39e65248b83190a547466c47658d721afc3b24e778d7a18bc1b3871a9ceb128c9db4e738daa3022738c143029600da54ac1e515290eee02083ba913b0a5c44e4e6f89a25e8a3a6c1030e9939b62bd954692f711544bd42d18cfa0b42735c5771f19386e14d8e1a9cd303f4b5b4b0f89922c3a38fc0e90e3d07062c181c09ccf132ca374e65893e5e0a680c4c51a01398e2d382669ca303ccb544e3d80765ae270fc5592d9d3876292967c9c2b0de4b44461b8e4a186a198c1c5066106be10081ae9c0f161cae84dfb87a6592a6fac6c926651a6e379869a9be30e9cb1a4de1875259026eec67928a1376e33c95729a0b1b2cafe4d038d8a4cba66ac6c92a19332e33c954c98af160c6f84c1b8aa24bfa38fc3c90e3d2e2e2bd917c968716249394ad387462b4a550c5832a3d029605284be8b3b1674b0b47ed80b21fb254ac0f52de503462c480d10b992a2610193748397081408f81cb03512a1618d93288ed307dc3b441ef83de522c77741ef83de2a14233845f1c9d2a16858846d1c8107be0f790b294ff51ac8444a778b12456a431c6c50e724cb443186a1282929c643086c50afa505433f86a710e1296e2b384872dd529461078dfa925324a405749b38aae5802494c6892219176e2e885db2bed233e2f3865c8beb1c9c2fa407180e2180a42cc8592949210e99686dd0d4e210a466c80d0c4d22be1be882288630eac218425585120952456c589242922a62bc8197264d228627b93dd0ad204c4b03489b8bba564a445c227282d2216344933491071b3ca2b486f87ae1c6a427c0ab092107be0f790c89047195cace48178ca6516228bc1370a2d04ae1a5812b03a920561479148900f02642c290fb05a91fae36386c917f10c76a94935e849f0dc41b9831d049d1f2670a935726951f162c394e28f831b2499d45f58bea1c723dac6c523e91ec61e085f52b8d1e9e131876a8f3f13142754789808e106cb4f809c8ed71b2c44386fd10ca1f543b5476f8d02099443087cd0ed75b942f947618a7a529239bc535024d1cc677e8fa91d523cfc8078de120211a46b068bfd082630c2335c57d2ac9193626288068c77079c10945f9868a17e2312c5730a7647a230dc5a10d2a1c62309c6d7106621ac30945f58e4e0fbc1f68ff70e3512e67458f68891f123c25c8a948b3f025c1608ffa8a234b9421f44b99542123c2088a88891f2a1455044598b065222223c49b096d10de396941c88630de49da43f389a216ac292842d2db615221ddc467273e47948e64383a54a468494d436382321dba02ec05f00b90d7e39c86a70be10d0608f81a88663047c0fcc1f903510c5e02a80b686174b942214303ab823122003c0070606190c31f8cd4860718ec66c428584c60a141ad42f1872a270a162d3370c010ab633c93c685530aa481b90130522398a154ca7f1c3a0a7c7fc415f82be0d2ca6242938d4e4402142d3ed0be90a0e83d904507063e7a140c9cb06ed09fea54839884f7160c5004267870e32da126c09509b24e32008c0111d863aa415f8eb284971c0438783ec8483312433f8cbc84470814add422186964dc20fdc6bf06e107be77784631ca106661a2867904ca57a41539257036e0d62094c6870c05049e27a84190b02144208ac70301a31c0425a40c1874e1b4497440738de61b24a9c40718d7a0dba017c4c703ee204200bc1010525004600890430586400a008c2c705823ff2007c7032c59002608192de800f306c9c28c26800b00bc00b8e6d2f1a001473e80171cda03040078e650022376c00380cf019603c418680091d0a01cc3a496112421005e739800f1cca00446ed800501e20344735803f000e0c2473a83031cde030400b80712486399c1ca918e81a3001c1848e7505fa39c41f283032ec1030600380111bb6092c73682fd06120c0c1488e711cea39bc7358e7307ca5d7a017ce71000e0bfc73a82fd005d001e00384471cf203340078e65000a03c406d80d901a600446ed824b1cda39f426484c31d0a39ec20191a70f124a8c74140078182001c017d7311cd9001e08a8e71005e03040078e65000a00446ed8129000e07d40f38e811cd24dec0688753104a049c73c92bb2ee5049e002800f1cca079c734937b005e00446ed8199024e39da0ccc005001e39940f38e6926f600440fd8dda81a300140078e6503ce39a4068937a800f0454738802f001e399400280f101b600446ed805f1022) (ReplayFast.packedGroup 6 0x3d3c0bd8eeb03723d2495393130c4d10be0298f61010603649ce824305b61024303916504e6179c2178f871d2a3dc425cc4ab008e112c1fc86272db21072217c2db085e06142048f5705b6134c0298f61010603649ce8243214e10bc1398653030a102431b825709720dc41a184f308963d4a279cc2728d22d1225cc06700a63d8404180d9273a034c12190a704e617ec32980cb05b61024032861d01e2036c8b291032c8a13cc875855f0b4e4474af784b918c62fbc6188c49128e1cfc61f86d5089637cc2cd852e885f10247b0886300de3e0421781791eb110be0c5836106f237f47b6844b179110260298f610106036c06b928510c60db40b781712d46416c7bd85c5212a2f245ed844b21810b6e8d182db1eee06147aa42db9ec24a14431916506da058c0b7817120b63c7476e90a91fb206e4b1d40cb9ec24a144319165019642d415e82db085e10241b6817121520bfc837442f885e0c0476f90d31fbe4c340bd8f1e885f41bc7dc8ebd02f647c216dc0531ec2020c06c939d0486429c9ed82da88133de41808f4a85b73d8494280cb207a014c04180d9273a019c12190a70c3a42d416f82db10c6459488180cf1e610d9e299903b0d810c1e12180531ec2218c881836d06c20d9c204818a819f14cc06d80d701a60d2c36090eb076e17141e88f7a819742d406580531ec2020c06c939d0c0e218c8b282bd085e0c1c0678ead1d6a3fac0bd8ef9022e3f5446691c09d6b3d848b2886300a6020c15e8ead01b24e743038eb502f205ec84f4eb59d6a4c340a98ed9119b23343c04eb5800a3c648aa86269d5b436c7f38ee502f64c3479240cf819e032c29481590f022034219943108a642fa183c42f00a63d8404180d9273a032c303928506020c1c29491a908a611348344307885e014c7b0808301b24e74853830705be0b6c15e928510c6459475683d11e613ab6180830d1d723ed4832930d02f63c12217cf61057a032c9428ead061a0c042178eb506da05c48324eb580a63d8404180d9273a019c0698243214e1874942886322ca440c7a78f471e663a240bd964504e63bac8758653008606e42af85a725e510be7568301061a014c7b0808301b24e740698243214e0c1c16f82db057a033c30e8607250a218c8b291030a663ad47a38f4d1ede0d841b3845303163ca420483f71e6212e41ca842e9d6b0c0418680cb1ec24a14431916506da058c75c90631f6a3c142d8804303724bca756cf61250a3ab47a8816f20bd3ab615e80cf05fe3ad4756836d02de41f2756cead00a63d8404180d9273a034c12190a70c3a181c078886322ca440c7c38e951eca114c1b0836703163ca420483f71efe12e490f93051ee13ad60b881851eb93ab67c4836d21590c1e15e8f61250a218c8b2904b060e3d0c7a2816f02e2427a183ceb5060e0c047d78ead20824c340bd8f009d6b3b1417d90511d6a3ecc0bd930d1e053b1683a8ec51f7a05ec9868f0a9e8b3d849428f431e89412e0298f61010603649ce860701b64a148258f43209a3d167a282fb1ea1413629980531ec2020c06c939d0c3a090c06d80d701a6218c881806706da0dac13986c10ca640ee7bd90eb0b8a0eda7a1cf61250a0c3418383011e860db481d504b819e032c29481590f02203421a843307ee0ffc229849b21aa0c1c826503da09641c4183903ca0970bec180904aa47743d4b224e6f83ea14aca588e6e9f97079c0f98fcaa39302248e44409812a1b042048f28a17342e42558edea46b3f542558ea4a31f09fc8c750f5a1ea0d02918c4c900c202240f6811b226a470c0818fb8818716b40614e139f3e421c7e28ed103da384a917d1a52e4e1a4a709c047036a384a349c4c906021a4a830d0cf20c242fa7b0c2431ec23df2914c3a5073145ce2449172a44f0c9c59251ff8986128c27491ff013d438e0458087011a3ac274bcee721c642ac79390d701f20c3474b51e9a3d2289a912c6d9234d47462c38522a36b43ac2904f9b87f23e2a7b0c24300a646d47494dfd9ec237f27c5c06509a647427c2ce710a3d3df614680ed01d2557cae287211ef747b42d24f7382065c527b7cf4d1e6616c47a74f31a8ea0bca217c42f01f2040c743442fa43e13a440f8821239e1e6c2178f9b1ece3a349828f729ddb1c94b294e9384865d42745cf6f1f0a3a4c7988eed1f161ea47be44b99d1612e474784ab1ef5487e3ac875f239e209421784e91eee16c479b52118d1244728fac1e723813a5e0218e96a3e34c3478451ed8e4a1c6a7b0c3dd1ec147a672f91e78b0a30c28f2ca0d1436283c72f8df49f3741bc7dc8f9b1d7a16c454a51cb8a72150c55551c7949a19ec50c50a7848638fc139506da14e14a41ee906ca353134cbb48158a14f3d7c29490a6a34f2f749f18be4a34b132427751a3857a42d28d0c05304e5467639285c2895f1c3c380867707a2567c257871aa337015c13949c18afa27028cad0ed19a632cc29a8c8ea3072f24504820f182d45f63658583026e529a13fc27f074145867428a1922b715fc6294407820a101a8aad31325dd4386049929ca1bb022492450c58a4e504a061c4c30206030c9434fed8da24b427f2c3a307313cf60f581f51e793ba67748fe50b525762794c06700a25512774c5ab2bb1086679490e1218a3fb477490dd0b6212ac10c51498b0a16044fe4eb38cc2)) (q (ReplayFast.packedGroup 6 0x7c0288367025605c40c0843f01d6135c26e81ad077e44940d38e131d1506b61d483ef06e21c041a58de082570ea415e8011087e378ca2c83db0c56135c26e812b0432062c2e28ee906da0fbc3818523076e43648558fe91dce430c79384ab03ee3792095d45902d20f9c119822506e207ec095851f1e563a2c1db8061035907f61459165002218ac0658de32b92019c196836d05e204340ba818103fa020c376801d06ce03bc26084dd214641747688f11213a3d6c1b590a10602021c08b81f50a4e056a178c289002218a40658de32b920e440bd82f10dda10261b38da287230cb48b280111bc6032c1b68391081241747688f111eb63f14163930c881344ac3984391ab92455c1b3436b86d63b340828eb686d703dc07c9058865b18ac196843e860f3b440dc8fc485e3014479480d3010506b674b90d8833f1bfc38583f480230d840c2816f02fe05e41bc837d033e45940658de32b925a541b382ed00224594895843f09ba06b439885c51dd228b4568419f833e1adc17889cb0e221c14387933528e90bc61bc836105e20c1c4e5436786ce50b460e864915810d9e61392c115910c1e3809165060d0bc6315871a835b41dc10c419f835a0d740cf41adae8a0d8400f9165030a05fc0bc80cb1bc65724383870b0d721c240f0836705ea0e648a581ad097e0bc468389b11ac235ac6b48465136d0d9e8b2837913961c2c383830781965a5417b42f19a4234b40028d292d7e347216dc2bf1d4d032e02982431ec2020c06c939d0196378cba84271889e249a067d0c321a2112c86c40cb9ec2014c04180cb01b24e743108e928197090c0298f61010603649ce860701e2036c06b928510c645948818067214e187406582db209a0bc40678453060e0d9c1388f491e6a16c4917427188a6189c13891cf1d0e207c2d891a486cf3a541388f70860f1314229874d0a5239bc21991cf103e0c1c27491a524690c1e29985a70b4a3a8c13890c0819f181c07880db01ae0c1c79c8fcf1d423f9c29483f9089a021c2698e6f1f164da47f18fcb1f261694b229361019e270a183c60701e2036c06b8367060e16949b080cf06d614a4b478781101a0e442698e4923890e4685f844d20c10dae3038f871d223dac043844d1f3607a40f28f5f25063cb2183c5330b8a0c1c29284d11806259c22691c51ed50d9e2d385ab0b4a0c1e7c190df1dc614a4269808723890bc60298f6101060b6c06d80d710c60bc47eb83070b4e16ac2d290ca860f014c7b0808305e2433c06c939d214e0b6c299861d01b6035c1b384d5099e432c86383071ef50d9e0298f61010603649ce90a705b641341788f7510c63f5c0f391651db6021c03080cb0c3a03c49429103238a20448e191c90f2a045c7d282131c863c6c0d8906d02f248ea178c0531ec2020c06c939d214e0b6c8269165019603c443182f11d1a3a7c76f8ed500c2079c2d8919708be469440f881b0ef6204400691f485e3014c7b0808301b24e7485382db209a4a14065886305e23d9c22f84ab1e6e3de41b380870b620dac49b913486d73d2c833816309563794784436785e2014c7b08243010603649ce90a704e6194c2fd839105b6014c7b0808301b24e7403380d30486429c30e80db01ae218c8818f3706da0dac1b3439185e20b6c7b091650b6207a41c88f6706da42921c8c45f09562fbc88e8c1685e3021c16d853300a63d84942808301b24e74853861d019603c4431910300c205441788fdf1f9a132422f84ab008e13ac8c09231103a07cc7c887571f9202741b09645036243d40c542f180a63d848b28083019603c421782f11e3e05e484742f19ec24594029808301e2032c21782db0b62079c0308087099220443aa881b05e23c4c22f91a485e305e485a82bd25de41fa16dc39105b605e40bd908a85b70e447b0916505b63b740c28ec885b710241c882db0196014c7b0808301b24e74853861d01e2218c881808709e63bd47ef81170992470c0f681f303ea3e447e482f11fb513ce204839105b601840298f6122ca020c06580f103ce10bc78f8f13099212ac02391a321e110be0f38087022e37e48e184c9217110261c882db1ec2218c8b28edb21923f5c0bd8f1b23464c321c8c2db00a63d848b2824310c60e44204842f030a3f847708f23097309b415e930c885f3d848b283911d9a014c7b0808301b24e74853910310c603c430e80cb05b60e442048087085e3bdc7f3811709a6470c0f681f51f963e4c1788fe2885f021c7b0886300a6020c0789165085e134c8d18eac885f079c8e181171e1d10260bc817b21290e4616d80cb00a63d8404180d9273a090c30380f1250a218c8b28409072210bc3138809101644dc42884b902f205ec76744b98c0e00140a986931d4910be1c88f6122ca3b5c0c28ec687233d840298863010603c406c939d0c0e032c16d84c5214e1874881808704e210bc0bd818509723bcc08b91c303da07cc0fa8f8f1f8e3f4c178d64505e2270c1c8959e897313140f391c3022e3c32217c4c51fa2079c8e181171e2e05e484242718c4e12e440285e70eae09c415e92ee8813014c204817b20ea3eec760906b03ce021c2258f9a881309cc2f38409000a3a6c75d88cd02a51026262808709723edc78381e728090b6e0298f61010603649ce8607250a218c8b282db081210bc7998e891e9a) (q (ReplayFast.packedGroup 6 0x21520fecbfd0fd607f413d873f183a282460b8b450fe204dc27988a5105e4c7c604427ba6c209ea0fec27b0e461b341c287eb09e607f44948bf7183a1d9439b8bee83fb0e1413d8c1d0d9a162c391874517de308c0fe8c1084f709ec2b886910bb20edc6138c09182e460c3e7cc110bf7165442c45d9981209ec2c485710d221f3c3b287eb09e613d42fd85d88f9f1fac60f8c0517da303430e87cf09051a4613d85910b161a4213dcc0904f6307445087f1111522862bd8c16911709ec1db8c270daa13cc431d50916891a4660e83b70eca1a4460447658cfe2fba348cbf70ec909ee348827a8fe319e461147cf8daa14e499047b18d022b9a13dc27b1812309c5a2933f141117ee29c874309e650aa2ecc8a50bf62d1c41785d90a291a463928385074e1a443a287070d7258bc0d08c910f611f2600d872529291ec600d8725111616848c380ee8e8b2214805469198121d141c283a7183a3d8c3d8861b0d2248543e487648d23006c24b8385074e1c9435c962f0342324410e80ef0d2214e46098bf10bf6258461246918362402c15e94a3014e1a4468a8db302f6224c67a47b1870a0e9c7b184f50e8a3074003865b0d2236dc90a87b10f9314cc7d347b189e64eb23b2c4f509e61d945f8958516711d9627995488e8b15d42c08be88e87160c2c089fa8e7f160c2bd8a028e6f305c39c882b0e6e3022398c68922791b9e1d680b325ee077c24395a484f715d413d4385870a159c373801b127a0ea41bf83c70be91b9e99183c72c121b6e07480d7067638521c2cbfd0ace519c2b38385172e1b6c6088575183a2b9c5a2868104ca13cc3b546db98221c8c366910f168a282409b936106fa305c8c1922d181214cc3e446b7ad862b8a2b3cbfd18220d9c2b38c268cb31a2405982f48acf30742ba84f3184619e43da95e1070e53621c2cbef182230741c28c2317fa07f62448577083213dc0fe8637260214cc6f9882d104e21f48b8866d2aaa159a0fec41909122594aaa81fc870b2fbc5fe8f630fd613cc5cb8c1d1822308c61385d3091213dc20c8581275a31c447094850db60e12314c3a907e9187633f8c1c8bf72ffc87f8c1e8bb3282c5ff44f38de63042216c3c71c0910ae37991088313006c0478a0521d64632072c39503550356088949080db0fe420d406b8d3e1aa49d84069851e33aa00dd43b0035019e37987b4804f1b442c39214804b1314216401b91a6009c00d802500d209cc2ec837d01ca03540358067067e19744cf4069804a0df44d585d91336234c7d4888f0f9a23e403482570c3901a649c88d3124601b419388dd11f222cc7d488990fea223c3e680e501aa0cfc279812912460c94195806b00d2019c35e837712e20ec41f0820d031204c41ab835b06920a6c7f9828f1bd210ac0f391c289e71a1c47c80e5004e14cc2aa89592d26512415d88c3075a0bba036c92300da23e44698fa9111e1f34369863700d601a4279874306aa56c41d8825711ba0ddc34386bd0c0501b6469806b00d217ec3148377076201b412b865880db248c012837d127201b44af94e700d6019cb62899f129626a419185812a091966012837d127201b42fd895f0bb2268447f94e70036009c13696990b9e26a44bb86f10dae13d4a24928d123918a600d80270d7a5a6c32c45fb80d601a42fd83b106ee0d0c35e88f90cb2095c1aa87d511323ea4314465980d6019c4cf901d2c4d18a649c806d0bb2039406a806b00ce25544b786d50a721b8444787cd06aa0cfc12b899e8bf723e42ec806b00ce17ec70d899b1f52223c3e6861da3de512448b45fb924617641ef87f111223ea44cd45d99272176432a94428bb300941be88d311f2268c4ca93df135513ce035806906861a9491b44838de6595a0c3c53d10b101b603680670aaa120a071c3ad01661a2417b40298a725a442c184f2804b009449185fb0052038c4a686d512a601a403385d9030e04c447493f5289224222ecc20d11d2254c30e40e39272038c06a806900ce1554605818f029208da014c06700d224e42ac818f044e3b0c0358069229e4d6a012c029004a176447f45db8aea22822ecc5db1312141449c85590bb1176e012806900ce15ec2a18629041a061c47681310bb518a6034806b06ea0ec42a18025124647e44764025924601a40338025026206340c38533041a17ec30ec06b00d2019c1ba837307620d0c1f087cf04561fc412b8e031122529446545fb805226aa012c505127200a42fd80252a2e26242ecc06900ce1762012c923005224e42fd86c90a0a11240348067004a25dc0c7818d1d8608349f381b1044e26244c8857b1c6e368476782cb112517662ec818e8bf714cc2fd94cf0af615644c445fb92ee15644c4966d289224722edd4a50e8a5c422ecc2271d8500a6916855d00524d844c4943d125a1654497459b8b0e482a2a9c5870b8514be2ec85da89e714e4a2a44d3853638621cbc6c1072e5aca267c3a30782576c3d844338866397471090cc86330c643b244339ca625ec72a442fa74e47aa1c8c6850b1a52e21b6ccd506ae1aac35894c6865b19642a986e70e021c0c9aa42f18b1e148a10cc5e1048617fa0fed419269e19b20fbcdeb0b2240420d6c0510105069e5168a648257385c3d085892331004600880cb1bc657248b28289051607f408796950676020c1ed9459057a) (ReplayFast.packedGroup 6 0x1904610463f8c9218fc5624b0ba3962c2a5fbcb470c012f6633b8d04932318dc2fe8c410cee34145fb864917b22a922a9d59502bd03ae2c380eb09c2154c4c885c8981705145ea4bf9867a18dc47485fc953f2a7c5fc857b0afa19045464a9f953e2f642c08641189d2aae5558c0b0a7a2a7a555c5430a72326c3208aaa936f05f44db4a9f98fa190454f4c0b98d6190454d4219867a18dc10c815d11d12886a808a20980f083caab4c058c6e58fc19e85fd0d76178448e42198d7a0dcc1b882192b89300e634857519252ffe1ec85a30e392fe62bd857d18592fc62da8c4322f52fb69d3939d05dd280e37a8a0297d3301c60a4bd98af616045494bb98aee287a140d52326ce534c1404bb1832e23825a3cf6109012ce693a836e96172a6c29e8a9e879b0f341e780ee95d30dbc1b983cd25b92b9605884be95c7163428d858d09fe245c2914a658c6618bc26e965485e70bbc8cd82f294875b9c2418a1e82bf1b6431c86d902be0d9c53293630c8a2ac419e8a43138e216455285871513186c4b0899a9487191454486450a72290c2ba8ab894875294447882914852b469e884e12309153e2b9854e94cb1b641b38a6502be1914558815f0c8a2af42bf86c5067a2b44912837903fa461426783a90d1629ec52f8ac72b121bd42e993c095a315fc107854f157129960af8645157a271c558815f0db229949b1442d86f210b2532c53d0daa1b8444788290c8a2994544d5b91549299629e857b148751542f585ed1a0928b617f91da82bf1b640af8638900f1a0c4034a0b8af23bba0afc6d906ce057c4b0861b194e0cf44cd85710b0e162465e8c850de63d8c6fa49b782f212124cdc5590e4a17ec4cd48598b064cfa3d8c5830aea28ea1a7c34f2bbd057e0af8cc884531384114415f97062b040af8ca70daa14f43d887611776223c1a293f50f9a0d5409895b104ae2c6c4db8bdd0f622eec37a822526ca21624dbc76111321fd45dd86f512be216662c8f6317c51ec61d395a10326103c65e43bf8d2e1a5407741fd878e1ec20afccc91492057c1bc857f17ba083c653853d10b2165465e415f83fa0d2c0af83bf29aa548a0afca4917ba083c4db8ac10db20d9c0fe855502be329c36a853d242e3f0c1508237010238da501c6f1177127a61e280ee83fb07f466449b797622924642951f170526ae73b86c083fb29245dd8ca703fa32f24d4cc85135626a466449ab9762160c52149a98db2150c73c49a18e1a146a493c927134228023a1c74322922f9a4d1d0af17f1217e059859103b91b9e3fa895e8adb164437342b9854e15b2129c25305711e9ea6983768edf0f041d193d1230a591c9b3456d891213e40cb91750ad917ee2d18e008a9f14f42fd41fd832e103a0dfc1bf0ad906663b787a70a9e2d143b78a09127a30740fe86c709e61bf43ea87bf113e477c1e38379099e1ec45cb83a915ce066461147f1826256d23d8c3790be907f62a787b1075207f23e7d5c30e35187642f887729d907f62a7872703fa19dc7f6861c8a9f1dbc2a787a794121d962bc8c108a9f153c3f893010c6e07f439187cf09e630745a28a8b0eca1e9a3f8cb45184e30743f893df1515266eb3a80ee8f9f07f44b28c270a9e1dbc4cd8a092306305c604857f0a7a1f3a4cdc76f03fa13cc2c38b97183a309c5048c09182213e43f886c51152164c8ce4995832e43ca493c5790b0a2fa22a7cbc903fa265460e89a30e461d942a7876f0d8e14cc279899b2306249c60b47658cee1ec43b283a51fd9268e299876f03fa266c2a88c272306302460b857f0f9d26862bb89fa93371dbc504499583fa155c2998367183a2e5c61386e3111e1f345a294531515187630e876517d926462a8823693134bd41f7497b92f62624251849f1d8d262684084ab1d9525ee76690910952420a4bbc131201d25c61a583d1034258223b7c1fd12ca1dba431c6cb220d1dbe3b781fd162e07f40a48385182e309c604853d10c64d94608820d0ae617ea431cc2703fa302436a8385182e14f460e84f317de1d942be886292df1c9411396a092cf04c44af476f83fa1dbc4b2c723136525861eb8eec92b314cc17849538ae645624a5c8b306e51dbe1b3876e925f0ed41d984c728bd1dbe3b781fd02920bc23b7c94b03fa163c2798533029230744b089650a02254c3d8876f168e30644978c130ae61daa3b7c4f30dc6578444789590ede2b942b98ae292cb2f640fe49618a66309c3b284f32bc2305c2be8bee92bf4d949c980e292b32d042b98b3e92ab2c2c5c44953875a02cc10d492f925e2d1a32cc3ad0cb1253694082ee92970e140fe49398d761afc858492f84ca2ba22b3c2032bcd0e160a4855105e107f61c281fd0782159cb76837f12110d4e97d81a906a6458a3e4c58b0f9124b636a87b4924f5a2c66892548037006c8da492380364382267c01b099d247600d8f848fdb006c3f64917803639c2484c01b2b2123fe00d8a888beb006c2fa42c580360b12126c01b049923e600d89e88453006c11448ed8036511a474c01b266d237600d94d691a7006cb2c48cd80363fda465c01b1be1230e00d94cc9167006caa547dd80361f72450c01b2bad222e00d95dc90ab006c92e47eb80364e3a39fc01b26e91cde00d9316843b006c10e469180364b2a077c01b01dd00de00d80368bb3006c875427b8326)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37ae3948e0c9bd30c0489a4de181d237ea156c6f105590a4e37b82928b3f0c8c2cf4ddf82025d62004c1eb0011055614881549bb711bc8974dd3898a4b226d0c6f5281d34a62c08dda91bb576c46e4d218cb2549c97b4d158af22d32510d087211a112c84c45439442150ca8c45ff8d0a17fa632d12b096901ae0af95e100d657e2623cdd32bc125064a095e0943b28742bc8c6487ab0f54717871c947b311c51e8577142d311e2bc8585188d340e1e087ce8c67177424b8bf709b618ca668c57519a1333633b8fed1ec519166428645154918fe2ac8ccc8a4318fc2c2852099ab1a5c3174ccd8e5a47ea62ec72d04662d0a622c543199e19ec6294c298262411237cce5f23ce1be260fc5791851284e2b98a12983330644f1858113c130662c1858516912ee65dc8a250b02285a5dcc5830b0a30ba37cc6f91cbe2ee48f24c0d8b0a2922605cabd0a7a2ac2602c53d16dd2fe66428539194d2d765bf854316c52d3e61f867b195d222e8779146834b0e94019801f11ba222c15781a501dd2bae37a86f114f12a4ea9294de93831aec60588e8932b13dc4ca49b995d62d742c08b4e8ed32704549857f1371135626a8768952f2a5c2c289c495b7064c4704a158db20eda4dbc9b7143215dc51f49b78b0a15e4624435387461cb41e08ad32b8e1c6c10283529357377c6f78e4108c2393a3f7d56d1c6a1174844463f947615dc50a45218af231121efc6cf0d0a22b210ec25d1515086e611867d15cd086629f854518d1057e290821d02be18dc10d8555180a1c34adb83df136e086424243df843a057c10d8555180a1c3c34385210e1a56dc02c921b2b3e2ecc19e81310a361afc0fe95b90d0a19dc12b863715120f7c1d891610d8a21c439c87ef22ce0d6c59b8a6d2bea5a9210dc15f0c6e18fc2ee96990c6e057c10e863f0bba3104af2852104ae563c98a91912b5a0a2490989cb04da17f402b870d0e1e148cacf821b0a6615448b08d048a430874290815e91871bd43788ada910744a438c422184420dda3e4c3ad11051d0e36a86d316d919069d38c1e8aa71b4c61d43df8bba1c0438e871b0d2a169410483772da62fda10ec55302be0f7c32086cf043a34845ec87250ae2220c1d68d028aa7230caf18553067a0f5c32083d107be095c0af89ab17b2317468285330f922ecc3a14bd98d0e1b3c45682e9242126ae10e83df02be1b3c69048c382be1b3c1ef821d118634823a1c6c50e72503c8b386499d060d6a320c21d0aa60f1c1d883df04ae057c87686490d0e1d0caf18cd518322fe48748d05041a19040a0936518b91906af18c0d0c8232b4644885914951d0e31b815f0e861922461c6370e871a1ca564649a1da08741ef825702be0cf431b931511d21924af18c1917b119261ef821d04da090c19e815f262a23a48c8855307a2095c31b95ad2b56563c461421d8aa60f1c1d883df04ae057c31b802304d6014c10e863f2bc6335469484850a6634148748571183208343928481257a172210ec15f0c6e0f7c2a983c704d60ce4029805707a20f641eb83b104ae1b3c19e85dd0bfa310433b87010e1a230c30d80ef0e8614cc3248b370226083410e8d031a291d0e011801f0c6e467438b8503135519266d083df04ae154c1e8815f0c6e177462085fd0cee230c30d870f0e1a016402b83d7067a2a2454f87430c9233326d0c3df04ae057c31b85dd17b32f642fe48c38d8a43b44618b2b185621c4696c88f294a2dba690d315232209b428182488aa70f7c2a995e31a5a18fc0af86cf0c6e3684343962117f20574690837106ee03b4b408b469b43154c1ef95e31a5a18fc19e8637232209b445982432b962ce42424d2d8c7e095c0af8637004609ac02984851a5234b481992bd090134b62998c191a0934a66098641182908d6469823507520fc2681ce5f23d131c61bc836e955b3cec5c448c3a1da30ac682455382be154cad585dd07be1b3c19e86370bfa19dc380870d0e1e1a1c38e871b2ca62a2499491910d161a54acf8aad118630b413688ed11660a244e1836f06ee05940ed4c2d80ae01640f04aada1da0f7c12b951b0d8a34145c48b2b2ace1a8436a93bf16520a9c5674a9f918607824c8c3a903f9154eaf2815f0bba0f7c12b833d0c6e17f4380870f0d0e1c6cb2981fd262a464419c86952b5a0a24065803700ae154c5ff80ef0462044a2a9c15f21da26421efc15f0c6e154c31f95e32d8a30b41d883c719aa0f7c2ac8a9e9557266c2d0919c953f18dc300860508fa177c38692bd23390f7e62e8aab153e341468187f507be0a745528ac70de255046fa8aac985b154c31f815f0c6e180430286bd0e02341c3e7871b18e20c7c6164d21a73a0dda68ad2511a05341e3e7871b063e0dda66aca810c822f7a62ecc5d0c825a1a62eccdb0cf63172162c145029a0b12290c33d0c6e180430286bb0bbe178438689170a4133462c08c48999b57945528c9bad26271a63ecaa50a722ac2627c70d2b6d086606580530d9e0864627870d2d7656dc0b1914e98e30cf431b807f02ba0b124d0c6010c0a1aec4d04c0d9832303210cc6370431313e31b868704d6086610c85fc985b180435e95cb0909307e146831105dd30366068aa4983330643208c890af6333260ccabd0af62a9260ad0e714bd304e66d867d163d303655e8a6d2a3e271a31fc63f1516) (ReplayFast.packedGroup 6 0x3b6e0af958f0db21be4af98c6b8f6a1b543698b6d14623b6c635406b80d6578437986f116ea52fcafc4ef38d8a1b7c03f87b4844315342e641458d7605145ea41af835e0882038c3c700e1093e35d824e9ddf1c9c774d3d115a23ae42d2424b8e065662038cee906f201c42ee86551f1a4074387824b275e07f2038cad1230a1c9c1bc95c30fca01c2776cf690a722d3a76ecf69155a3b7409b91c692d325a445d4edd9ed23b745564ee99dda17740948ee9275e1b640fe870f29d13bb67748727078e461418a95c29283563cb8989409dd726dcaf04ee99dd217741bc83c70496180a49cc3c71dcd09561a6825484a7272c15b876704a603b449c460187560de493542c58c021aec1628bd49dd30de439383c7230a1f3c038c24b063e01c2773c23306f20faa772c3c70be92bbeadf8cce956f1bc455b4aed95de15f42b98aec9dc7163c09481452b313b8605788c32b1e1b1458a93d915e92bbe584848315dd3b7e09b8edda7ae513436e4edb826e379a76cc6552b9124762aa891c9daf2d9c0cb89e49dab1b6437c4a399122120c44786f12dce28e44384ecf967a14fc4934a01940214fc5154ecb9122223c36284832dce303c29f8c949d9345ac8ad887096832d042a395ec9d53168c0774b69a5ae3aa25a0cb690a7e2d024a6d3a7050e2532762c7a7284931ce9d38c728c03198c300459d83ea1672753cea715b93b0e8a280a729461c6488b96ee9d8310cc24081989d6b3ad45644ebd8abe07ba612cc25158d3aee049808f01a6037cb744eb981d20f643e74eb5a44e2f9230ec61d29052ad670581a895232a4455a4ea78d062e82694cea715810f2639383c92ca5284e2a68a128a6b13d429a8d289d5b083c2a74ea78cfe2a62746d46508f938ae52f868315312a462b9857d1521345674685790b062a72523c5b5150128de5238a290a6a28da658ce2b19623452752ccdf0cf23362751c3232a213a8601080b488e311c40cc4e9f89121a6a555c55915552f0e37a86f1178509de3b382770e35397e0d58203040a1c725dcccc90cfe314a03fcbb91cbe223c448807e92d314fc2a389689c9f536c7274ca38daa1b4c6514c1f8d4238a257ccc1f0b0615d451f49d593aa160c2bc8af89d3722445d987389c43388425a4e61974216045d349d593a215d44ea4b6196c2582a72ec6c72dad32366468b249cb314dc5144e4b8aea160c5154e4791d2180a421c69f1085391634089dc8a0f38b466c4271910e4d349d688650a0d033e06795631c8a42f422990b6819f033c13890bb08aa42ca722c45f089a4332716c67f18c5316e7168c870822105462d4e2d882610546194e298d8e53e2704c49308f932363408cd8920b023c66844718cb61fba235cc8d120a11c4232846b1c8932c6231845720cd32364828c8d08ce117c72e4c8d9c9611b485e4c258cf22b0249ac51b0e1a180a482c905126a11842318e60926b396423490d88c17137c9a346098c12182c306908e8c13408c304902e9267426484384ab1da124ae0118442920b430c85d846f1c8d134e2698e2d1c120a5480044d3a036134c7fa48d98c564e2a45dc9351256241446c88bb2e1e24ca5fdcbfb1962323429b8c249c4f12ac9db4d159c4e112c71449ab81f6085a219c9ab08651fbe3f78e9494ff29fc68a943f1c693a5e3428fec9d2b38e484c845721193a4e95c938b2b193a4632994089a2b5174a364cd1812a12da356c6c9110e219420a85f10d5a4eb2239c41108e5307e63c8579144d2e6e668940693835c244e04b3d986a15e45074a0da96e5c242c686852c6212fc02b801b2da202d406d849b22b901fe03f8c1f1419284e3928a13231a351487c8b3c9347268c2c28d14939f273c2c2857713a9273e4e7857915d92d6e5ad85850aee27c25adcb9b0af227ba4f3c6d51cc615e42bb8a0e93c72d6c4f3857513c52d6e2c1857916b53a364df85751375288e43c94af0cd91ec63d88c750af2288a47cc8f911d93a2e36a853d26593a26b8494b72b26050c0a588e89cdf39bcacc435f8dbe223c448886106bd3a1e049808f27893a0e8b282f69cef1ab428a4e71a96e5b44737c26b003539562e786029c3704c42b64d538126023c17a4b599aa603ba521d1651c2101fe33d8a4280b701fc02d4b3d8e4a2d0c8de81751c3612da37cc6fb0df12cee59d85450a7e2d6259dcb3d0a722cea729cb4f0a7e2fba51cc57d1471393e637853f17f9392634285592b5629dc88e94650f4211fa721c67b23e5390633e8ad4934727842bb89e6843308644d14e3793d615e45bb435182920e94b178351122d38beb8496d115c53886a32847e9c37452c23f46b38de2174cad786b294231bc45084e198de21b14a81435186a20ac41cf8e0b06813856342947f2d89384e4c59325118938361938b04828b05340a288e895971bc4af04a5394a6298c12f8aca9c0b095c6904e0389ea2222509d37f0e0a3e84b99859a942319f4a9541a594262842015c02b034917ee39285fa9c031b2cb2d47458b221d126fec10523490a4e34f829292a714f44a94dd38206374a326c0fb0c99039610180e497ff1c945ff4dfb8bbe310218cc393063137e627f8e5694b715cc52d4df18d965392165c6cb0595205617e881491531bd44544def8de24efa1afc6c706bd189637986248e7b130c7f740fd80c61cf202ec0fd00b9)) (q (ReplayFast.packedGroup 6 0x21dc454c6f30de2325243bc67f02be4f7c36287b5113e1a8c8b88aaf21e62aa240cc67f02be5b0c9ef896880cf19fc0af96c327be0f441a586c5196a019c3da94250d461b541338adb155d019e5808b090daa019a162c67f02be2e2437887b504a71b545b7407f9032094c0af867f2d864f7c2f4835f08320b1452a807f15461bc4454407f86960f44a12815f17fe1c940d4871b00fe57e476280332f1e14cc635862108f9094e60c867f02be094c1af45e98cfe23842f488770aee2d6c74288bb82be398c51e86df0ba622ea43bc8e10cfe057c36293df17661ed435186d5155e29cc4de8bb1155117a62f488198b0a15dc2c08a1e8bd323840af867f16f24f7c362835f083217a415787b5113e578443b8aa316161a8c36285a70e4a099c2448819221523865c48b2b134619fc0af86c50f6a1a8c36a8b2916ce3b5c47048a982be22a252bc41906bf1b141af86a10d3e4f22321c5470cfe190a421c2652755190e3218413108525064a08b828bcb379c34f86ab29350b162f382c484ab179412a4a0189fe4632319c6550c6508d6069823481d7036c07541bfabaa2a7a0c4c579037d015602a818889ab0c3426a473d87f61cf24ccc3c718e11dbe3b7952285031c9c1e3815f08620a02454cb0b2bc10a0602d8281133234a4454876914b22bac3da89b98daa2ac2454c05b133234a49e88593230a2b441e382810e4e2ffc52b8a0114ba2ecc45486df0f6a26e477948a98d8a1a8c36a8e63137a22a4539499980b626647b193df05020ea4534c8fd03f929763628b2b13461ed435186d51cc62ca445489e493330a041d4805b133207f252cc3a92df607f252bd3d10b262b448c283c70e4e2ffc2908a011ec6280c36287b50d461b547318ba9115228ba500d6fb26ce08d449149b9911e22345ad8a971343174c6f849418cfe2d5215cd6c314bd0a0615c805b15e60a044a089a12d86273c52b88c31259268615c894100b62bcc9ef494180b62bcc4d184331342299c36a89409343097c56a496994b2295c52e86f11d1525064d1806714d124d61d196fd03f90ae602d8b8305022eec1a285211636335c62c8a49194e0ae465e4281878e0d2c14048538ba619e442948bb911e37c4446471580b63d8a335c3792b9d148e3328da288670a4c60f87b4858b104c0cc425388322d8a125c5470cd504be19083f080d710cc0c28a2080b7016c79f805b00d63b64ac785dd02be1b3c0978533058a094c5d982550c0624d438684ff0a4604c40a4891712d222ec125853f1bce23c2162c05b00d614cc2ee834b2bfe180c380870d0e1e542c29195a102924bea097c06b058a2ecc0af86e3111e1f34448958f025d0b1602d806b0bba0d2c1e895ff0c061c04387950b07aa1c6cad084e125f60e142d2424b870a3b3c4f38a010dbd04beaf0857115da15441c2852316b6268c09893f680d7016c76c8e4f1736016c03585dd0c061c04387815f025e1b8cac786c51d3504be1a5807119222bdc15a4071874e567a035c05b1db2393c0af958f00fd016e03582c5075a1a1c1258acb00e225044a681290bc21af434383ad1d76016c09788e90f9205040ae834f06ee0f5cb0a871505de3b0c19f412f8252178435e86bb075a1a1c02d88e902ba04bc1bb81cf2c2a0bd24a0c2c500d6092c09486bb2df60d2c02d963311d10b16125806b2b720b14565806b02be1b8c44880af1372563c7708c2b2bc2341412e8aea858b2b2c876424b84962e6436c8663058a14cc4d042c58db2198c5cc8acb00d602bc0af894105892e66565958f0db2057c33183b70db2157c6158c4696e745144914aed8d8a57845ce8b7315da55c454849b993722b3459595e096db02b49ff4acb80d60e14035858b0e4a1f240af958f17fe1c945078bb3173628e61c387b480b702b40a3805a929b2534320455381f247fa125c6870db253a20d2cba10aee2ed2035c1a500d628c4125815f22c2154a518c6f30de253cc65a45538f6a1b5477c406b834a01ac3928bff141e2ecc125815f0d8a154c4a1813114621b7c35286d50da6279c8bb8b6c9463223c74d87cd13461f5c5ad455394623b3c3da86d50aa528c63628a010dbe1a8c36a86d31cc628c45d58bb11955280636288911d96120c50041a59596057c371824b034a22443628a3909063302565cbff0e4a092c0af8a0f17663baa507c34b07a21c6c68387cf02ba0c6c13f424b80d6283c565958f02be1b8c44b885b0cee01ac03886030d7617842ef8ba512922e6448b824a974b1bec33d91c7199e2f844d3820f123a2bbc2db4b9991321fd444b885b238e2f2c5f88c52959701ac33b85512b9a4d6a0d2d16b0d8a1b8caf081a5111d283e03886772b1e283c729867b169e14fc6114a0f8c063aec35d85e10bbe24724cacc9d17d1069676481a4885f0e941e8842f2b3d01ae0af86d900d61be47b495f918d50abe37a86f1174901ae76d815f0db21be415789950db21be476e806a855f0e941e8959f055e1f3c39290ed0db21be476e8a0f15961bc46fa4acb97123b7c5264a0f95963bda4cac539132a31ac37a86f11759265629c8c451732283c3e587d522e2226436f86d31cc632ac51889951875283e780867b1696593c5074f019712593c5194ef98da632b277bcb891dbe28ca5cccb990cf62eb277ac4f51c013b7637d8edc80ff1b14371807f00d5) (q (ReplayFast.packedGroup 6 0x1b241b64ac3905e39da545c6830d961ce2537c5950ae622949bb884b041a2d5a50ac6cb0de237bc3579176941342649c390930aa63b424efc4f70aea52944478829108a386cb8844098cca102249ec6c715951d960da8ed08dcf277c56b466b84de35ac10dc21b14dd14be616826c8437086cb5e956f15ad08be117866a843b4904a59421b95865af458e41a387561b3c3938ada826b1d9409a8c27168a068c5cb821b04ae47bc3ea88991ce61b7a10dc1a3172e04d45458bc9168a066410d8a09184e24f402d852f043a0eb477183df17fa305c50a95170dc604c437388988a5f016c1a291ef28d21f54299889920921b7c1c38a14843b2b9c10e8b448347066410d8a09026a309c49e8bef00b60e9cad081a30a5d2fbe10d8a09074e0664367959f06962fbc4a287250d0e32449944bef8436282409a8c2718220e9cad08193182e103c6044a8b843610b45044927ab26016a297d56b0d0a391a10dcb450eca04d461381b10436019c12b89270d8a13cc29789718dfa54ec3da452f84362fbc33d8c22843704d4613821b0a5d1d9609a815f184d086e09a8c2702be06c42538c1d0eca25c409a8c27127a086c50696d102622e748c685332afe095c7444971826a309c27985e52bc204c449dc5331a8914be0af8135184e2ff42c1852e926f45e43eb48e984ae3852297ce4f1dbd129e2f38198826b04d45a24139983e1f9209ac135172e0d3c5e4936102710d3e1bd84ce8273305c09a8b9706960f4439189b306fa2ff44b8922d06e228240b681671de104d65a2872303320df43748c21245a14cc604967117fa4d8460b8a8b127a59b409c8137026a282421684a72ae247bc57382570d0e0eb44a6834f11d1129e36b84f50af61b2449d893709e61f2c3e987d522e2380441786fd28aa14bc25390e518212c061bd8b0097c720a43e68d0900ff160c03f4b3384ae4f922ffc5ff00b52b7e5f18bdc94c72c341938ab892c3186c5ff896101dd28de1358269006d20e608b88388a87150c51b48cf81f601ea40ac49f18f60fec99c427d88961d643fe91cf07f2189c20e8607119d08ee11d828f102a0bf413e49e1904a1e7a187c9e114c62ccc12e8ade85eb0bd417b830f1c75341e4ac95e092ab2de44aa4cbbab46498265ac15f086532c629e94f6895b1b1c34188610f6e21c49fe84ad05a932ae3968c0d8d9e303264ec6cb294d31c616b826e98d7187c9c54c698986127c453479f88961e7a626c777100614ac2688e0e988f010403a96d501f63eb25a9cb53049131162ae94c298772bf41938bce85cb0b9419c4c2b956238345e94c1f81da492a60cc5d90a3d303634290f697e34ae49c5871897d34ea41ad49a7929219ec4d346e98ca61ba25f1cac1064e2c6a5f0c58322d92f2e1079628975b17845ce937e9757102c3014ba9856209525b6c5e10b1e052473748e98d0e1b3c301824f11d205c45b640d585ea035417b4ba5a74e57141cc45e18d0e17841348602973b1aeca4e85d89733459425b4b818e4a2ffc5074b5f8d9a1c8c8874b498b0e15442ec851a964f31946584b09a1de0d0472d42218b0e08821c8c3910bc231021c8cdfb122e0e42580c3ab1dc92bce744805a95db1b545b54aeb8292006a4a5c05302e2252a56dc59123c12b2e36486cb16bd2ade31c865d200518fe77287110c7d2abe0c98aa9874a5682551c33906ce19948014a9f8f4238824efcaff026e277a54bc26329f52a3e1d48ee484e31b1c1384a73864e2b5252eca5d2376297a52ec25f04ca29b252ac68114bd12669dd849894a71c0438783f492872b442d293d090cf293c2bc8cc48be3219c2f846a986960e9464883d10f9d17de89584bc84e309c435386a927f617da433c6a91286219a51dcb8128522d9250fd4370a3528662c684b4942f06cc90649ef96fe2cb45b786f51d15279e340913090871a0442149e18bce294a4e7c68905ca019a4b4d165097d250e4178e6c91c33a348cc48bba9f62e2243bc3d123d5166e2c58efa84531c9c1d583c103423244ae382290e3500d601a94b4850309bc140454d8b12166c2a6937f12861734b9991bd096d2066a388ccf1542322a3f8d6e31a291da613189c48e2b1c542b9857914891c5665b857f147d17a601981a888272504219406780b6019c62c805b00ce17a438a8c4d02be1fc420945e980b6019c606805b00ce057c38a85e90ed21fc636a8cbb0f691da60af8b6b0bca04c409b8e0718d117a60af8a2f0daa1ed43798a3a8827019c02d8ca6858b1b645fc8e7880cf019c16284130fe24f7c3b493df22d617a23f8c06716a917a60af87b50daa2a3a209c067058a2864033828100b62f2c5dc82411d5a30fa162c2c50b0e1b44033815f00b6104c1a58f630bd25b0c5ff872507a245ac38d87f1139e0e9476294251bc2570c877838e8bd3057c5c486f10bd1104e162858700ce057c02d8f6310322ecc3f88b5b13ce22ec36f8579111e104c44647f1abc21fc42f2481982be2c9c37a85e99696268c4964413942e27844d089ee858b1b6437c806702be1b641628413142e1bc433c91e48827104c9ef85e5026e2a32209c679185e216461e42c596922e2437886791bea2d2a03fc13706b617bca1c4067936e01fc2f483d1069619fc0af805b06be104c0cc82c527be1794098894300ce2064a12819310ee2f8c2078ab690ef) (ReplayFast.packedGroup 6 0x2a40878107202e3aac937804709564a9c8c3875b0ebe1e6c4128b0f205e1c5c80f83eb07ba0bfc48f8215178e13f42d884c5205211dc81140a98362408400081091f56044c5e480f11c22311c3a7879b014f084c2d39144802f06c4810800102123eac08986bd0d7e2f2481380f101b235d41978e1100be311c96d91e31d56042c00b80a70152405c1cb8493202a4094261910c865f06c481081091f562f2481380f1021e041c80b8eab09564a9c004875d0ebe1f1c4128b0f205e1c5c80f83dd065d049680b8fab203e0fac4fc411383d2079c80f83691e81042681080d301b603643f5901701ae1cdc755810d1c22000435f8bc9204e03c46ba84ab02123e5496d93b7036e0af41638eff1fe2048402c87ed25260fdc2f394628213035c06c80db0e6e3aac81384ab01a61fac80b810d1c222f249db800980021af435f80d91aea0af416083972029000681080092052044c70881251d5604247d590270b62042c80b80011792005c6238753104a37f4634902f204a100c89592bd0c3e1212092c04501a6036c00080d9024a3eac3f59017022638445e48c27276d049681081131c2200ec5e491cd0e961d5c81380d709564a9c7268bfc8227035c083810d1d563eac08981b1037206d45ab8efe8227041c7559027204212ac0049029021a3eac2d88bc901e24a9c3af80e5904a13c2061c52902c63d02004d02701e2002481180c31d56044c0868fab204212ac023879f103a1d5c072411381863aac00490231c22044c81384c5179203c49bc8e508227030c0228eaa81cb03c406b8e4d17fa0272062c4c5095613aa061c0090002408400bc1071c22408c5e480f1008201d43a4875323c6209481381091f56042c80b84c500ca2f240788c7b09de40942d382231f2a02240f28ddf002e407c38b902e805f120409a40099792409c06d8d7520420024816802f1d56041c0858e111bfe405c9838751018a21cc81294650c0e02860af8650805f40845e4902701e212ac0179017021e38440509239205e000438b836e8143154c40f402f8002025c06d8bc9064604d423b873b0225002623a85108003000406b80d901b6409c81585ad1f561cdc7558c1701ae036406d90270b5a3eac39b8eab0222405c61380d701b2036c81385ad1f561cdc755810d1c22131c5e480f1150e2202000d02b0002408c0048eab005e3eac0868e110076044480b80c3204e131c5e480f1008a13a49e5881d1c4a1d5c44082bd0582267a022cc17204d00be0438065204e2f247b980c3204e131c0728e11021e405c17f82fb203e4054017881d0eae409c07880d9182e01147f8824526523a7415e8395024a02822a9cbc90aa5030e81780c3202e043c70881111f562f2481388a3103e154e8f18e508187021c032902717920c046fe8f73103e3eac8f1810d12cd0026000902300ca40ac5e490270216042480b8fab0012409404680c3205e0c047b940c3a04a0ffc0848fab0216405c0838e1100ca409c8158bc90d164084263804118d2127c9e5881f103a030ca6e829b0ffa204c17d841d0c3a399203bc2fb1ee500260048753104a01da004c10b202e409c2638bc900125cf203bcbc9204e042c80b8dfd205e131c07884e9093a15bc06d8d752bde1b02004c1091f56041c7089027179203c400180db092e042c80b82fb202a0c0481781071c22409c0558a852042389403b4001a0560004004914b2049039681384c7179203c453580e4824b06d47ca40e597923942004d027098e2f24004881f103a478c3fe88130eae039480b810b021e259c75540e5a04e0bfc18082fb203e40540928eab2042122c9538563036203947ca41259792041c70881251cd240b2092cbc9204e18dc8108041093e01dc1fd8e65083a0a6c30e40099792409c07884e909463aac085973d202d0006813902b098e000475581070216042480b802f1c223eac8138bc901e2000e02f881f1036478c004800300e900be5e4973d204d0006813902b098e2f24078808700023d0403081f510223072000c087204e40ac26380f101b6036406980011f56043493d8e1100be308486e802f1f2a407c0928e110076405c5e4902701e239443a58757182e24a2000c087204e40ac2638bc901b23084004805f000238440879017184640942a98c27857a0b1c1608ff126524052611c05f1c2202048954c219792409c0788c1d903613a460bc4ab20412f268138bc9182340a422f902097fb2e5c77f4bc9a04e2f24816846120412f265fe844918d640bc81384c917fa1124078912b20424094231808d093e38440c0810f020e05c47d590171d563d045e4830100c2079c8df4bfda04e408c225902097df05c47a04bc99c9a05ec77f4b97836206d45abc3411f292c769b68f9495b74edc02282bd05823fc44cfca852029259e7288e109253027c04e82c103624e5480a485f9a621c4a3dcc6cd0e4624a22bdd191262a140a154c32704ba1bec44788990f6e1f3415482d486931b3c56d42d185a24fac3dc41df83be0a9499542cd868a1b8c9fb946912ce2262071c7d70f96477c1a283ad0cb2038c1528323071a0b340c9820d10bd0aa6ad8835b06921fd4afa920903d24adc2bd8de482730aa409c899e95cf14dca304ad78e7e248c7bd4acba9322e32218c72d08611e4e10787f50f260f8c75194ca92cf095c3fa896686db)))) (q (q (ReplayFast.packedGroup 6 0x84c3cc91e32daa3844061817b2051030e040809f1d560334810902703a23eac0e48f9503ca169c0d8810304261e648f196d51c221e7441291cf08be034481180c31a010346068849309d2127c81240d189860562066d027013e3aac0e88fab03923e540f280810b4e06c408182130f3a209424e80cd205203446e980d3a296408a066d021204e027c75581d11f5607247ca81e50102169c0d8810304261e648f196d501a5027e81080cd01e603d404f8e10819b0334814817b0362384496d9026819b11bc7a080cd065e3e5404085a708ce39443a7879b152a05847d540cd88de3d040d880cd204611341f5804702360cba066c1c51f5602442378f41023a011c0d880810b4e00046ba80cd093a02743ad879b042607ac0f4902b203e13741b483cd028e55dc97289c311f103360e28fab0122011c0d880810b4e00041dd809d0eaa1d6c3fb879b042603340f581e92056407c26e849311fe1a44812940b2f0111be04080470362169c1f5809d0eb61e6c31d82271f550fae2559026877712a40acc4932049046e72880f325b103965ae8a3a818b047450240a789c203ba040c081204101ee70888a3000707ac081881f1042000c8f1879b1ca201ecb5a89ab1d560c947f891d9202d02060629029204e029c22480e5205616a426383eb1f5602047a081631c225b541dd87530362209412888a6810307ac08184c70b52149c0408f950236431490287810362209412884e88103020412884e9103e1dec0ac4081836207240408eaa87d70fac1988f9487d7039481580c52052409c0b08f41218a44dc3a796d5039705d470840e581ca3eac0ba80e51f5605847a090271c225b543a4877706620faa072c0c5014e03947a08163228211fa072c46f01ca5b347ca40e581ca409c06290290b622a54755810308de094405381cb1c22054422491b9103e13a4264902f1c460dd2072d02708de094405380c5205216c4081844901ca1e72237c1e7204e031481481b1254a1e643cb877b0eae4a9c75581c907d746dc7ca41cba04e031481485b10206029c22496d50e9e1d4c3cd88250c7606c412884f0818b409c0bb817b02ce3eac7088f41018a408c81083eb20560e5c0e58f9487d75b543a988250e9e1e6c08185ad098e18ec45381b104a10e5e26e8393840a16920e5d23d2da903160b38f4102ee3eac813817b1c221934295902b0206029c224800120425b543a487530eee20940628eab236e3e540e481cb044656048cc831686df445468042518002127425581ad862e3aaa053c0a72042409c084c1090269029e81480a7245a0eda092c1ad1c21029e1b78e11204e029c814812504a2408c810811302235b543a9882518d204421b7c125000206b2197c1631c2109460539029204e114c09a8125814e40a4813812520420b04811847f01860942160c4791c225b543a9882502260ace634902528ca124c30f849d205e13244534251814e408409284492052409c2828251204611e470896d50e9e20fc089854884a3408422480a72052409c28284211a0211fc404883f0a9216c404f4125814e11f405386ed029240b40539029204e12140ba8fab0b6204942c6914b042b12dc8cc87a0824b385c249897b02be3152090c4c70b522aea089c5b10b523eac8a6902a814f1554089849d014d044e8139021021214140bd8e1100825b543a587fb00da106c81183fb022344ac812410988c6034e0bd8e10814f4084813850501a6408c0bd912b1c22409423180412daa127c1fd80a681a7408481385050002112c1fc814902f60c5c7088eab00825b5425580a7a89e1d2a04fc1751f5501de2378134808b03e4543809c807705b47a040178992131c81788cd205500262558788800300ec75581071c22042c80b8017205600247d590271792011480a800105ba389491588ce808b017c0458076800300ec75581071c22017c0859017002e40ac0048fab03d6409c2d684c700021af435f80f101b235d412882b3072e0e4c7ca901f01120f748d5403b802e40ac0048fab03d6409c2d684c7179203c402284e910421e6c109803b1dfe00247d580d7172d00ee8138017205600247d585ad098e2f2407881b9014d002600b902b0002036c06b80d90e6e0444755901700763bfc04f878701a60af41608009202a3e540f88251056606dc08c929481a7027c3ac80d701b2036c39b8eab204e4bbc810409f81ae036406d87371d5604342a98e108077035c06c80db0e6e3aac0868e110076000435f8bc9204e034c6ba81210212027c12387ed07ee09cc13685e7057a408425592ef2d3e107204fc0d701b2036c39b8eab021a384401d8111202e409c5e480f11c4a3fc471e82c70e961d5c60b809e8213044480b80d701b2036c39b8eab021a38445e4902700b238947f890211c7a0b1c90792ee814f4084040c4ab15c24a9a00bc001179203c40848fab022640840408e11188e1d3c3cd80a720422f2408480811c22311c3a988250e9e1e6c0008fab0226409c07880171d56042c80b91450b4e37f410b902f07ba02a638b901e802f042400b8fab0002035c0544081802e04247d5800101ae041c7558081015306d4b248f948103408481381071d5612ac087901717924a9c3af8825161e40bc38b810f002e04245e480810249005e810800102123eac0898bc9204e03c40d880171f2a) (ReplayFast.packedGroup 6 0x11e498889d7202e37a481740f980da3bfc0d98fab1fe240a4810850d1a8a00048168605223e17b40af8c86817f54fc03c8eab017a02cc0368eff2052351425880451f2a00046ba82eb23aa02fc0d98fab03fe170488f9194817f01e4755953f017a02cc0368eff017e40a205ec06d1dfe40a403c8eab2a7e4084286804b204e117c6a2849d008a3e5408c800101f202d40d8929b0eea200420f85e704de01b403c8eab2a7e351481080011dfe01147ca8119093a409c07c80b5036202f47d584b31aea074c2e08b6120524a6c3b9874f2daa3844025845f0a1a1dd4400841b07fa107c3b687830b26121c6b98ff10bde10ac0ce816903da3d0207cc06d1dfe40a4286804b08be013c02b8e111fe25b543a587fb233e107c9a9813e817b01b477f9029008a3e5408c81e50706409a022c045205602f40d88152817b409c814902100da3bfc05e8f41022e4a6c3b688032cf6034a05ec0791d5601148159677038e3eac8109027205202f424e912908be01b477f850d00960fdc201841b204603ce3fe881f1ba502f6022953f2055011681380791d5640a42d480bd01e6071c7d581eb0206084c3ce8825008a228a079c0bd00f23aac01e902900da3bfc70b80bfa04235142868a26817b01e47559027007a013c81485a9098e02540368eff000206c470b849d2042012c286845f017a13a440f91cf0ef61ff470e967f0836408c7a083f709ae4be44598ae8817b409c81480791d5606c4243803d1c2e408422f806d1dfe012c24e87a10b52131c0c980bf017a040c0828fab202e05a416c91d91e8240547f88527047a167427d818880f301b477f807902423eaa03cd02900da3bfc07c8e1101e601e47ca81b7023901e607c803d2056384481480792046116c26c80f3204e00240d89677224205647a0407981f200f48158e1100da01e47ca8009036259dc0c6407980da3bfc0db8079024903e68a59021204640a422680f882a359fc89c8e1c81f3408c814806d1dfe409c00480f9036206dc7ca81691e820564455902b0b5205420acc5a702a240ac0a9d36d006644a20a8c4c5189a488a0a7c06d1dfe04860dc8008807b40a40368eff1c2200f409090268257119c09a409782d23eaa022c45300f2408a00ac4e502690026813806d1dfe408496d92a71c221d643bd800908be40a40c081711f56054c7a04009a04e408495387550fee4b6c70884ab00da3bfc0218097025640a40048505008a408c23b80812256302481284b70302122c5f589fb0b2a075c1cb902a80134a9c3ac877101f2010c0048015027904ae95387590ee203e4286929b002a0022092c06d1dfe010c9b9811a808b1314255844b008904761b19020820304049344111a0423874a4b929a8213045c0ec40d18a4a14ac5f790288103020481085a7204e03442df902b098e04240c08e108213118cb6a80ff14d5034604090210b4e409c7d581091c2203340689024821311dc8958bef2042409c812849f0986040c2d3806d1dfe079c6f28eab025606c431d84ed0f390336b6a923f18d102060368eff2042409c000902901023d0408b80cd1f5617140f38383037206cc7558f95040a4bf409140cd80da02040c68227019a02047a09021204e40a422f806d1dfe14348958bf3204a149c24f902b17ce16ec10a40cda04240a40368eff0a1a11e481686ef02be323a040c08102d2027e81090270b4e3844b6a81110ea6121441282b2810302042c58122810317147d59021204e40a422f806d1dfe14340c8808113fa11e481686ef02be28a2040c06d1dfe06ccb3b8f9480db020404f80cd204201b47a0811d204e094409281631c2204240ac41258b0e0584091c7250b99030ea698f9480db409c0928e11024601b481190211aea030c26492eb205d04960918125023e3e5404080cd006600c40369023204240a404f8d7502ea3eac81385c504a2040c0a78479205a4bac95e902f0c0e5d4491c8ff1103e01342f6877b0ffa217420f94130a72192a0a7c06d2046020406681750b8a13749624125a0420334814845f204d048e81080cd20520004091844908ce0492091c151013e0204091818f1c2201440a787252d4d063e066806f031d048e81080cd013e02040008d75024640ac2e081ff0b76409c12881751c2204240618eab0992560418b902f05d6248c9f38a1f00a9048e0918f95019a40a404085a70a4e43143c0913710821d3c2a485050396027c7288159940a3aaa091c331024603342e280808247027cb6640c580824732036d021019a40a404f80810b4e113406285050b0e146c091806d1e8214a4b55883b0eee3134a098b1d205501b604080c5019a14148109029089a027c2d3800102c2534c7d58f9502c6384402080fb00ea1d2c3a787fb0f3601b454a849d0359031604f81591d5607140628f40838b027c04080cd2052408422684210a523024813847f06de3e540ba811f26da172a0acd027019a40a4810844d013e02042d384c504a203e406184e91c22207c0b191cf2cf63d02084c0cd205211b47288753104a1d3c3cd874b0eae03cc04f80810b4e13a426384c9098640ac817902526da025456d8f95202e2a5400b8faa819b408481380cd021103462ac912a819b156404040c3813e02042d382512daa48fc453409f8102169c0d8809f1d5607440e48fab1f2a079481090270206)) (q (ReplayFast.packedGroup 6 0x55c77f403b80da3bfc404913702ad00ae7089021281a409c012c003204a005eb6a80ff0055002e8138003204a127c8104009a042002c0a78eab0012409c2d68003204a0334521400b8012409c2d6810300064094266806d1dfe112400590232042012c1fd849f019a13a4708881f08ee1ff4b399028801711248108003204a0ffc00490270b5a040c266849f019a13a4708881f0016473c012401389523792005c0d10013000c81280090986409a004d021002640bc0049029001611242268465204631ac816400b802640bc00b901f001240ac106806d000200f4005803b1cfa013c491400b801240a4001902500da3bfc030800b1e82409c810850d093e01ea027c209031500ee8158013205e138400b901f03d200248148003204a02340368eff000220443ca814f1d56023c01d81b31f2a08140778315202e0f7410b85b1204d00ee0f48003204a02344088795254a409a009d021002e407c18681e9001240a40019025011a01b477f850d00763844009806100163d0403c8eab009e01ec24f902680f7000c81283fb00da3bfc025841b0ffe1dcc09e81b10366030a03cc4a9256d004e0019025011a00248148017203e07a4186803b1c2201b477f8013009e3aac07a84a91b924862027c44922c9004e0049029002e407c009803d8206409a009c003204a02340f4830d007638441fd806d1dfe143402591d324324c643b887fd23ae1e5420d849d09523aac0278e17017206c415e81012536405c009939724be405201dc05f08ce03ec3be80c4802f053c75580092052409c081902b000640940368eff1822005c8119021093e03cc24f8c66802f00040478691205e082c001902509ba1cfc80a873d204100268158017001200ec0a7940d22ca3aaa01dd02b0006409400b902307fe0024810803b103a409c0818c7a807701b477f804b0006409481387fb093e129c20e40098ab240840019025002e408c8138103093e002423d8e112daa27843a94009a042000c8129027093e040c2249023205a00247ca82050f3e207c8e786272aa21822004c33d00064094813849f020601b477f804b07fe132c032808d000235cc6bb811903660024755803d080e48e401d9017205e3fc418a86912ef2407c3fc91b10e5e405411c82d9056900f60d981e50232127c081804b07fe0194046881f103a20848e787710ffa1cd43c2879b2cf2189c09d841d068e17540ce84f90dae17ac10985af220900ee0019025093e00042039239202e40bc18a91f6802f083400190252042409c0818017089211dc70896d500571d4c4128c7a802f01b426e843f080a005c72d8080802f137421f8023257200048139021002e1c8c37481990106118c7084017802e137421f840500460004036855f17aa169405b82051d563a64004401789ba10fc0368003096e37e4040855f22823112001c06d1dfe005c7d5800302423aaa001c0d3002e3eac03d9027093a40840158f950112079401d803d0006025c04a800105f203bc105901f1cfa0bfc80b82d91d420ad201ec06d002e3eac0158f9503ca0224001809700f6409c258849d20420254000935d03b60e9c01d82f901de082c80f830d1cfa1d9c817403b889613140328b188057000c03d84b3096200f46ba802b039a1c4c2de82228057025c000809500060814077936d16fa007c05a83d30055000e03d90272042112c26280171f56040c24e902b00f207ac2d6821309d206c440f8003239e00ec708409780f6409c810844b098a005c7d58103093a01b477f84d9205601e40f585ad042613a40d881b310363e5462694d31e8101ee00b8fab2042409c081849709ae1364811902b00f2112c0f585ad042606c470b807a80f3408401e879923c65b547088079040e408a03cd0210f32478cb6a8e11239e40ac01dc0d11a01005e810803d012a000481380791c2203fc04b803b2046135c8958475205a05b47a0801701de078c9d24017812a00f481380790076408c26b9465225611d4816816d1e82181c8108e112daa1d4443991e308c603fc02f80171bfe028200bc0e90002005c1898855203e5e2480a403b807a00ec262803d012e408403c8e112daa1d243bb91e301fe017c00081d9205616fc111824d1f2a0be404481ed23a5025e0368eff022e00ea03cc1810079011622584c503b214ac3c0880d258d00f68108079036200f40228f95013e40ac0f8806d1dfe0464814929b0eda1ddcb3f8f41204e0e0c04b4079817a01e4755803d009e027c81580451f2a40a40368eff000202dc6a290272042117c2d4850d017e15242a585270db202047a0854302d206cc7d540bf80da3bfc08c883d1076467c3bb929b2cfe06cc05f40bd80f23aac01e804f013e40ac814806d1dfe00048118525017a02dc24e902720423404b6c8c66817b027c8159029204601b477f80451f2a04640d88110807b027c01e902a813f01b477f90292a7e12748139021017a3844b6a874b0ff6319c811912b090a027c16040bdaa7e4084813849d205201b477f80bd2046319c3fc87fd1006207cb3d8dd3017f025c7a040bdaa7e01e475580bd016202cc0368eff20524084286804b204e117c6a284b3093a01147ca8119080602fc7f880f9253627f43ba8479100240b42f6841e81f34084814902708be1274044806d1dfe06cc7d581ff02d23d0403081ed01f2) (q (ReplayFast.packedGroup 6 0x86c804409d8e261ae41cc406d8b063b7a014c15f17120284596806d16c62ddc2ba84f7017a3cec040802913d6065c12986df111e1f64422931d0ad219a42c9809d071502f60368b6316ee15d437995e10f6a0e1c5ae40a382be1b7a050cb8901420e8c53440a180da02845ae815f16c62ddc2ba86f30d8a1b8c447887100da2d740af8b3716fe3cec04089eb0052025a050c0a101461a1c1d2815f16ee1bcc05086cf00da2d8c1c38945115a1b7c4f58f3b1a12223a051c15f00da2d8c5bb85750de6390451c40a197062dbc0368b630a7252944478829024e2d545bb86f30aea553c56a89df13d64fc4684409f98ba04d2036c0a316aa01b45bf857d0142019c12b815f013e104c5c1409f96ee028c05e8a6d00da027c09a9665170e3ea444786d302be2d545bf857d0d8a1bcc5b7895319621284438409f96ee01b45bf80a316aa057c2a386e3112e216c04f824a817b2dd40518acd02be2d540368b7f0afa3a2c5b740a182be028c5aa806d16fe15f405e8acd13de01b41d380a116fd02f647e80bd1706028c02d826904d603162c78aea817b2dbc0368b7f0a7a529444780a316aa56e45388b4480db028c2c3806d170625044b78b5513d6019c2c28257196901b603680bd01460e1c89189012b7219dc4db815f16ea1ed2036cb870da6028c5aa8b770de615dc03680bd014623f48918bad02be2b343da406d81462d542bb86f30db22e1c369894100da1ed205ecb7701462d542bb86f3070e2ab4ab340a396ee02f45c4815f0de24fc40518b7f180a15ccaf040a3870a02f45c1858d0da2057c5c480a3166e1cc43b7918515aa2cb434582a714ba187205ec0bd070a02f4061ca0d0d0a16342a8814b140238bc05fc4bf016a53d450c40bd96de2dfc5bb80b78daa057c658848722b902a6b688b9d016d028e01480a316fe02a410696a6815338dc05440b78aa24632054c0a316fe02a450991228153028c5bf8b6f070e27ac014849d11ee23ec3709217111e226442287f507c20ec417f871d0b262ddc37984f92af2559c2b485b909960ffc33b8197032a3fb459683a515aa39041948762814727ac2bf820f16de00a43b081871132164c3fa83e1013b0ec438e40298e4a1c9c5bf8b37180a057c371889710b600a44f585b516de16545bb40298e4a2dfc04e80288143568459a8b7680531c945ae8d2d16ee1bcc014872516c21b140408870813f16545b7408197124d7472040298e4a2d745b18b610e4e2cdc5bf849d11ee23ec4f5820f16de1b543b084f50052061c90b888f111a225c44c85970b3220a4419885b0fea144c5e583e1020a0bfc93b9181226e112c040409d96de1c14381809d041a05240ed8193081e2dda04ec54f16ed025e107822b0dc60ec47fc8896812315d46fa4081907214c203dc591075a02cc0ef865880db30dc5c640658b12538a027c15f125901262c08a568077299c12f8ace806700cc015826f067200ec56f8b1b17ba2b045c1825d1ab62c6cac48ca7197a1b5436f87b50aee0aa201dc0330056297401d8ad52b122de201dc02b006600ec52e829304de1a040248b3714e610cc5518449009e094c36f404f8d02223c44a889910c21edc25687ad0fea4ff416a82a3241201040dd811a809300ac01996c2807b16242c5806680770ae4536403382be00ae59283391d6a09bc10d8aa300564d8c6ad8c8d2802469c01988672b724772019cac90dfa43f4aac8da10fea1efc3ea82a507622f1490482d506b60d2c0dc8399074e293a015c33904de3ad410d8d5b15462adc646803319b200ac2b889af151100ce1378eb504362a8c01d803319b100ee5b095b9148100ce19c826f1d6a086c6ad8c8d00571dac5c640258ed622ea00bc37d2cdd002e1eb871c80131c3c380898914a5000e06c8315162100060048449000238440019025204e005c8104009a04e000c812902107f6000470880ff08c6127c25394628003002481490270002000c812806d1dfe408402583fb08be127c286841b0ffe20fc0058479205a057c2a585a70225002e0368eff2042000c8129027093e0024814850d08be002c5cc8be6801740840019025204e0024814845f00da127c0008d4523a2044c5f54009801206047d54001a04e408c0129029000200247d581691c22116c005402580123eac0b68000801700948104001a04600247d58f41005600042948181205100060158f412046000481580091f5601b477f8181205205448104001a046000c8128f41001600ec01e87790efe1e943ab87852cf200247d5800103fe01244919015009e01ec38b901f00ca3e540d48b7d003e00cc1d188dc80cb0c141ed81ed2465013e0d88065009e3e52032c1b100123eac0368eff0122071c4668eab202e010c07b809c809f00247d581ff0002248c80a806d1dfe045c96780a88093408c001902507fe132c7a0800b007610d401e8779102612342eb8e670efe1e94b3c8449005601b477f811700ca02340008d731aee40bca05868f0c1e199c2b28ff100921ccc11f804f0ac23e5203dc0091f5607fc0008096809f01940019025011a01b477f811707fe0124399823900123eac0ff8001009e407c0f9807b0102025e11b85bf204e114c814408180da3bfc024919f0eae00247d581b1038e04ec755825b014501ee1ed83b9070208940d5404f872a585201ecf4100da) (ReplayFast.packedGroup 6 0x2bec617868901661244797420b992a14e463b420983d2057c10485090aea398c9c042099736174c0f886fb02be082463786d50dbe4404447825710f23482104c15f15fa081eb61802883e307c410387f113c5081e0f881e902be081c36a853f0dbe223c43082090416520c12b8067142604d2105ca3d1426281a104c53f0af2082451e8a13181d08262bc815f0daa1b7c44788612906095c033853f0412284c35b8b3e841314cc36a91d102be1b7c447935b09fe1b142b8888d0d660d0c2e9853f06a208245098b3e84131becb718df114e9081e1038579192d081e0f889e52dc626f20f8c1e903e2081c1048a2b145e15dc0618b3c8413081c2c28579186a030c64942079c9628720f8c1e90a7207c42bc8c790af226dc0618cbc83e3289c4db80c3149107a60f4871483db558409a41e996c207962b8958683c7076c38285cc83bf187c958958c83b33c5471a41d3a3de2eda0e8d0ef0a3d072e50b934a838f04dc131835b050a2b0c3e941c584c601220e1d04900b506ee1d48e9682af162c3e440b782324cc406a404981aa04641a78a7b016e04c45368049157a4cc40dd4119823e297c53680cf138e012455e857f016e04c45649517154a057c2f296c31c562b0474482570231047e06a83a911ae07f206ac0cf150203544e380b70262012455e811f28fa064c0ab8aa91829047e0ab80d5182a0e945639685184a19dc0678a6d1502012455e89c7041e02dc098878f0f22459c3f9835b07c60f8412b832307623a2417b9433023e28120abc0cf14da2a040248abd138e083c05b813114f645a455c40d580922af453680cf138e15fc05b813101aa4aac53d40d59502012455e80cf138e02dc0988a6d0afe55eca3e8193041e070c3658ac70de2495416583b12866297a067c0cf02ae29ec02480d5152202dc0988a6d07a201c49619687054a1a2c50a8ac6819f033c56441578092035454880b7026229b437a83452d0e45da06ac049157a29b405b813101aa0524552815714f506ee5528157acda2ac206ac0490376033e53680b70262012455e951702922a9205bc157019e012455e80b715322ac455c8595158e39ac42388910ec255f4564400f8e02035400740b7838e033c02480b703771ee456440b780922af40678ab90ae629b40e2815f016e2b044218a5f26ca08342a78ab0816f012455c8157157a02dc55840cf838e06ec564815f0092271c0ab8abd1572072c82281c5026a1b8c5588897081e165442d958b019d072e55c86f3009229b44e38abd0afe019cb43825702a5071e0ab81c712ca2b220e3c1c714f607140248a9114da057c37a95e10dc634a44478b3300b5071e53d81570da229b42c681bb1592057c0e286e3111e1f340e391ef04ae52dc560873114b9071e0ab81bb159207140af8a6d14f60d14540946904ae071ca5b8032838f012437188990fea225c42d8a7b14da2af446a88d1057a0b344e3857f041e16d48bd83e3125e16da0e2c049181506ee4b2815780922d84536815715922a9455e8aa1138e2c2c365815f0dc6223c448884515721bcc27b87390cee5a1c52d8595156106562ae86ea82af005c5528a6d00922af45588157150206544e38137263e20c43ea834f2c9e29ea0cac1571502235c5804157957229b40248abd15622a9409a854111aa23442ca81bb0fa61fcc0e289c7041e04dc62b887f07c60f841ad84e709c606540ab8a2c838b01245b08a6d0d961bcc09a8ab10376229433b8049157a2a9409a8ab10b2a2e2c54c84f50a822d840e2917f158a532456094a114aa209c8b8856c838b20d44228a5a8377012455e8aa50b2a2e2c54c84f50a822d84417884b10b652842da8ac1138e1a1452d4191ab560642060c72d018106ce2ba92e082235c2408841adae120e420cec0291719033e2a38a4680d701ac0674191a29618ca0c6c6b5049d062e1ae8c728183035c11a4049957201244e3818b14f6065c0608aa5156213e42c3857926c21544564919d070e057c2c9916e831703045528bff00922c24392950b0b420f445ff955315ae053e11896a6818329b402489c7156221640c64091826e13dc0cb8a0b18860e22024c0490e4a166a024cab90e4a04d40248ac9070e29b40488aa50aea1514370888f15621f3441494a103362b0454c8e152b52095c8f78a7a8123062c0248ac9070e1b1409a8ab90e4a2ac427c853f0dc2223c44688910f9a024433b848315321a24342803281232b2453680c12d9229ec0a78032809359340c88049070a2a9455c95f315623054048419186fa2b22024c58b075a01243678687242901261be8ac902be0e145528ac126ba2a646948048831f0de484e418b94da062c60d8aa48317062c0c6d3611591062e2828c7d1936141463e838702be1b744478829108a162c11683ab1572176c2c9920682c3104409a41598f2620c20abc57f058e0b24acb41538d8a25c20a7d1ef1c02095c2e78926827f0dec547413d97121bc4a81413b8e461aa2093c3c72a590496367945a82430e8c1e095db0e36571c5698205045e0efa08ed2fb2ae9046e5208e7b19862f94acd8b8c82330d6c3ea889913721b7a089cf0f0dca3c8a088c58d1ce1040653f813481f7060423840f989ba182a07bc13706d903ce7cf87651f8903a61a58ec481a71614341873881a3086c6ae40bd9362069c107830e8143))))) (q (q (q (ReplayFast.packedGroup 6 0x48740138af3130e25f4207896a84b7062401e8231111e1f640af808901160d0c1a5823f15e6095ca34838d11c5094e8c8849a84a3098c08c424b84a2092c0c48387014509464c181890112262c20789728497092c492423f91ea4aa4488423d908a1f64044808d047a0944954823e84a321143ec890b255208f2125c24b111e1edc47d89a5049e296446f424f83121b64043808b0cfa0b4c126c25d0231092e48c888f0fb24aa40148188848f175c33a423fa63a243a11ec089011a23ac98e88f2846b2e24954891284630624101c15f038300f43714189846224940e0818911bd07060e088fb039b097402441c191f607041938048838308d44d68089010e022c16787bd0f224c940e082031366256a0c4c9ad039a0234391823d031222fc46088b5117a439442687e1255207c445b4189935a08f43918231031208fc4bc8921264a1e2c8ef92a903e2243a11fc231124a08f44d6898b0af202240469325041e1e2c3c891710fe632e42b541898112023404388f311ca2dfc477820f09f2062211ed361135908d60e688c484071ca44c541cd935a4d840e641cf8d820e6c9dd812d0a05073611a80af039a08d4044808b039e0df47cb41cf8e4609da0e6c723046a09dc101823d2bd61c8c36681cd039e1c4c259849684071c8c11a86cd047e091c12581cd039e080c38987bb16c258dc28e424b846a1c8c044808d0116092a123c2350e460224046808b048e092e13b8f98848f53ac11a823f0e461b340e681cf13861c4c3dd851d16c108fe391808d010e022c13b8eb0846b4d74abe8b61046a251a11ec08701160df47574237889604d211ac089011a022c4d289830cf61a6a118c231264626b2118c98b135a1bac0428089010e0dfc2ae8557046223cc4b1893112a213d4484890f25521f6c3ef882b0f2239b40cd81c112fa24fc0d188be84631bac2ab855d06fe1cac11a808506fe1cac375855d0aae08c442687e12552242411b42358462211c41b882b11de239c47584f90b2a39b4573823511e908de1188847106e20ac485890d120613dc2ca8e6d15ce244411ac6e9133908c6044808d263a43944a7422f8db200ca103c15f040d08ae1e189e88433032c000421791ba17a41ce4215a4420bda106c037114258aa0a7c14f006d082e3328ec084131c341398d52840b598c6a141d383a62dfa0ffd64326ba2c8a0f4cd250e25029e0ff80a683cb090c8cd414f848e091455a9152829709741318b1a8293098c31e831c8247098c12e8af08077048c01d8b6a8247098c10a40c387520fb416b8fe4809f4ebc773403d809e25d4027814911522ffc392803d0b0e14cc36c919d0b42052c0918205169e2b8c0a78385069a258407780c307ae0a1c32d8b3908d5052e0f48148809f14fc01e814903ca052c0278205826a048e01e81491426048a0a5c5870de61bc42798bb312fe0812091cf63134e2eb4ac7403d807a14e46458123007a14e4afc81e50cf2013a091c03d0a7257e409181e519060824027403d8296048c0a481e502be32bc104820b043225b45b587b502a600f4651420b841623c459d87b529f61d0c01ec257007a2a22105d037152e17942868a9a841319e45fc420595122e020f6c3790c7d052e37986f10415048e0a48e4f03ca14ccaf981230a72052c7b4804e82971c942c48b4314ee1a141ef85c3223a13649388baa82471b640a4819d0e4a393c09186cf03ca057c6378a35192e04dc2f280910cee3bb45d788ad074a3922091c1490a66162c11381228293052487640bf8b1a28045068685029602fa0a4c1e50a66057c0f68131029208145c485e5195e14f436a820d2936095c1a183450386019c5db8cc714020d443408b12840b07b40a5814902620794299815f0d8a1bc410294fb0cf2095c45287b50bca019c3c886d516fe23c45b389e50e862804571825511660a2401d82b113322ca446d8b30840b081437881ed026207940af8209194e14f4a0d42098f6a179457642058de208140f6814902620794299815f0d8a070c12b820d0412221c3da815310fa1a843518b6713ca1d0c48095ab095e2d2c5d88b28841319f4104420d8a7a1b545f48b7e84132d3c7178b04840b07b409881e50a66057c4ca8b410bca19e410481c304ae0d6c3ea88990dbe1b546048547193d07b62998a3103ca057c10682170456095c117899503da19e468382048457085c1068b7f0a6628c40f2815f02a635145dc4217841a2dfc2998217146207940af81c304ae24ec0a98c512df609ac1348c18841b14cc51885470a7a302410681c304ae08aa106c53d0a8e30248228a3103ca057c1178257041908be822853305e2019a10bca3103ca057c4ac82170a8e14f4604904500ce095c115820d845e054c10694fb187108be5c494fb16d508ae82281e502be56dc5a7870d0f6a054c4808742842f256451881e502be2dfc5db893b00ce095c0a991ef0faa226436f86d5169d085612e8b02841b329433f8c3c841304d42a381ec840b351403341f1874a56841e8959f2a1608145b9871a83d307940af8a3883cb07a40f281f083d314cc0f481f1041208345fa8b9b1f4e3cbc24880b3042a300c29c8c74842b29dc26c9129081657c2106c5770aea08346184213895e2512106ce4f03d207c41138725168508260f881e902be1b641048bfb17125b0c10585750aee) (ReplayFast.packedGroup 6 0x9b482980571d6e07b40c8905683db12a463141c78bba19542fe870f2d3219ba0c4ced90bba19540c48b470c61062632a95ab0926424c84c84490bce062423b90871c720fec24f80ff28c5062632a86ed031256ac24990932132421c24f8c62831306242ee865517ee18c20c4c6552b5610ec21c9099007a11242f3909d08ee421c71c8495008203fc40a909282d705f453f40f5826e410c1ac40f38dd21c04b4b40e781e6039c65e898516ee1c8c00b844913664d841be8c8118f232dc64b86e90c6e32fc749842901ea05ac09d8bb52cda04dc51f935d18920c0c239416b97ae0ce4531905481eb4d8409f86db128503ce39180f30a0a4d845b040e78e461b3400b896516ee31e420a80e70df62e6c57c8b6116be1d145868bb504ca17e431b8dea81cf039c9b08cb681cf005c07386470091039e5bb896518f2005c2a084150bce039c4f386ad161a09045af8a3f038e0122073c4150d4e1bdc2f8401781ce331400b813481e726cc63c40e781ce04d44c280f281cf03d40b58b77176a04d40f68e630e4a039c1088cbd03122dda108c05b04ae47bc3ea88990145039e731898518920904341805b161a095c5d6815702be039a0f6cbb516ee32dc0f6824100b6095c8f787d511321d8464b41ed989232dc2be8da104ae016c65e8189a7be03520b5c0f502d606645bb8bb517ae07e41a2815f031231e40f68a3f18020b320f6caa1026e3bf20c4cb77176a284c64b8cb70a7a30a4b33416b81ea2ddc5da8135068a56ac65f815f0da6526c36f8131111e1f348f78257296e330463c92ad111103d60f6816b01ea4d741d281352b5617841e8834b174a03a207ac1ed02d62ddc65e815f0312330465b867926ba1c5407a41ed83da07e60af81aa83db05ac3678685026a07b41d388ad015d07b6ad58cbf0da6057c36f888f0d8a28fc63095f32a5621c465b8af90e4a15320b5c16b045e016c12b83d106962c346248bd70d0607b47318bff0146223c3db931514c6584c13f41ed96ee32dc2be8c970a7a34120d5cb77161a5b0c65e416b82d606ac0af8cb718920904af9857d03af00f4af041ab82d6062639283a502be0f44acf871b054a00f434586e3111e21e465e94ed198105ae1d286cf0d0e05ac4a2815082d7016c12b803d16ee32dc6248cc10afa19ec682416586ee05940b581e081cf1b7c44787cd23de27c40738ba282b71c94367892700b61af42ef8a772b46220a0a8c72517fe0f441a58aa90e3603a4877838f1701042606c80db0fb903d61d2959f05620f44aed868926ba17949ef813101ea1634572801a81eb2a7455089be80f701ec3a3895e81e72b449e8837903da2a3c36d85a481cf04dc550835b04ce4ea204dc05b2ad62704493407d9ff6167c1618ffe80a3142c6924013a2ca3b4400980d7021e043484c905d00fa026c0bd816300a23f147ad909d0b623b4407381b1068203ca073c1e725e6011c843409b802601f4073810d1f8a043c8b28ed11e22026c07a930d1eb503d684c8171213a16c4895908708be2822073d08d2132039c84e84530269039e009807d021a3f1408791651da205c40bd8f5b1e224c3404dd05d1da2014615e82c72806486c8044013801a459476880830aca014480490871e2206ac8508013211a134408487590f32039c84e817103023d6c79e8fc5060e045c29580f501364c2c108815b20ba0af41ed82f9066d039e1fc850d089a05441f98f5b02d23f12009c1ab2142020c028801f22ca06240eb90871e2242742868ed1002605a47ad967f0ef2467c07381f91f3d004e8438f11213a3b447e281eb0b563794009849d0926424a0c4c1ab2142020c0288f11210e008c01091651da20604183843f2256062484990990f523e7a0ebc0830046075c21f41c1889a04d20d5c083004607040d5843f2119070626e81c083af020c0289165042e075c0c08227213a0bc437683b6842f06c4041802122ca06240e0d08d035706ac84c4109a39e1dec70e909d02e204247ad41ab846e421a0c4c4c101da421c76884d709be137484990a32142426449983fb254e1d543f187f7091a403415d83950702508483d415d842a4682063d5930cb902d6b35835a811b06ac0d4801f042d022e31e9512811354d405a8fa102160fc2006c00d0312057c4d2934910f622440e0400d8112022c118888f0fb200341d883d107162462006c00d133a08c444788790fb21e34125808d0116031c11a85d702ba19cc345867d0cf61c6c46f89470e4a08f2063c00d133a08c44478879108a1edc3c6824b011a022c4d288fb049e031c2eb88df0ce612bc1d2867b004e251c11ed35d1c250576046808b048d03261588b9c810f0d2cacf807107421c1497d871c810b177436780ed0d2e0a2c66a86350caa1442006c231111e1f643db8189010a00341e8823f046a0324aff815d15e6140427f8a37010d05761e8823c819308c4447800d07a2096c11e400d8462223c006825b01910036118888f001a032642280c7811202344ad931d130500360c48231111e1edc042800d02ba265caff8af309fe28dc4d2808791f6093c46f400d86ee0a2c1b886d1001a4eecad191290e4100360c4803d04960f6c046808b001a413c8719047030649fc7d883dd207d003600680c701920234043947513960e041d282851da63a3c1de87e923810a160c4808905c2)) (q (ReplayFast.packedGroup 6 0x1bcc36287270e3a02342d180c12b12080c447871510e1030604683a901ba07f2046c7270e3602341d481f101820efa0f8d3f32786273c6a940c18e4e1c6c34a871d01821692046c1f10e221c3c1408ded050207c4388870f0e4e1c6c38e83bf014a404ca9a9589011a057c0278727228a00f4110824683e30de439383ed275e17d2046c1f107820e8c0278ad30502082404681a900620ad462e871e841307c456983c107461c9c10e41f18e4e082414181f084130e8c3938de11a05013e027918481132924014806d1909013e027938b0112013c36c80072d5a0664104818302fe11aa044c04f01120ea4393812f15a21a62097c315025d02261e3815f2d5a1c9c14082b9004609d42018089096d09d613a819885730664b56804f15a2057c220827586f2082600987ee8243461456887e51271013e0908209078e4f44027870f04ea2584140849102163b9a13ac04f0e221c3c104802d003a09d46f68066809f082409083c7009e07f2104c1210c360f241d483c717fe0304077802d003a08249f989cf27990a0e30d83c90782571cb7680c11d5104861e3918505720484b69949282431c9cb5681211cbe066415c8203112e216c9e88593078e057cb02947506f2423400982831c722edc4f9845708b616ca090c72714b2048215cd3d115a244fa159cacd23de3a9a05cc0b913ea19f44e640b9868a02e4ad8867d138902e601e80b913a6274470189d88547028c33142938db2028c063428b8dae3bd20c4c3b303110a1e14b9724850b06144a541d782be075a13fc15f02a5097e37992d484b7194c9a2424fa2ee1ac43e041ef8d4a0d543a1405980b2569a0b5c16b03dd091e5d995e10f62275468a825f12a902e64ed806d15f5028e36785dd01460d2c3608085057a02e412386850bba180c0518085057a093c05cc0a30bba249c12d824500e2080c44787cd00521774493825706b604c450680b884b7177405c86850b1a021449382bd01461b3c1a586c127a6176402b84be8173028c2ee892704ae021415e802902be2c5c05c89b702a502e615e958e810b028c36785dd06961b0405c80852df6093612d8b9c839f04c4703408581461b3c2ee834b0d82021449340b9839e09342c480470146177457b80b9074e089c2979592817300a402380b902be09fc0238afc84ff01b44ee424d808e028c36785dd06961b04123c57b00b5073e023802902be2d840e7805b04ae021eac78152810b0f440429329010d073e05180470d9e17741a586c10d0a0f4404280872652180a023c5dd01461b3c1a583a50d0e1b04023935d049a162409481cf079e43bc1cf921d2239073e1d2834b039e091c914425b84d22ea2126c3a50d0e1b3c1a583d103e2073c0d2c7030969011e023813500b6177405186cf0696011c34386c1268a1b640d286230c42032c1e891ed1d7906962ee824101465bec367834b00b609a41e8887701d22ce4ae5837711964b9c0f740b98a66177402380290406223c3e680b9124e095c1ad8135026214fc2a391d1193d02e60238e4e8147096c34285dd0052080c44787cd014653448f740a384b606949ae8add014600a436c824c814700a40d2825b017209fc5d38203111e1f345b080a3075632aa13fc029034a096c9ae815f02a6099e56e82658cfa2f0212dc0290406223c3e6825b00b6095c8f78ba084b700a4101888f0f9a016c12b91ef0172011c4148ba7175e066c09a41a5817200a4101888f0f9a096c02d82570349096e34285dd29a2092e05c80290406223c3e681a5a3de192205cc0290bba080c44787cd124e095c05c81a506b604c45068203111e1f3412b91ef02be3a9c12541a58052080c44787cd0bba249c12b91ef017206943678269173a56cc36041a582be5c24b898915120e22e401e8e42817302e42ee89270052080c44787cd04ae47bc48d8b6c81730694b8480290b1e080c44787cd0bba249c12b81a523224c5405c956b006e0a242ee86cf197645720d2c03d0052080c44787cd0bba249c12b91ef1d4e069468240b98d7e0d0caae404780521774101888f0f9a057cad58047120219dc05c95b9124e095c8f7824b96b6054a05cc04712021c3c38085dd2cca249c1a595ff22a256e41ea90ee808f599405c85dd124e011cad580290496093e1a5857b2bfd092e101888f0f9a095c1bc91ef15b22e445c78b9306aa1a0c35593f8817319542ee9699049600a401e83db0bba249c32a95ab0172080c44787cd04ae0d6c0af958f0672054c5b0855921ae41cc861850f094a30ec546424b8406223c3e685dd124e095c014835b0262313c4804247a43a12f2120c26b290e016a051cb6123de0d6c0988581044e028c9b28e60814747bc53d83550d4a028c8f78b9523de0aa456e415382a61a7c35587c28033151c63f400d801a006211fc00d280908f60068f9a846b00347c54231801a135202ec00d00b9085e006952e842300346f440fd801a03f20f6c00d235d071e00688b0832300343974189801a476a028c0511b3d02e62498e3f09b6464424a40478bba179c30384492b5619540c4833d02be3b64b4c85fd0e021c3c37481c72c463b940c880012882124c75a82e520a640e482b903507f61e8c3d587fb10ea193c6ff80b912f63adc023841c8323177432a85fd0e1e062419e8ee51db25a6438086e902be56ac1448eb505ca) (q (ReplayFast.packedGroup 6 0x645b0806d0de2056c3b48b8880db002c02380190bce080c0a9888e80d7002c02380190bce080c4478b6102a61bc40ad950f171100660af806b00da00640f8802880331b640ce820311321fd4005804f008e2f3c0368c7f041e0f841f182ff07622254436888f0f9a22340af80190266322c06a8c8912ae175c1958c3b0da602245d391ef04c20ed47008259051e185430b868d080207b2036c0470052289c00580470406223c3e6815f00322d84362806d010e03ec05c8870810f002c00c83d1010e3ae4a8580c10b49021e1a583d10016057c5b087010e061c14acf89cb1672572c0468257243a12fc043408d809e0ce401e84d3009101b60238203111a223c00c806d07a202261d2842f031603a2036c7cd00da095c04685cf13ee292c1458a3480db47bc4fb4019814602240cc81650406223c0058b610d8a04f410188990fea225c42d888f02be002c04481990032181c5b0804f00da31fc5e786430336083c2da917b012e16dc380870309ce30c44ab8c8b0462288a0cdc00b008e057c5b08a25152e26ea036c203111e20a4430815f001602240cc8019008e2d84a50806d1f4628ca0b2c04700161b6400c8b611cf10226023808900ce095c0058f630406223c5b086c510e2056e37b86f104fe2e22044c047009e080c44787cd02b603ec044822e82b7002c0238203111e01ac0a9cb610db21b1443886791032067207dc6f50d561bc45958e8106ad01ae005815f008e01aa044c00b16c2011c101888f108a03ec04489a881f70d2c55481932dea112424380fb2772164c2b5801681f70e9407d94ef077d03ee1ea86ff2b4502261e8834b24520a9400580470406223c43c844916c21b14044868b29da2e2400b86f310e2322c104947081130f4434481a50e3501ae5498088808f054c07d935d00b6095c101888f0f9a057c0058b6100d60f440a980fb26ba016c13483ad001601c41a581a1008e10bcb4182dd141e0a34381816482a7054c7b1800b16c2080c44786c52be621c200cc5450031054e9ae80fa825f080c447815f16c21b147b1812110e20d7c37a86f1055e10645cf4121940621c207dc6c500162d84101888f015e03ec090958910e104864618207140503ee00580af1766002c05786c50db22d84101888f033a21c4afd826701f602145908203111a304c2eb828b160903ee101888f0f9a1b6400580af033a099c040d571009101ae06380fa8017002c04083ad276601ac0848203111e2114414803d17fe057c090858b0e4a089c5558559141e172443783d7063e164c0d781e30bb60e1c0148977174d04262c58a8880d7002c04083ad2766057c2c587250f921b640cc8227021219940358961294605f40bc846a80d7162c39287c903322fc40354121802e002c040858b0e4a1f24101888f192e00a465e8c791052033cb7194a082130eb49d984490e4a04bc6d1810907a20d2c060851114410426392858b044e2ffc22483ad021204844b08bf122ca3a52097c58b0e4a1f24332408180161c94101888f108a0204a8583a72b42164c0c9812f02a615a4b7f84f718dd054e040800b0e4a080c447882902be005c0d58c79192e066cad48c48825f00a40058081074e057c3928b9b02a60d240fc96c30aea3212040c203009e0204014812f093a054c0ee815b17ad07761018575179e056e154804882a72bf42ba8b0c825f2e6c040c203111e002c362812f165621c40408acc825f054c0ad8203111e1f340af805b04ae04ba0adcbb30406223c362815b15ba0994438415b82a61a145d983870406223c3e686c523de095c438888d2bf64ab472a8e0082a7013c117400b83ba1c94027800b02a630341d783d10182056c1298a768413057c0f8c03d00d90776101888f0016077437b86fb00520b14722868117c62bf20eec00b0406223c3628af910e21bcc0fc41538052002c03382571daa563c13f412f8566054a07dc6c510e2054c595400b807a002a063caad23de3c82005c0c71766080c448815f001603ec5ec815a81f71b6436286f91dba1ce2005c0c71766080c44786d90d8a002c7b186f910e1002e36c8689025e049400585590b12004e32e88e080171a2409781250b122ffc39286d917e2066400580130b4207742e4818301f5004e34487250d3203bc427871880171a2409781250db2196c0cc872517e2162402780c71766080c447815f0d8a002c43783d709221a2c18f81dd2b961ae417581f1002611c20f8c1850272309468a887083bb196c23585cd02fe3aca097c5891bd9049630d868928462582063c15f0e4a05441d283d12dea1b3c3848de10e360304ae180e91336188446c806b03310286a2c8621230901f6379932680b33fec03e82db1d6d015e13780a0809f031c0278057024a01642c383a90e4e0f1c8c28047025e1f3a063c23300b1023636c805b018e407202cc04f00ae0af439380851dd1015e02781dd00ae016414985fe80b3013c2ee8ad1078e46140468eee80af013c0ee81a30d9e015c50680590a3202fa02bc257009e077434286cf16a609b402b84bf0b1207c402781dd03461c9c1258ee883e3013c0ee81a30d9e1dba0eec04f03ba2b441e39185014602320eec935176610b48b0958f03ad04860ee867103c1030638e84e10e35013e21680c1009e3bba060c04f024102363f28ee6809f0f1c0278449002e) (ReplayFast.packedGroup 6 0x19944128cf708922c3c30f8cfe80d30074366811900bf017c0348ce9052a355a034c29b00d1017e0018cef1ab20a446b8402f803a000c36786cd0cba18e467e8d951b020a5408c401d80061b3c38586cd0e0e00bc32e8639274e33f46ca805f003a35ac177829b14bd007600186cf0e161c1c121801c80bf1b3c15e826f000636546b582bf1b0d00be36786cd00be021c137802f19d200fe0ce814b009100be367805f010e09bc052809d0c0e00bc310803f017236ea01fc03f00062dc430386cf0d6a1b3431686650892030c6e18db91ada189c931809281871324024829b1ac640646b0405f814a027436786230c5633f46e58dd900be012414d8da31ad6376c0f2836106ca36dc68c8dab0186350a043c0a5013a181c0438cfd0c4233fc67c8cf719ea189c40588510d25021e052809d0d9e1b3402f80871b76370431086651b861124024829b1b36358c0f2836106ca36b468b8da71a7a030e25581f30421021e04e80870c4200bea90802e810f0af405286070d9e1ad4366862d0cca112405c80871b7201043138805101a1d5c3a992ef0126346c0f28d6c810f13140018b71014a181c04390191b31021e262836106ca021c80c8d3a810f1314043830100be07cc1188211046a08f43a08db5093a0fdc4c78dae8173000c5b88dcd226636c2052c09d0c0e000c6ca8d9119de188c31080ff1b1e365c22b8d8906c20d946c58d35061a07cc11e8d8c813b000c38486cf0e0e02746c880b903ca363425f80a51a1d02e6001809d19de1b346ac829f0231027604e8cf90e121b3c3838049053a33a40f284bf19c633d4052c4ab02be034204ec2a10111024e14d9668809b0a6c024403f807e33d40268ce8811b000c14c829719dd01be3068cdc803b0bcc13740118d220dda001c08d00061b3c36686650006004403788d9003901be03780030d6a027404995ad19fa008c88c409d8022000c36786cd2716198400ec01d1b8100460378003026a1b3c36680110cc2001c67e810f010636dc01184431b8211346e881851b450046049806f00061b3c35a86cd0c5e54c4008836719f90046087808300460042037c09300060274895806f026a1b3c36686d108d6157c2d383671b8a372c0668db6813b000c09a96e100de027464c403f808200fc6b0409d813a1ecc67b409d889e117467a409380065b82046c0030d9e1b341b3401d826a372c2258db68007000c00e8093005a023c9d093ae8007000c38581fc81131b3408c408799e640646d2407f9a7e35446e38d7f1b5236f469781030612131411f40378d9a1b448ca40258e121bfc9394003810e1c2437f92730006022418886cd010e18dc22487090d9e1c2c37f86d10e0e2d8471d865d067e00cc93f862101e20af401b808d00fe440c0528f6301720d8404e812f004900de36686cf00660c4493f82bd183e38ec0158037012e030c05ccd1301723672061c36106ca05f46938d4d19e6598c69c40b999e2389c6cc40979b520d846cf40378172095c36683230d9e0ec401b80970a0e046a05cc7090e0e12fa04bc7090e0e12fc033403786221c243858037037d02366a48d5d19d2359c6858d6d06ca0d8402f8e511a66357c8f181e7042d0226224800301121c2455580970da21b343678e3b0cba0cfc30380f1017202348ca8d68811b00ac04640b9864602243848aab24fe1b343688b6100161ae436187072b9612fc1d883d12c862f0c8888be4812f1b445b0800b0d9a18dc367870b04ae01fc752959f004b1b3c36686c317861bf401287d5170a47bc5de408d99f605546bf4089862a1bfc189871a810f021c900831306221ae4927408787d2000c028808719e101460b4847908f605d469b8d9b1b3e14a40284087844a0f9c1f484490e121b3c35c870b0dfe1b4438380871aba0b8c137915f018640c468982bd03aa07a444981b71a8d021e11983e707d21ae40158b7b1b3d00ae36786cd0da20394b928abf04c62a4c6544003800602e404b808900061b3c36686392a621a5404b808708921c2438586ff0e0e057c6d1808d030a060c01540b9821e1202043c70b0dfe0de4043833511a608ac10f83ee81130de46d1400388921c2438586ff0e0e000c01e815f1b4637440c18477005705f40b98d5519fa081442f4003805603e40158089000502163668a4e8007000c19980ef078a087c38586ff0fcd000e36786b50d9a4904929833b010a000c31c40898d9e1b3406b80db02160cd4044821b010a359c68586390872111c24980d109463592015c449183e025c087810b1c3e00ac2498403088d00ae38486cf0d9a1c1c25d85070e121c1c25d86d10d9a1b3c01582bd01724d8c64780d10d9a1b3c01586d116c2047c66c919504c6106413840d18d9a318a05cccfd1b96371473a8d18812f307c90186ff01de0c4c18a871a811b00f40af8dd081131b3c9e188d304dd021e36786cd04de0342042c6cf0d9a19aa03fc6cf18e101ee131811e806f051c0a083112d2a06c43858707057a3a1c93f8ebf051200dc03d817d00fe04d421c847e80ff1124b70846a80f71ae41b88cf11b3a344c0b3889308da367a036c13100f501ae12086cf0016249c04282690cc61764b1f88ec8033160c07b400b80162d840af8203111e1f34414801900d601b40438b89026e01fc2f2408780160064101888f16c23862036c00b008e)))) (q (q (ReplayFast.packedGroup 6 0x28fc4c08bb5041e039c6628aa118f200bc12b8067006e07e465e82bd04c6080c44b8899192e216c3fa80170a76061c2db917b07c616642cb84e7031100de0af81c329e252da017d1ef0faa2264101402b8056039c662402b8d8a080c447889710b6002c00b802b1552064c01e878d00222f5c65b8715147e57cc660947d180e21c433c81311892044465e402b8406223c3628cb7161a28fc5088cc080230044012c04f19890076744806680232ddc1a79361196e004464b8bb52cda04dc51f4011a66231e2002c003074a0d2cacf80c90d81000e00e800502fe1c2400185330dfe173401b8002800b1bfc3838005000614cc00e87090d9e1c2c36686d100ea3664012859b00a205d40ce8da303d252642868644800b1b3c36696e106ce00bc00e8179026a000c38486cf0e161bfc36686d10e0e36dc42f844d010e370462d91650bed000e36786cd000619940018011003a11ec0b78d9e8007004400180391b263744015801100723744002801d0d9e1ad436680cb2e0d00e60b8801c80231b3c3668011007201141b38dd0808b5b8401cc449000a00446ea80031b260c0469f801d0d9e1ad4366803908f236f46d98dc7020a19743038635047a07cc04b403980221b346e886cf0c7200140018d931ba2007435a862f019600ae6b4829d009100460158011000a54c400e86cf0d9a061431c8da28057007423d96e08023004400e86b908ee4ae40c2817b0056378c1b9402b8022001400e8a650196459438380030e160bdc00e87090d9e1bfc6cf8d5d03d2344c0c08d4b03c25b7a008c0050dfe1c62002c01d007200140b7818502f2004401584791a56017c0348d3f1b8e36cc6e781170089017e01c801d030a05e40b78011000a00ac23c8d2b02fe1bfc38485c700be1b346a78d41194100ae0158011003a00e4383870b02f206140b787090dfe217c6e88d431b7e375a015c637003a00e401586cf04de05e4001817f0196001402f86b50d9a1b440128639191e4d8c31884df00fe01bc9b28085026e347c03482871a4501fe00880030e0e1b3c015801d04de1c2c0299309042a1c2425a807f1c2d004600e80390e0e1c2c01586cf04de014c9848003042a05bc08393c301961ae4008407f80560074029803926120914383817f0e161b3c13781790e12076c0018215020e457c9e186b900fe03bc190918e80ff007401c870b02f21c2437f85670e3901be01c801d000a0614704402b807200740c2802b000a017c00e86cf0d9a1b44037807f011211e46b58db70a1a2a9c5b24089805601fc28581310072007438486ff02fe05bc9f085cd157d01fe037805f0056232409880050072007400186cf0e161b343838d691ba211e46e38dbd1b66086c17b82ef020e05fc0b7831b1aa234fc0f38117008a373c348807f0c422fb2037c05f0072007400186cd0c6e02340498d931ad201bc14e836102fe0de40448a8281270234015805f007200740b7850b02624f840498dad0a5234ea046c02b00be023405296d30139029636686d10a1a323a04ec0030dfe001402f86cd0da235e46c682972e4a166c56540938d9e1b34368850d0bda321a046c6cf0d9a02346b4402b807200ac034408d9b6617b466c406f9afe374435a86cd1b7a18c40374069803a0614034402b800a00e400e817f02f200940158d1c800b0074001870b0e0e02347418004811b5b7400e4005803a459400e803902f20614046813500be1c2438586cd0da207840498005013a35246858d6903723964285409d80be1b3c366821a800b000c68e8d23058e0012049c1350d9a1b4457f86e71a5e14dc583408d807205fc00e4089800636a46c983dd1aa1021e29f850a80d305e4697405f8da2002a01cc01d0072017c034807508ee368c0018d89003a1b3c35a86cd0c720124318829d0196357203ac0691b46000c6c4801d0d9a1b446cf972500560a5c10c8d5c80d300746cc847b1b3e11e46cd8d9d00063624384870b0dfe1b34368870700a2352c0cf85b118fe14340f481631a6e5c943a68529064a2f4202fc05f1b4601a46358d9a80d3367409a844b1b31017e01c86cd026a1b446cc84650abe367a01ccd9d007204d402f84611b31017e01c86cf0d9a148a01cc01d0e121bfc01c8da308f601442e64039800636246ce85a7003a1b3c366803908ee366c6cc889d0002032c6ae85ed02be336201cc0031b120cf400e87090dfe1b342e685c3021a029c18f8001052e0462017c6cf0d9a102200ec6cd023200e40178607003a1b3c36686d100be095c034807519c233ac6788ced00c6023467e866519ea021c67b847519f600f40ce8c8f1d4a14342848c9c810f33e40828421098a189c23f91cf02e6060c8868ce503ce339a03ac70700061c2c367826f05e608e436682a1052a35f46c08d6f0cca112417d8d81057a181c36786cd0da235e4b6a87490ea61ebc40188250556189c6bd861f08ea360c6bf8b0f1bfa00f46478cd90a6a32ca034c03900061b3c00e802f0d9a33bc6c28d7116e202346ca86651b1a0104224860700ea1d248d990348073000c367806904de487415e80391b2233bc68780871b1900e604480690d9e09bc15e921d003a00e414a8d7d1a1a35e4043c4ab08c64eda01cc069243a0224122930900721b3c13782bd005e00743668cf919d6338c67a808d25de12ac67e875f04fa) (q (ReplayFast.packedGroup 6 0xf60098663188100a658f832717bd00762c4806680170eb41aa835704ae04c4007400580160074002805b070a011c664401d800a016c0238cc90016001436c804f0066033c101888f00921c94046801d00261a247f68665005203ac2d08718805300a40928bff0e4a03bc437831f0d16404c1749165027100a60559012803b011c3628f630a420482002c00b000a007412b809d014600a4005803d0146001400e825700b6080c44787cd014e074a014c0110de6080c44787cd0d8a2e04063802923de2d6c438403d813a002c002801d04ae1b6401e819d0146080c44787cd03de26dc00886f32b1e5422002c05b0016001403d809a800b5bd40a28005162d01ee12b800b0406223c3e6838503a5000eaad800280b7080c44787cd001602c404280a300f6016c12b80a7018e080c44886c50199029e134834b014d0216058804f008e2f7405b80d1001600f4101888f0a0a057c02386c5170602145dd8121059a3d8a068c573002102de0238a49008e00f4101889710b602dc2da8ca70193165400840b7809e011c5ee40b1809e1b64019820311221b1404e958f01990276005807b80261b6405186630359011e023867f001600a49ef80b6808f002c064804700f60e14046407b816201ea023c0b1008e2e84101888f108a011c0648aa9032630fc04e8c52816300a4023800b0bce080c447888d187e3d8c62f86d5134101ee5d0804780161634064807b0d12011c25f80b301ad011e064935d0b1a032403d83a52df600a4101888f0d12011c12b9479026237e472b84bf0a0202c40a7404781921a2403d83a50b1a0d2cb7d80d102be179c36c82f7235a02c415885d901aa46340bd8917026a011c0be8c6501b1035e344834b074a12fc16c80d681b3196c74a40d7a9fe451ca7e90ef1cad01ee06b80290406223c3e680c900f647ba06bc02901b2098c00580c901ae2ecc0718a790cf2075a071c0110af226d206cc15f0406223c43094831781035e059858d101d03562c68ded0035034e320800081a3004c00540cfa7863aea066c25f002103261038203111e21840af8a5d29062c82061c575002102fe4ff89ec8173323c66f917318c5027e29b809e81533684049c257004101160228272810f064c152869a810b02140498c85074a02a43448fed010e1c8c6648ca719b20044557840e8153329c0548135010e2e0c7b18c59199213943658625002102be1d2806e810f0e94043806f8d1201ba043c01118b202a41a58489010e4d842a88cd902be00f433290d68153004c7b18c59015e22bc66c815f0152161cb7d8a88815302a465340af802604ec62c8f63194e33640af8b8101531bc4664857d1d15024e04986870696029409d825b2bfd02960058c8e81270d2c04980a5014f0e945d296fb000a0f440a280e8814b1a1c1d2834b014902161d2834b19ae322c3438093010a029613482b12ba64d9c4a64085adf62e740428111002602940988cdf033a23a4053408581261a1c1d280a9065a1f1466d8caf026a10a41a5808518be2bbc1be9088815332bcb7d8cdf033a016c101803d04ae09ac4478897108a216c0538131015229345a48ccf03960042054cb9d17a9029ea608202814b155c8c64093adf60d2c12695fe80cb0e942f3867901260194645872319990276906801080cb19e41d2867701260194667834f1cfe0df44118135082a15045c4809d26ba293204ec6fb0cee116409b8517012f095c0ac40938bce3a9433c8caf074a19dc0378aa9199e064c207801080af1a242c480568007000cad3408d80060542044c0030239021e0018498810b000c185407f8006251203ac00306a501be00188ac80db000c398406b80061fb2034c0031109019e001843680bf000c8874057800644ea02ac00328390146001918a808f000c9b740458006092201cc0030e2500de00186c08027000c2aa95b9005e004c137858d0a361afc35d9045006e00e41448255197612dc08a95812326462406c90ef0066548c15b40399402050c48b805519a100de00985552b7200bc01b8701136600cc31c865d06f2015c01e818e806f1554adc858d153e12fa009c5552b7200bc01b90450d1215542c68e2102f248b40094037800615542c686891bda2b8c28d86bf0d760a2465d84b480634d74057402f9c5e02fa016c13522ba44ac0b5402580061cb488740178a564222008c0e7005e3314008802d004a0eb43438e87057a005c0238449028a01aa017ccc5005a004401e80170406223c43c886102be330465e86792a66214c2e98e05189100b65bb95f3198a1b146308203111e21c43e6815f002206ac01680af16c22ed487d809a805b2c34008802d04ba033a016c003198a3304101888f10f21f34008835523de1abc5da83a70425008603680e2802300846629361002100ae20a8134804328fc0108c7904122dda010c0110056080c447802100ce095c01689a3169a19fc65a402d839e51e2010c011004215444c28ae2804300bc015834d005a179c0088551004207e2017cbb50056080c4478b770f9a07148f7402b96ee28fc0088cbd005600bcb8480a8805f00ac008806704d609a44c28b48805700ac03382570406223c44887cd06aa1aac3628b0d01a63122015c0110db206b472482a280432b8c018802114020d44158820d1c160742008c011005632dc5eb8b770e2a) (ReplayFast.packedGroup 6 0x499c49b4039833a015415e8039016e0364066802701fe4aacabd80a701ce003c03780ab155e51f202ac0270072029405b819d01621bc403381cd22f900e601380a501b2003c061819d0046029c054819d014a030c0138da1033a07340334027810a00e4058867d0df619dc05280e300ce01ec05580b7004e029c073805501b20674086931f012e02d202ac0b10cfa2964033402780f600e405580e3014a009c0ce4039816219f4033807b016e02bc0538011014a1c94048819c8063003c2c4872500aa01d43428056804f03fcb3640198102019a007c0110032169c0ce800f022a021437a86cb113e45c40688159091202c200cc0e301a200442bb819d0d96003c37a8085225a0064033819d0102003a00cc0ab00221c94007819d01a200640ab80b10232122401387d70fa21f2c43e91710cda264c73540278156006401c80d0803302ac00884f901a215dc007819d0d96021405b8197255604342a88587233a164c03e400f801e029c0688935004e02140188019074e02c40088049033a15dc37886cb15160974452916706aa43f442586b10686550a018c0270672019c0ce8049016e1b2c12e8807006202ec6ad4027926a03ba007c0a714b2003c066819d010a009c0468aa9032655ec05b80eb0379009e03880b1001e067406686cb0de20214452884b01a2009c008848902b1009e098800f019a0e94008802709121a1c08c9485054a161c2a88e5b0bf61afc445407180220674365800f01621bc4042807700fe122403880d480ff003c04280cd074a2aa4043959e80ef003c046404586fa011471c837d2132051c843404586fa011471a81411c6101161be813900ee420a01bc037028a054471a4037829638e200fc237028e38ca005c00b074a1c8c09d8aa92b3e0f4438e871b01121864640400b80160e94acf800f07a22aa41a593a70f4d002e1d2959f05be0ac4152800f07a22aa4b7e834b003e002c2f18035011217f49dc81a90c4208041bb400b81621bc40668257146e046407485d3055a38a4345800b06ce1c8497d891c803f2aa400f812d006e0112039c25701e901c606b8137018d019698a889a80b7420c71a814f211100e6008849d070a0344058807b014a04c42c086c92be6227c0688489044e162c8b881b32c06164c0c981db0e0a505a018c099067203bc68888068047003c805401ba322016a00cc067001f0e9c00c811901625684038819300220a94018800f0e06163ca85859300e5003e1d38065006201c415882a52b4200440c996fd0162006408c803901261a2c9dc859300e6003c05681c90035003e00c811901620e9cad08193002201c4152803100ca00e4049868b2772164c03982b12dfa003c01180c480cb00c41d395a10022064c1e88019023202c42e9870100ca542a007c3a72dfa0f4403882b1119600c415295a10022064c1a581a10162006408c807f0072024c34593b90b2601cc2d284dd001e014cadc820a801f0d2c08e83a72b4200c403882a50072024c34593b90022006408c80b10326164c039814d001d01ce33c807280630e9c037803080e701cc08d80d681271c9400c8119016219e42e986c70022033c6f740658e36164c345884901a1006600880b100ca4d741d3868700fe033c0ce807b074e01fc00c4065a6ba034200cc4890de2218c0ac400b8c720d9c052800b00320cf40844019823202dc9b195f301d245f42f68018801702949b18119015602fc071800b021a02d2010cda1014d002e2169195023200cc31c8021014e002c03280f0801757cc5b080a526c6093c09b800b016d00860198b61014a4d8c37a834501b2027407496cb1b42024c05b400b80662d840529363023202e4053834501b2027402f80b30042002c12b87d31b4220bc2f58df30021027637a81190d8e03ec0688da10e721064131882b28aa027205cc3ad023256840c9801126ba02e202bc14900ae18e40838119001203dc0af4149823203ec0248107001205240ce415f8ba2019c636819c82bb06443aa4009839e0024991810c801304c4b1c8431075608b42c5872d00120f94300400987ea00e408582e70011056e05392ab0339056605590e501c5052e0a59098819f15cc2bb80ce826b109409a4155884e04d20a9c4230269054622a8134829f114409a414b88ae04d20a3c4630269051622e81348287103409a414188c204d209ec417026904e62348134825f10a409a41258a7604d2090c65703bd01d61418074823f1bcc5374061964e04d2006c06100190476b818228806f177401b411b8aee3a7a06ac0d5019e031c13d8aa8819b00442bc80b6800b001410780cc800b083c09a8647000a53ea051c1a7061e49544d8409b81360a9c05140bf8bce09449b14005800a02fa05cc005017104660028cd8822b0014625410d800a2b2a083c00519b904160028b2e8207001499e40ff800a526207dc0050a0d03de0028c8c81e3001471640ef800a3ad2075c0051cf503a60028ea481cf001489340e5800a26ba071c005196503660028be481af001461940d5800a2f32068c00518c5033e0028c54819b00144e440c7800a286a05bc005149d02c60028cde8157001466940a7800a2f12051c00514f902760028ab2813700145304085800a590a03dc00503fd019e0028b2480b71a14b0e404f81960a1201bc34b006d011e8b2928502b9))) (q (ReplayFast.packedGroup 6 0xbf4010800d02a604d40e34021800e05c47ab81811f8205ec78791651d9a005c0298239097100360f6815500190076005800100c6005c003803504de420c21f82bd211204041fc817102f645940c080531eae3c3c7668fc104e6045c025930b0472057200dcf5702da3f02005c0170016000c06580450c460402005c0cb273a03b400540178006004400b80f30092006c82c8c1f088a422400f81d9006e0074000401f80220ce415e9165003e3b3200ec0030022005c079801b20b20ce43438df68037000c008801b0092005c0799007053a0a3c14d80212132000471a80291bc6007200dc049200e2dbc12e8b05003600860018049002e03cc8038323051e0a6c0008e35274e594200dc0110006005c003900700922dbc12e8b050d0e156c64f80f3195a2f4c299905914a2307c3f28a35088a426c1d690890c221784069401780920044803801b002e38d414d9112802f000c00880070ab6155c0b8817b22ca06047ab8f0f1f82045c05e802103ee008c01d8025044644ac00b9096804b420c766909112f601e40918b508037401c00382bd004e41640158ecd004a006c71a402585360092015d165009a38d2013c011004e3b348b2810b009207648fe8000804f0af4803801f1c6a009414f81d92132000432f862300b5009600180070aae008c24e8b68803f001c00dc17102f606047ab8f0f261a3f02003c0030022007cade911b0e021c1400d9165004a0bd40018011003e56f400d911b0e021c1401290072c9a425419c81a7000e4162012c04704dd006e00d9094803f425400f801b803638d200fc01f004e00040158025200d00ae00f844501b61592013c0031bc64c02012d1651d9a0094087823b20b1009600f892b0105007e84490950382420a00dc12b21050066001872318d6048438c871b087a4a62009c55700050046001837f0032009c0128013099e006c00f8afd174e0d1402495b10f9645c400880132cbe31ba00fc0030036009c8ab863700264d845b084cf0dd614cc09b93d7003e1abc3588343068a144c8c28127105a1a2c13c80a110da18545df401f8006006c01381370dd614cc1ab87d3105e52340084019804a006400f80150055006600180270026133c00d86eb0a66264406e80df01c225744a4891b002200641a28072805700ac00180130036009c09b895d027d00ae00183a9004e133c8ab842d0dd614cc395802b0c520fbc1e581131f8205ec9ac8f9d036a3b3404788d301f2016a015c0030dd605dc7874027800600948ab86370026133c216801b0dd614cc01389f7144e0d1427a801f005629247488a4b00921b5c097802d13ba56c43e58833019214b2016c003085a231c09f402b8006004c51388c726c22d8400d86eb0a6600aca2a882d10ca511409f89dc804f10b451a4025800610b4012936114890096001801b26c2004c2678bb718fe2d843758533026e593c3e9882f0a2613d464f4023891e420a010d16520f1006e00181950036008c010816116a9008e001837f2646006c5bf93ef2105006e216801b003f0654001401b8036007c5c18817000500860098b62803f004c5b1801b17061a1401080030dd60dfc749853316de23f44f58b870dae04bc9e881fd0b261c445f08969003d0086061800326c20dfc8ab863716fe4f442c980210d164612010c0030dd614cc5b78b87025e184a00dc003032a000c1bf801b2646004c5b086eb0a662dbc5b184f50056332c5c4401b800618dca044013a662000a007c0151629002e22281008013000cb4686e8800f04946154005a6c2000e00480030026003a001c00500061a1c004800f0b1a04444b4802c8007003c00480050d0a004c2c6800301de25a419c8060800b038c003801b0162003c02f8725075a001400480130b1a04643638679002202ac0928573023e04c40ad400781d2046400280cd033a0714010400581c6003c00d86890012163400180af00263194011819d016203a400381190d8e0334378887110ae37b4055812500162ea41b3866501b20094571908d000a060c7ee402580060334004800f002604641b380d9206e001411b85b6800f000c08c86c7019a1bc439c9167110e219444f886b0ba6003c0048013020e001c72e808b29f6050c09e80d90156038c05b9255025e1b5c09980fd0c2d006e01980038012000c00787270b1a01b400d8025201600c41e08ad32b8e03041c9401b8b1a01b40d180651136283400d970900d6146401740258e4e003c004858d00da09dc058801304de00fc1b386651ffa026c058800f00121634036803f0232004c1b3872704ee09bc3328ffd020a3774053401d825e4222001c01d0012003c3938685007a163400981bb0d76000ca74401d801218e4007858d00da00fc0ce81070232174400780090b1a01b407b85f310d21f548f78935014d00661d486891aa6234c5ac400981ca00e400483a303f900260ce80a7014a002405b86f5004e1a72004c027014a1b2400780a700122d849ae86f5033a1bf43ea80188013003c0128039033a0294342801d014e030c07180090fae1f4c41784f5013e144a012c00f033a162401c872d014a046401280b700aa029c03481030162545462e802a80ab009406680e30232067427a80090fae1f4c4178c5d00561452012c119033a1cb400480250756402c11680670206029c05882a705a2) (q (ReplayFast.packedGroup 4 0x48b28021001e000c49e8031001207dc01682ed00b25624461802b002200a2004c3d1003e004c002802d0011003e00f8171002e0f441ec801b000a003c0c691650042005400e802322864bb2011c01f0026001400581290c0609dc0174015803e05c40c6800f002e0f5c0118373069a005406d8698802b45941e880050aca0052011d36b0d31005e00f801b002e31ac012810102e2008c0fd80511ef9009600f801b002e31ac310837502e20402004c2ed0011008601080250626008a018c01f006a013a017c685001100b6a3a837306320dd2015cf531e1a3b1c9868fbe805308dc8024015803e004c006860302524bd4342961500130004004805915e9003e32f801a8013005400780290012012419390528053058400a8c7e8023004405140038dd2000a013ce93000500960088e3a80472634001402180225a5200fd22d00050076ac680028037455c0014017a586000a006c55d0005002e3918002801300445ed400786fa000a000c0032cde00040069088800300440058001002e002406d84c109ba159484b8e3521060104003805d183e4162003c00703ea07ac00d400d802e002406d85650842016a004c01d0012111402d800700160074004844521120004031817102f645940c0801f1eae3c3c766836b1f82416408b804303ce) (ReplayFast.packedGroup 1 0x3801f001a00040478095120a25ec4a440018002009c00d800500310006080801707a20ec400f8013000a002c0b8817b0302)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36404 : (runProg 6 (evenMask 217) (s36404,get4 s36404 0) p36404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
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
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h76 h84 h90 h91 h98 h104 h107 h109 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,Z7518,(R u1 Z3 1)⟩,⟨(R u71 Z742 71),(R Z4994 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1674 1),(R (R Z5672 u107 107) u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2610 u98 98),Z6795,(R Z2610 u98 98),(R Z2610 u98 98)⟩⟩,⟨⟨(R u76 Z185 76),Z3824,(R (R Z7742 u28 28) u98 98),(R u76 Z185 76)⟩,⟨(R Z941 u27 27),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5772,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u62 Z2790 62),Z6898,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4308 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R Z5278 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z6029,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3201 126),Z7107,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R Z4637 u56 56) u109 109) u120 120),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1447,(R Z5401 u90 90),Z1447,Z1447⟩,⟨(R u62 Z2365 62),Z6442,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3430,(R Z7283 u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3692,(R (R Z7589 u28 28) u98 98),(R u65 Z22 65)⟩,⟨(R u76 Z791 76),Z5014,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1765,(R (R Z5699 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2646,Z6822,Z2646,Z2646⟩⟩,⟨⟨Z271,Z3874,(R Z7766 u28 28),Z271⟩,⟨Z989,(R Z5151 u84 84),Z989,Z989⟩,⟨Z1927,(R Z5800 u107 107),Z1927,Z1927⟩,⟨(R u57 Z2939 57),(R Z6941 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4439 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2187 u98 98),Z6122,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7158 u104 104),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z628,Z4702,Z628,Z628⟩,⟨(R Z1499 u125 125),(R (R Z5539 u56 56) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2435 127),(R Z6555 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3498,Z7367,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3732,Z7639,(R u1 Z39 1)⟩,⟨(R u1 Z823 1),(R Z5034 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,(R Z5723 u107 107),Z1814,Z1814⟩,⟨Z2675,(R Z6856 u98 98),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z304 7),Z4095,(R Z7812 u98 98),(R u7 Z304 7)⟩,⟨Z1079,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1079,Z1079⟩,⟨Z1977,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z1977,Z1977⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6988,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4524 u109 109),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5356 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2253,Z6222,Z2253,Z2253⟩,⟨Z3328,(R Z7217 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z677 u30 30),(R Z4914 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u127 Z1583 127),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2490,Z6646,Z2490,Z2490⟩,⟨Z3545,(R (R Z7448 u28 28) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3776,Z7698,(R u7 (R u1 Z99 1) 7)⟩,⟨Z878,(R Z5071 u84 84),Z878,Z878⟩,⟨Z1830,(R Z5748 u117 117),Z1830,Z1830⟩,⟨(R Z2716 u84 84),Z6879,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4244 u56 56) u120 120),Z7849,(R u71 Z326 71)⟩,⟨Z1112,(R Z5243 u117 117),Z1112,Z1112⟩,⟨(R u71 Z2023 71),Z5875,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7027 u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z573 76),Z4584,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u91 Z1372 91),(R (R Z5378 u90 90) u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2304,(R Z6370 u98 98),Z2304,Z2304⟩,⟨Z3382,Z7261,Z3382,Z3382⟩⟩,⟨⟨Z704,(R Z4941 u90 90),Z704,Z704⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5647 u56 56) u117 117) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z6726 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3596,(R Z7479 u104 104),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R Z7529 u28 28),(R u1 Z7 1)⟩,⟨(R u71 Z749 71),(R (R Z4999 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,Z6802,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3835,(R (R Z7749 u28 28) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z958 91),(R Z5132 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1879,(R (R Z5780 u56 56) u120 120),Z1879,Z1879⟩,⟨(R u126 Z2818 126),Z6906,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4382,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R Z5285 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2147,Z6042,Z2147,Z2147⟩,⟨(R u126 Z3205 126),Z7121,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4662 u56 56) u120 120),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1470 u30 30),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2388 126),(R Z6494 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3449,Z7289,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,(R Z7593 u28 28),(R u65 Z27 65)⟩,⟨Z798,Z5019,Z798,Z798⟩,⟨Z1773,(R Z5709 u109 109),Z1773,Z1773⟩,⟨Z2655,Z6832,Z2655,Z2655⟩⟩,⟨⟨Z288,Z3878,Z7778,Z288⟩,⟨Z1044,(R (R (R Z5157 u84 84) u107 107) u109 109),Z1044,Z1044⟩,⟨Z1931,(R Z5805 u107 107),Z1931,Z1931⟩,⟨(R u57 Z2943 57),Z6957,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4469,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1196,(R (R Z5331 u90 90) u107 107),Z1196,Z1196⟩,⟨Z2198,(R Z6138 u98 98),Z2198,Z2198⟩,⟨(R u126 Z3302 126),Z7170,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4714 u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u126 Z1541 126),(R Z5553 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2459,Z6586,Z2459,Z2459⟩,⟨Z3505,Z7409,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,(R Z7668 u104 104),(R u1 Z43 1)⟩,⟨(R u65 Z847 65),(R (R Z5044 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,(R (R (R Z5729 u56 56) u109 109) u120 120),Z1818,Z1818⟩,⟨Z2686,(R Z6860 u98 98),Z2686,Z2686⟩⟩,⟨⟨(R u7 Z309 7),Z4116,(R Z7823 u104 104),(R u7 Z309 7)⟩,⟨Z1089,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1089,Z1089⟩,⟨(R u7 Z1987 7),(R (R Z5840 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6994 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4544 u56 56) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1245 57),(R Z5363 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2264 u12 12),Z6294,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3351,(R Z7240 u98 98),Z3351,Z3351⟩⟩,⟨⟨Z683,(R Z4919 u84 84),Z683,Z683⟩,⟨(R u127 Z1588 127),(R (R Z5595 u56 56) u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2504 u104 104),(R Z6678 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3551,Z7454,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3783,(R (R Z7707 u98 98) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,(R (R (R Z5080 u84 84) u90 90) u109 109),Z897,Z897⟩,⟨Z1834,(R Z5755 u107 107),Z1834,Z1834⟩,⟨Z2729,Z6886,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z330 71),(R Z4274 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1119,Z5256,Z1119,Z1119⟩,⟨Z2052,Z5974,Z2052,Z2052⟩,⟨(R Z3119 u123 123),Z7034,(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4596 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u91 Z1379 91),(R (R Z5383 u90 90) u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2318,Z6386,Z2318,Z2318⟩,⟨Z3388,(R Z7266 u98 98),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z713 7),(R Z4946 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1649,(R Z5655 u109 109),Z1649,Z1649⟩,⟨Z2570,Z6751,Z2570,Z2570⟩,⟨Z3611,Z7484,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3661,(R Z7559 u104 104),(R u1 Z14 1)⟩,⟨(R Z779 u12 12),(R Z5004 u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1723,(R (R (R Z5684 u56 56) u109 109) u120 120),Z1723,Z1723⟩,⟨Z2632,(R Z6808 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3860,(R (R Z7754 u28 28) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z973,(R (R Z5140 u84 84) u109 109),Z973,Z973⟩,⟨Z1898,(R (R Z5789 u107 107) u109 109),Z1898,Z1898⟩,⟨(R Z2848 u56 56),(R Z6912 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z368 71),Z4399,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),Z5292,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2157,Z6059,Z2157,Z2157⟩,⟨(R u126 Z3209 126),(R Z7135 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z598 76),Z4666,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1476,Z5511,Z1476,Z1476⟩,⟨(R u126 Z2394 126),(R Z6514 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3456,Z7300,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,(R Z7605 u98 98),(R u65 Z31 65)⟩,⟨(R u76 Z802 76),(R Z5024 u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1789,(R (R Z5714 u56 56) u120 120),Z1789,Z1789⟩,⟨(R Z2663 u123 123),(R (R Z6840 u28 28) u98 98),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z292,Z3923,(R (R Z7798 u98 98) u104 104),Z292⟩,⟨Z1054,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1054,Z1054⟩,⟨Z1959,(R (R Z5812 u107 107) u117 117),Z1959,Z1959⟩,⟨(R u57 Z2947 57),Z6976,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,(R Z4483 u109 109),Z440,Z440⟩,⟨(R Z1207 u56 56),(R (R Z5343 u90 90) u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2213,Z6162,Z2213,Z2213⟩,⟨Z3318,Z7186,Z3318,Z3318⟩⟩,⟨⟨Z652,(R Z4904 u84 84),Z652,Z652⟩,⟨Z1553,(R Z5559 u109 109),Z1553,Z1553⟩,⟨Z2472,(R (R Z6610 u98 98) u104 104),Z2472,Z2472⟩,⟨Z3519,Z7428,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7684,(R u65 Z63 65)⟩,⟨(R u65 Z854 65),(R Z5059 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,(R Z5734 u117 117),Z1822,Z1822⟩,⟨(R Z2691 u56 56),Z6865,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4177 u56 56) u84 84) u120 120),Z7828,(R u7 Z317 7)⟩,⟨(R Z1098 u30 30),(R Z5201 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1995 7),(R Z5848 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6999 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z493,(R Z4559 u109 109),Z493,Z493⟩,⟨(R u121 Z1279 121),(R Z5367 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2281 76),Z6334,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3357,Z7247,Z3357,Z3357⟩⟩,⟨⟨Z689,Z4927,Z689,Z689⟩,⟨(R u127 (R u91 Z1592 91) 127),(R Z5618 u107 107),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨(R u57 Z2509 57),Z6694,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,(R Z7464 u98 98),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z160,Z3795,Z7717,Z160⟩,⟨(R Z913 u84 84),(R Z5102 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1838,(R Z5759 u107 107),Z1838,Z1838⟩,⟨Z2743,Z6890,Z2743,Z2743⟩⟩,⟨⟨Z334,(R (R Z4280 u90 90) u107 107),Z334,Z334⟩,⟨Z1125,Z5262,Z1125,Z1125⟩,⟨(R Z2056 u56 56),(R Z5990 u28 28),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7072 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5388 u90 90) u107 107),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2348,Z6406,Z2348,Z2348⟩,⟨Z3415,(R Z7271 u98 98),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z720 7),(R Z4971 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1656,Z5661,Z1656,Z1656⟩,⟨Z2581,(R Z6771 u98 98),Z2581,Z2581⟩,⟨Z3616,(R Z7491 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,Z7581,(R u1 Z18 1)⟩,⟨(R Z784 u12 12),(R (R Z5009 u56 56) u120 120),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1729,Z5691,Z1729,Z1729⟩,⟨Z2640,Z6814,Z2640,Z2640⟩⟩,⟨⟨Z267,Z3864,(R (R Z7761 u28 28) u104 104),Z267⟩,⟨Z980,(R (R (R Z5145 u56 56) u84 84) u120 120),Z980,Z980⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5796 u107 107),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6922 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4411 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),(R Z5299 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2166,Z6094,Z2166,Z2166⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7151 u98 98),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z615,(R (R Z4684 u56 56) u120 120),Z615,Z615⟩,⟨(R Z1495 u125 125),(R Z5533 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2408,(R (R Z6538 u28 28) u98 98),Z2408,Z2408⟩,⟨Z3471,Z7337,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z35,Z3722,(R Z7633 u28 28),Z35⟩,⟨Z811,(R Z5029 u109 109),Z811,Z811⟩,⟨Z1794,(R Z5719 u107 107),Z1794,Z1794⟩,⟨Z2668,(R Z6846 u28 28),Z2668,Z2668⟩⟩,⟨⟨Z296,Z4068,(R Z7802 u98 98),Z296⟩,⟨(R Z1074 u117 117),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5821 u109 109),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u121 Z2953 121),Z6983,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z460,(R (R Z4502 u56 56) u120 120),Z460,Z460⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5352 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2245,Z6198,Z2245,Z2245⟩,⟨Z3323,(R Z7197 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z663,(R Z4910 u84 84),Z663,Z663⟩,⟨(R Z1577 u63 63),(R Z5573 u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2481,(R Z6626 u98 98),Z2481,Z2481⟩,⟨Z3530,Z7437,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R (R Z7692 u28 28) u104 104),(R u65 Z69 65)⟩,⟨Z866,(R Z5066 u84 84),Z866,Z866⟩,⟨Z1826,(R (R Z5740 u56 56) u120 120),Z1826,Z1826⟩,⟨Z2706,(R Z6874 u104 104),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z321 71),Z4208,(R Z7844 u104 104),(R u71 Z321 71)⟩,⟨Z1105,Z5222,Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R (R Z5860 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,(R Z7015 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4578 u56 56) u120 120),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R Z1312 u28 28),(R (R Z5373 u90 90) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u76 Z2286 76),Z6358,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3375,(R Z7253 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z700,Z4932,Z700,Z700⟩,⟨(R u127 (R u91 Z1598 91) 127),(R Z5630 u109 109),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨(R u57 Z2521 57),Z6710,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3591,Z7470,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3803,(R Z7737 u28 28),(R Z165 u12 12)⟩,⟨Z917,(R (R Z5111 u84 84) u117 117),Z917,Z917⟩,⟨Z1854,(R (R (R Z5765 u56 56) u109 109) u120 120),Z1854,Z1854⟩,⟨(R u62 Z2777 62),Z6894,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1129,(R Z5269 u109 109),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z6010 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3182 62),Z7081,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4623 u109 109),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R (R Z5395 u90 90) u109 109),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R u62 Z2358 62),(R Z6418 u98 98),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3424,Z7277,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z733 71),Z4979,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),Z5666,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2586,Z6786,Z2586,Z2586⟩,⟨Z3632,Z7500,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,Z7520,(R u1 Z4 1)⟩,⟨(R u71 Z745 71),Z4995,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z5673 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2611 u98 98),(R Z6796 u28 28),(R Z2611 u98 98),(R Z2611 u98 98)⟩⟩,⟨⟨(R Z190 u84 84),Z3825,(R (R (R Z7743 u28 28) u98 98) u104 104),(R Z190 u84 84)⟩,⟨(R Z942 u27 27),(R Z5125 u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1868 u98 98),(R Z5775 u117 117),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u62 Z2792 62),Z6899,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4375,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),(R Z5279 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6030,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u126 Z3202 126),Z7117,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z591 76),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1461,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1461,Z1461⟩,⟨(R u62 Z2367 62),Z6446,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3441,(R Z7284 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3694,(R Z7590 u28 28),(R u65 Z23 65)⟩,⟨(R u76 Z795 76),Z5015,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1766,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1766,Z1766⟩,⟨Z2649,(R Z6824 u104 104),Z2649,Z2649⟩⟩,⟨⟨Z272,Z3875,(R Z7768 u28 28),Z272⟩,⟨(R Z996 u28 28),(R (R Z5153 u84 84) u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1928,(R Z5802 u107 107),Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z6943,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4458 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,(R Z5308 u117 117),Z1182,Z1182⟩,⟨(R Z2188 u98 98),Z6126,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7163 u104 104),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z631,(R (R (R Z4710 u56 56) u117 117) u120 120),Z631,Z631⟩,⟨(R u126 Z1530 126),(R Z5543 u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 Z2437 127),(R Z6562 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3500,(R Z7370 u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z7641,(R u1 Z40 1)⟩,⟨(R u65 Z840 65),Z5036,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1815 u107 107),(R Z5725 u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2680,(R Z6857 u98 98),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4110 u56 56) u120 120),(R Z7813 u98 98),(R u7 Z305 7)⟩,⟨Z1082,(R Z5181 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R (R Z5833 u109 109) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2965,Z6990,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z470 76),Z4528,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1235,(R Z5357 u90 90),Z1235,Z1235⟩,⟨Z2254,Z6226,Z2254,Z2254⟩,⟨Z3333,Z7227,Z3333,Z3333⟩⟩,⟨⟨(R Z678 u30 30),(R Z4915 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u91 Z1584 91),(R Z5582 u117 117),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2501 u104 104),Z6650,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3546,(R Z7449 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3778,(R Z7700 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z879,(R (R Z5075 u84 84) u90 90),Z879,Z879⟩,⟨Z1831,(R (R Z5750 u56 56) u120 120),Z1831,Z1831⟩,⟨(R (R Z2717 u84 84) u120 120),Z6883,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4259 u90 90),Z7851,(R u71 Z327 71)⟩,⟨Z1114,(R Z5250 u109 109),Z1114,Z1114⟩,⟨Z2035,Z5954,Z2035,Z2035⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7028 u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4591 u107 107) u109 109),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u91 Z1373 91),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2310,Z6374,Z2310,Z2310⟩,⟨Z3384,Z7262,Z3384,Z3384⟩⟩,⟨⟨Z705,(R Z4942 u90 90),Z705,Z705⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5648 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6740 u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3606,(R Z7480 u104 104),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3649,Z7535,(R u1 Z9 1)⟩,⟨(R u71 Z751 71),Z5000,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z5678 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z6804,Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,(R Z7750 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z961 91),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1893,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1893,Z1893⟩,⟨Z2825,(R Z6909 u98 98),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),Z4383,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2149,Z6046,Z2149,Z2149⟩,⟨(R u126 Z3206 126),Z7127,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4663 u56 56) u120 120),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1471 u30 30),(R (R Z5413 u90 90) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2390 126),Z6498,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3451,Z7290,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,(R Z7594 u28 28),(R u65 Z28 65)⟩,⟨Z799,(R (R Z5021 u107 107) u109 109),Z799,Z799⟩,⟨Z1782,Z5710,Z1782,Z1782⟩,⟨Z2658,(R Z6834 u104 104),Z2658,Z2658⟩⟩,⟨⟨Z289,Z3879,Z7792,Z289⟩,⟨Z1046,(R (R Z5158 u84 84) u107 107),Z1046,Z1046⟩,⟨Z1937,(R (R Z5807 u107 107) u117 117),Z1937,Z1937⟩,⟨(R u57 Z2944 57),(R Z6961 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4472,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1199,(R (R Z5336 u90 90) u117 117),Z1199,Z1199⟩,⟨Z2207,Z6142,Z2207,Z2207⟩,⟨(R u126 Z3303 126),Z7179,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4722 u56 56) u120 120),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u126 Z1542 126),(R Z5554 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2461,Z6594,Z2461,Z2461⟩,⟨Z3506,(R Z7413 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,Z7672,(R u1 Z44 1)⟩,⟨(R u65 Z849 65),(R (R Z5048 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,(R Z5730 u109 109),Z1819,Z1819⟩,⟨(R Z2687 u56 56),(R Z6861 u98 98),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4154 u84 84) u107 107),(R Z7824 u104 104),(R u7 Z314 7)⟩,⟨Z1092,(R Z5195 u90 90),Z1092,Z1092⟩,⟨(R u7 Z1990 7),Z5841,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z481 76),Z4546,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5364 u90 90) u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2268 u12 12),(R Z6310 u28 28),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3352,Z7241,Z3352,Z3352⟩⟩,⟨⟨Z685,(R Z4921 u90 90),Z685,Z685⟩,⟨(R u127 Z1589 127),(R (R Z5605 u56 56) u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2505 u104 104),(R Z6682 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3563,(R Z7456 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3784,(R Z7708 u98 98),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,(R (R Z5081 u84 84) u90 90),Z909,Z909⟩,⟨Z1835,(R Z5756 u107 107),Z1835,Z1835⟩,⟨Z2735,Z6887,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),(R Z4275 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1121,Z5258,Z1121,Z1121⟩,⟨(R Z2053 u56 56),Z5978,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3120 u123 123),Z7042,(R Z3120 u123 123),(R Z3120 u123 123)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4599 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u91 Z1381 91),(R (R Z5384 u90 90) u107 107),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2319,Z6394,Z2319,Z2319⟩,⟨Z3390,(R (R Z7267 u98 98) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1653,Z5656,Z1653,Z1653⟩,⟨Z2572,(R Z6756 u98 98),Z2572,Z2572⟩,⟨Z3613,Z7485,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,Z7566,(R u1 Z15 1)⟩,⟨(R Z780 u12 12),Z5005,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1724,(R Z5685 u109 109),Z1724,Z1724⟩,⟨Z2634,(R Z6810 u98 98),Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,(R Z7757 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z974,(R Z5141 u84 84),Z974,Z974⟩,⟨(R Z1919 u109 109),(R (R Z5790 u107 107) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6915,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4407 u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1163 71),(R Z5294 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2159,(R Z6062 u28 28),Z2159,Z2159⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7145 u98 98),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z599,Z4667,Z599,Z599⟩,⟨Z1484,(R Z5512 u107 107),Z1484,Z1484⟩,⟨Z2401,Z6518,Z2401,Z2401⟩,⟨Z3458,(R Z7302 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R (R Z7607 u98 98) u104 104),(R u65 Z32 65)⟩,⟨(R u76 Z803 76),(R (R Z5025 u107 107) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1790,Z5715,Z1790,Z1790⟩,⟨(R Z2664 u123 123),(R Z6841 u28 28),(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨Z293,(R (R Z3963 u56 56) u120 120),(R Z7799 u98 98),Z293⟩,⟨Z1070,(R (R Z5163 u84 84) u107 107),Z1070,Z1070⟩,⟨Z1960,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1960,Z1960⟩,⟨(R u57 Z2948 57),Z6980,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z446,(R Z4484 u109 109),Z446,Z446⟩,⟨Z1210,(R Z5346 u90 90),Z1210,Z1210⟩,⟨Z2242,Z6178,Z2242,Z2242⟩,⟨Z3319,Z7191,Z3319,Z3319⟩⟩,⟨⟨Z653,(R (R Z4905 u84 84) u90 90),Z653,Z653⟩,⟨Z1555,(R (R Z5562 u109 109) u117 117),Z1555,Z1555⟩,⟨(R Z2475 u64 64),(R Z6614 u98 98),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3521,Z7433,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,(R (R Z7689 u28 28) u98 98),(R u65 Z64 65)⟩,⟨(R u65 Z856 65),(R Z5060 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1823,(R (R Z5735 u56 56) u120 120),Z1823,Z1823⟩,⟨Z2694,Z6866,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7829,(R u71 Z318 71)⟩,⟨(R Z1101 u30 30),(R (R Z5204 u90 90) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1996 7),(R (R Z5850 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z7003,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4562,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u121 Z1280 121),(R (R Z5369 u90 90) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2282,Z6338,Z2282,Z2282⟩,⟨Z3359,(R (R Z7249 u28 28) u98 98),Z3359,Z3359⟩⟩,⟨⟨Z692,(R Z4928 u107 107),Z692,Z692⟩,⟨(R u127 Z1594 127),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2512 57),Z6695,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,(R Z7465 u98 98),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3799,Z7728,(R Z162 u12 12)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5106 u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1839,(R Z5761 u109 109),Z1839,Z1839⟩,⟨Z2744,(R Z6891 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4283 u90 90) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1126,(R Z5264 u117 117),Z1126,Z1126⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7074 u98 98),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5390 u90 90) u109 109),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u62 Z2351 62),(R Z6409 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3417,Z7272,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z722 7),Z4972,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1657,(R Z5663 u107 107),Z1657,Z1657⟩,⟨Z2582,Z6772,Z2582,Z2582⟩,⟨Z3618,Z7494,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,Z7584,(R u65 Z19 65)⟩,⟨(R u76 Z785 76),Z5010,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1734,Z5693,Z1734,Z1734⟩,⟨Z2642,Z6816,Z2642,Z2642⟩⟩,⟨⟨Z268,Z3866,(R (R Z7762 u28 28) u104 104),Z268⟩,⟨Z982,(R (R Z5148 u84 84) u107 107),Z982,Z982⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5797 u107 107),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2935 57),Z6935,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4412 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R (R Z5300 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2183 u98 98),Z6098,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z7153 u104 104),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z620,(R (R Z4698 u56 56) u120 120),Z620,Z620⟩,⟨(R Z1496 u125 125),(R Z5534 u109 109),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2414,(R Z6542 u28 28),Z2414,Z2414⟩,⟨Z3472,Z7346,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,Z7634,(R u1 Z36 1)⟩,⟨(R u1 Z814 1),(R Z5030 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,(R Z5720 u107 107),Z1797,Z1797⟩,⟨Z2669,(R Z6848 u98 98),Z2669,Z2669⟩⟩,⟨⟨Z298,Z4076,(R (R Z7808 u98 98) u104 104),Z298⟩,⟨(R Z1075 u117 117),(R Z5172 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1974 u104 104),(R (R Z5824 u109 109) u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2961 121),(R Z6984 u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4503 u56 56) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5353 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2247,(R Z6202 u98 98),Z2247,Z2247⟩,⟨Z3324,Z7198,Z3324,Z3324⟩⟩,⟨⟨Z667,(R Z4911 u84 84),Z667,Z667⟩,⟨(R (R Z1578 u27 27) u63 63),(R (R Z5574 u56 56) u120 120),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨Z2484,(R Z6634 u104 104),Z2484,Z2484⟩,⟨Z3531,Z7440,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3762,(R Z7693 u28 28),(R Z87 u98 98)⟩,⟨Z869,(R Z5067 u84 84),Z869,Z869⟩,⟨Z1827,Z5741,Z1827,Z1827⟩,⟨(R Z2713 u120 120),(R Z6875 u104 104),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4240 u117 117),(R Z7845 u104 104),(R u71 Z322 71)⟩,⟨Z1107,(R Z5231 u117 117),Z1107,Z1107⟩,⟨(R u71 Z2019 71),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3079,(R Z7017 u104 104),Z3079,Z3079⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4579 u56 56) u120 120),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5374 u90 90) u109 109),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u76 Z2287 76),Z6359,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3376,(R Z7255 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z701,(R Z4933 u117 117),Z701,Z701⟩,⟨Z1606,(R (R Z5635 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u57 Z2522 57),Z6713,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3593,Z7471,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3805,(R Z7739 u28 28),(R Z166 u12 12)⟩,⟨Z924,(R (R (R Z5112 u56 56) u84 84) u120 120),Z924,Z924⟩,⟨Z1864,Z5768,Z1864,Z1864⟩,⟨(R u62 Z2780 62),Z6895,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R Z5273 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2100 57),Z6014,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 Z3191 62),Z7091,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4624 u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u91 Z1427 91),(R Z5397 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u62 Z2360 62),Z6422,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3425,(R Z7278 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z736 71),Z4991,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R Z5668 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2599,(R Z6788 u104 104),Z2599,Z2599⟩,⟨Z3633,(R Z7502 u28 28),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R Z7524 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),Z4996,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z5674 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2612 u98 98),(R Z6798 u98 98),(R Z2612 u98 98),(R Z2612 u98 98)⟩⟩,⟨⟨Z194,Z3830,(R (R Z7744 u28 28) u98 98),Z194⟩,⟨(R Z943 u27 27),(R Z5127 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1870 u98 98) u104 104),(R (R Z5776 u56 56) u120 120),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u126 Z2815 126),Z6900,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4376,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z6031,Z2136,Z2136⟩,⟨(R u126 Z3203 126),Z7119,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z4640 u56 56) u109 109) u120 120),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1464,(R Z5406 u90 90),Z1464,Z1464⟩,⟨(R u62 Z2368 62),Z6450,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3443,(R Z7285 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3696,(R Z7591 u28 28),(R u65 Z25 65)⟩,⟨(R u76 Z796 76),(R Z5017 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1767,(R Z5703 u117 117),Z1767,Z1767⟩,⟨Z2651,(R Z6829 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z286,Z3876,(R Z7769 u98 98),Z286⟩,⟨Z1023,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1023,Z1023⟩,⟨Z1929,(R (R Z5803 u107 107) u117 117),Z1929,Z1929⟩,⟨(R u57 Z2941 57),Z6945,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4459 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1187,(R (R Z5310 u56 56) u120 120),Z1187,Z1187⟩,⟨Z2194,(R Z6130 u28 28),Z2194,Z2194⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7166 u104 104),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z637,(R (R (R Z4711 u56 56) u117 117) u120 120),Z637,Z637⟩,⟨(R u126 Z1535 126),(R Z5547 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6570 u98 98),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3501,(R Z7378 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R Z7650 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z843 65),(R (R Z5039 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u107 107),(R Z5726 u109 109),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2681,(R (R Z6858 u98 98) u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4111 u56 56) u120 120),(R Z7815 u98 98),(R u7 Z306 7)⟩,⟨Z1083,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1083,Z1083⟩,⟨(R u7 Z1984 7),(R (R (R Z5835 u56 56) u109 109) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6991,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z473,(R Z4540 u117 117),Z473,Z473⟩,⟨(R u57 Z1242 57),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2256,Z6234,Z2256,Z2256⟩,⟨Z3337,Z7237,Z3337,Z3337⟩⟩,⟨⟨Z679,(R (R Z4917 u84 84) u117 117),Z679,Z679⟩,⟨(R u91 Z1585 91),(R (R Z5584 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2502 u104 104),Z6666,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3547,(R Z7451 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3780,Z7701,(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,(R (R Z5076 u84 84) u90 90),Z882,Z882⟩,⟨Z1832,(R (R Z5753 u107 107) u109 109),Z1832,Z1832⟩,⟨(R (R Z2718 u84 84) u120 120),Z6884,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4263 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1115,Z5251,Z1115,Z1115⟩,⟨Z2041,Z5962,Z2041,Z2041⟩,⟨Z3117,(R Z7030 u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z575 76),(R Z4594 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u91 Z1375 91),(R Z5380 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2313,Z6378,Z2313,Z2313⟩,⟨Z3385,Z7264,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4943 u90 90) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,(R (R Z5650 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u121 Z2548 121),Z6741,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,(R Z7481 u104 104),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R Z7547 u104 104),(R u1 Z12 1)⟩,⟨Z758,Z5002,Z758,Z758⟩,⟨Z1715,(R Z5681 u109 109),Z1715,Z1715⟩,⟨Z2623,Z6805,Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,(R Z7752 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z966 u84 84),(R Z5138 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,(R Z5784 u117 117),Z1894,Z1894⟩,⟨Z2837,Z6910,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z365 71),(R Z4387 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,Z6050,Z2151,Z2151⟩,⟨(R u126 Z3207 126),(R (R Z7129 u28 28) u98 98),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4664 u56 56) u120 120),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1472 u30 30),(R (R (R Z5415 u56 56) u90 90) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2391 126),(R Z6502 u98 98),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3452,(R Z7297 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,(R Z7595 u28 28),(R u65 Z29 65)⟩,⟨Z800,(R Z5022 u107 107),Z800,Z800⟩,⟨Z1787,Z5712,Z1787,Z1787⟩,⟨(R Z2660 u123 123),Z6835,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z290,Z3881,Z7793,Z290⟩,⟨Z1049,(R (R Z5160 u84 84) u107 107),Z1049,Z1049⟩,⟨Z1942,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1942,Z1942⟩,⟨(R u57 Z2945 57),Z6971,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4478 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1205 u56 56),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2210,Z6146,Z2210,Z2210⟩,⟨(R u126 Z3306 126),(R Z7183 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4723 u56 56) u120 120),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u126 Z1546 126),(R (R Z5555 u107 107) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2463,(R Z6602 u98 98),Z2463,Z2463⟩,⟨Z3512,(R Z7418 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R Z7673 u104 104),(R u1 Z45 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1820,Z5732,Z1820,Z1820⟩,⟨(R Z2689 u56 56),Z6863,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4172 u84 84),(R Z7825 u104 104),(R u7 Z315 7)⟩,⟨Z1095,(R Z5197 u90 90),Z1095,Z1095⟩,⟨(R u7 Z1992 7),(R (R Z5844 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6996 u28 28) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z484,(R Z4554 u107 107),Z484,Z484⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5365 u90 90) u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2279,Z6314,Z2279,Z2279⟩,⟨Z3353,(R Z7243 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z686,Z4923,Z686,Z686⟩,⟨(R u91 Z1590 91),Z5606,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2506 u104 104),(R Z6686 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3564,(R Z7461 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3789,(R Z7713 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1836,(R (R Z5757 u107 107) u117 117),Z1836,Z1836⟩,⟨Z2740,Z6888,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4278 u90 90) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1123,(R Z5260 u109 109),Z1123,Z1123⟩,⟨(R Z2054 u56 56),Z5982,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3121 u123 123),Z7051,(R Z3121 u123 123),(R Z3121 u123 123)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4600 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u91 Z1384 91),(R (R Z5385 u90 90) u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2320,Z6398,Z2320,Z2320⟩,⟨Z3412,(R Z7268 u98 98),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z716 7),(R Z4950 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1654,Z5657,Z1654,Z1654⟩,⟨Z2576,Z6757,Z2576,Z2576⟩,⟨Z3614,Z7486,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R Z7568 u28 28),(R u1 Z16 1)⟩,⟨Z782,Z5006,Z782,Z782⟩,⟨Z1726,(R Z5689 u117 117),Z1726,Z1726⟩,⟨Z2635,Z6811,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3862,(R (R Z7759 u28 28) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z976,(R Z5142 u84 84),Z976,Z976⟩,⟨(R Z1920 u117 117),(R (R (R Z5792 u107 107) u109 109) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u127 Z2868 127),Z6916,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z387,(R Z4408 u117 117),Z387,Z387⟩,⟨(R u71 Z1165 71),(R (R Z5295 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2161,(R Z6070 u98 98),Z2161,Z2161⟩,⟨(R u127 Z3246 127),(R (R Z7147 u98 98) u104 104),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z603,(R (R Z4682 u56 56) u120 120),Z603,Z603⟩,⟨Z1487,(R (R Z5518 u56 56) u120 120),Z1487,Z1487⟩,⟨Z2402,Z6526,Z2402,Z2402⟩,⟨Z3469,(R Z7322 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3718,(R Z7613 u104 104),(R u65 Z33 65)⟩,⟨Z804,(R (R (R Z5026 u56 56) u107 107) u120 120),Z804,Z804⟩,⟨Z1791,(R (R Z5717 u107 107) u109 109),Z1791,Z1791⟩,⟨(R Z2665 u123 123),(R (R Z6843 u28 28) u104 104),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z294,(R Z4059 u90 90),(R Z7800 u98 98),Z294⟩,⟨(R Z1072 u117 117),(R (R Z5165 u84 84) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5819 u109 109) u117 117),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u121 Z2951 121),Z6981,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z450,(R Z4500 u117 117),Z450,Z450⟩,⟨Z1222,(R (R Z5348 u90 90) u117 117),Z1222,Z1222⟩,⟨Z2243,Z6190,Z2243,Z2243⟩,⟨Z3321,(R Z7194 u98 98),Z3321,Z3321⟩⟩,⟨⟨Z654,(R Z4907 u84 84),Z654,Z654⟩,⟨Z1556,(R (R (R Z5563 u56 56) u109 109) u120 120),Z1556,Z1556⟩,⟨(R Z2477 u64 64),(R Z6618 u98 98),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3524,Z7435,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R Z7690 u28 28),(R u65 Z66 65)⟩,⟨Z859,(R Z5063 u84 84),Z859,Z859⟩,⟨Z1824,Z5736,Z1824,Z1824⟩,⟨Z2695,Z6867,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7836 u104 104),(R u71 Z319 71)⟩,⟨(R Z1102 u30 30),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1997 7),(R (R Z5854 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),(R Z7009 u98 98),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4570,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5370 u56 56) u90 90) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u76 Z2283 76),Z6342,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3372,(R Z7250 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z693,(R Z4929 u109 109),Z693,Z693⟩,⟨(R u127 Z1595 127),(R Z5623 u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u57 Z2516 57),Z6698,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3570,(R Z7467 u98 98),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3800,Z7729,(R Z163 u12 12)⟩,⟨(R Z915 u90 90),(R (R Z5107 u84 84) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1852,(R Z5762 u109 109),Z1852,Z1852⟩,⟨Z2745,Z6892,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z336 7),(R Z4291 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1127,(R (R Z5265 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u57 Z2086 57),(R Z5998 u98 98),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7075,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R (R Z5393 u90 90) u109 109) u117 117),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u62 Z2354 62),(R Z6410 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3420,(R Z7273 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z723 7),(R Z4975 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1658,(R Z5664 u109 109),Z1658,Z1658⟩,⟨Z2584,(R Z6774 u104 104),Z2584,Z2584⟩,⟨Z3619,Z7497,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,Z7586,(R u65 Z20 65)⟩,⟨Z788,(R Z5012 u107 107),Z788,Z788⟩,⟨Z1735,(R (R Z5695 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2643,Z6817,Z2643,Z2643⟩⟩,⟨⟨Z269,Z3868,(R Z7764 u28 28),Z269⟩,⟨Z983,(R (R Z5149 u84 84) u109 109),Z983,Z983⟩,⟨Z1924,(R (R Z5798 u107 107) u117 117),Z1924,Z1924⟩,⟨(R u57 Z2936 57),(R Z6936 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4414,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),Z5301,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2185,Z6114,Z2185,Z2185⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z7154,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z621,(R (R Z4699 u56 56) u120 120),Z621,Z621⟩,⟨(R Z1497 u125 125),Z5535,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2423,(R (R Z6550 u28 28) u104 104),Z2423,Z2423⟩,⟨Z3475,(R (R Z7357 u28 28) u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,Z7636,(R u1 Z37 1)⟩,⟨(R u1 Z817 1),(R (R Z5032 u109 109) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1803,(R (R Z5721 u107 107) u117 117),Z1803,Z1803⟩,⟨Z2670,Z6849,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z302 7),(R Z4087 u107 107),(R (R Z7810 u98 98) u104 104),(R u7 Z302 7)⟩,⟨Z1076,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1076,Z1076⟩,⟨(R Z1975 u98 98),(R (R (R Z5825 u56 56) u109 109) u120 120),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u121 Z2962 121),Z6985,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4504 u56 56) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1232 u120 120),(R (R Z5354 u90 90) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2248,Z6206,Z2248,Z2248⟩,⟨Z3325,Z7200,Z3325,Z3325⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4912 u84 84) u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1579 u27 27) u63 63),Z5575,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2486,Z6638,Z2486,Z2486⟩,⟨Z3533,Z7443,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z88,Z3763,(R Z7695 u28 28),Z88⟩,⟨Z875,(R (R Z5069 u84 84) u117 117),Z875,Z875⟩,⟨Z1828,(R (R Z5744 u56 56) u120 120),Z1828,Z1828⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6876 u104 104),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4242 u56 56) u120 120),(R Z7846 u104 104),(R u71 Z324 71)⟩,⟨Z1108,(R (R Z5232 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u71 Z2021 71),(R (R Z5866 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3092 u64 64),Z7018,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z4580 u56 56) u120 120),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1369 91),(R Z5375 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u76 Z2288 76),(R Z6362 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3378,(R Z7256 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z702,(R (R Z4934 u56 56) u120 120),Z702,Z702⟩,⟨Z1614,(R (R Z5640 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u121 Z2535 121),(R Z6723 u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,Z7472,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3806,(R Z7740 u28 28),(R u76 Z178 76)⟩,⟨(R Z938 u27 27),(R Z5113 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z1865 u98 98) u104 104),Z5769,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u62 Z2781 62),(R Z6896 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R (R Z5274 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2102 57),Z6022,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7093,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4627 u109 109),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R Z5399 u90 90) u117 117),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R u62 Z2362 62),(R Z6430 u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3427,Z7281,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z739 71),Z4992,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1668 1),(R (R Z5669 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2607 u98 98),Z6789,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3635,Z7510,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R (R Z7526 u28 28) u104 104),(R u1 Z6 1)⟩,⟨(R u71 Z748 71),(R Z4998 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R (R Z5676 u107 107) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z6799,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,(R (R Z7746 u28 28) u98 98),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z954 91),(R Z5128 u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1871,Z5777,Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z6902,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4380,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R Z5283 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2145,Z6038,Z2145,Z2145⟩,⟨(R u126 Z3204 126),(R Z7120 u98 98),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z593 76),Z4651,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1469 u30 30),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2386 126),Z6486,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,(R Z7286 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3707,(R (R Z7592 u28 28) u104 104),(R u65 Z26 65)⟩,⟨(R u76 Z797 76),(R (R Z5018 u56 56) u120 120),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1770,(R (R Z5705 u56 56) u120 120),Z1770,Z1770⟩,⟨Z2652,(R Z6831 u98 98),Z2652,Z2652⟩⟩,⟨⟨Z287,Z3877,(R Z7777 u104 104),Z287⟩,⟨Z1032,(R Z5155 u84 84),Z1032,Z1032⟩,⟨Z1930,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1930,Z1930⟩,⟨(R u57 Z2942 57),(R Z6949 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4460 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1193,(R Z5329 u90 90),Z1193,Z1193⟩,⟨Z2196,Z6134,Z2196,Z2196⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7168,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z646,(R (R (R Z4712 u56 56) u117 117) u120 120),Z646,Z646⟩,⟨(R u126 Z1536 126),(R (R Z5548 u56 56) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2454,Z6574,Z2454,Z2454⟩,⟨Z3503,Z7407,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,Z7654,(R u1 Z42 1)⟩,⟨(R u65 Z845 65),Z5040,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u107 107),(R (R Z5728 u109 109) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2682,(R Z6859 u98 98),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4112 u56 56) u120 120),(R Z7818 u104 104),(R u7 Z308 7)⟩,⟨Z1088,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1986 7),(R Z5839 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6993 u28 28) u98 98),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4543 u56 56) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1244 57),(R Z5361 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2259,(R Z6254 u28 28),Z2259,Z2259⟩,⟨Z3341,Z7239,Z3341,Z3341⟩⟩,⟨⟨Z680,(R (R (R Z4918 u56 56) u84 84) u120 120),Z680,Z680⟩,⟨(R u127 (R u91 Z1586 91) 127),Z5587,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨Z2503,(R Z6674 u104 104),Z2503,Z2503⟩,⟨Z3550,(R Z7453 u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3782,(R Z7705 u98 98),(R u71 (R u65 Z115 65) 71)⟩,⟨Z887,(R (R (R Z5079 u84 84) u90 90) u107 107),Z887,Z887⟩,⟨Z1833,(R Z5754 u107 107),Z1833,Z1833⟩,⟨Z2722,Z6885,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z329 71),(R Z4267 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1118,(R (R Z5255 u56 56) u120 120),Z1118,Z1118⟩,⟨Z2048,Z5970,Z2048,Z2048⟩,⟨(R Z3118 u123 123),Z7032,(R Z3118 u123 123),(R Z3118 u123 123)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4595 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u91 Z1378 91),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2316,(R Z6382 u104 104),Z2316,Z2316⟩,⟨Z3386,(R Z7265 u98 98),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4944 u90 90) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,Z5653,Z1640,Z1640⟩,⟨Z2560,(R Z6743 u104 104),Z2560,Z2560⟩,⟨Z3610,(R Z7482 u104 104),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3653,Z7555,(R u1 Z13 1)⟩,⟨Z774,(R Z5003 u107 107),Z774,Z774⟩,⟨Z1717,(R (R Z5683 u109 109) u117 117),Z1717,Z1717⟩,⟨Z2630,Z6807,Z2630,Z2630⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3859,(R Z7753 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z971,(R (R Z5139 u84 84) u107 107),Z971,Z971⟩,⟨Z1897,(R (R Z5786 u56 56) u120 120),Z1897,Z1897⟩,⟨Z2838,Z6911,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z366 71),(R Z4391 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),(R Z5290 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2154,Z6058,Z2154,Z2154⟩,⟨(R u126 Z3208 126),(R (R Z7132 u28 28) u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z597 76),Z4665,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1475,Z5510,Z1475,Z1475⟩,⟨(R u126 Z2393 126),Z6506,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3454,(R Z7299 u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,(R Z7596 u28 28),(R u65 Z30 65)⟩,⟨(R u76 Z801 76),(R Z5023 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1788,(R Z5713 u117 117),Z1788,Z1788⟩,⟨(R Z2661 u123 123),Z6837,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z291,(R Z3903 u84 84),Z7794,Z291⟩,⟨Z1051,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1051,Z1051⟩,⟨Z1949,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z1949,Z1949⟩,⟨(R u57 Z2946 57),(R Z6972 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,(R Z4482 u109 109),Z436,Z436⟩,⟨(R Z1206 u56 56),(R Z5338 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2212,Z6154,Z2212,Z2212⟩,⟨Z3317,Z7185,Z3317,Z3317⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4724 u56 56) u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1547 u90 90),(R (R (R Z5556 u56 56) u107 107) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2469,(R Z6606 u98 98),Z2469,Z2469⟩,⟨Z3517,Z7423,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3754,Z7674,(R u65 Z62 65)⟩,⟨(R u65 Z853 65),(R (R Z5054 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1821,Z5733,Z1821,Z1821⟩,⟨Z2690,(R Z6864 u104 104),Z2690,Z2690⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4176 u84 84) u117 117),(R Z7826 u104 104),(R u7 Z316 7)⟩,⟨(R Z1097 u30 30),(R (R Z5199 u90 90) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1993 7),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6997 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4555 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5366 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2280,(R Z6330 u104 104),Z2280,Z2280⟩,⟨Z3355,Z7244,Z3355,Z3355⟩⟩,⟨⟨Z687,Z4926,Z687,Z687⟩,⟨(R u91 Z1591 91),(R (R Z5614 u56 56) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2507,Z6690,Z2507,Z2507⟩,⟨Z3566,(R (R Z7463 u98 98) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3793,Z7714,Z141⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5086 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1837,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1837,Z1837⟩,⟨Z2741,Z6889,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4279 u90 90) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1124,Z5261,Z1124,Z1124⟩,⟨(R Z2055 u56 56),Z5986,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3123,(R Z7058 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R u76 Z580 76),(R Z4602 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2321,Z6402,Z2321,Z2321⟩,⟨Z3413,(R Z7270 u98 98),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z719 7),Z4968,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1655,(R (R Z5660 u56 56) u120 120),Z1655,Z1655⟩,⟨Z2579,(R Z6759 u104 104),Z2579,Z2579⟩,⟨Z3615,Z7490,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3670,(R Z7578 u28 28),(R u1 Z17 1)⟩,⟨(R Z783 u12 12),(R Z5008 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1728,(R (R Z5690 u56 56) u120 120),Z1728,Z1728⟩,⟨Z2637,(R Z6813 u104 104),Z2637,Z2637⟩⟩,⟨⟨Z247,Z3863,(R (R Z7760 u28 28) u104 104),Z247⟩,⟨Z977,(R (R Z5144 u84 84) u117 117),Z977,Z977⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u127 Z2869 127),Z6920,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4410 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),Z5296,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2162,Z6074,Z2162,Z2162⟩,⟨(R u127 Z3257 127),(R Z7148 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z609,(R (R Z4683 u56 56) u120 120),Z609,Z609⟩,⟨Z1490,(R (R Z5529 u56 56) u120 120),Z1490,Z1490⟩,⟨Z2406,Z6530,Z2406,Z2406⟩,⟨Z3470,(R Z7333 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,Z7632,(R u65 Z34 65)⟩,⟨Z808,(R Z5027 u107 107),Z808,Z808⟩,⟨Z1792,(R Z5718 u107 107),Z1792,Z1792⟩,⟨Z2666,(R Z6844 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z295,Z4067,(R Z7801 u98 98),Z295⟩,⟨(R Z1073 u117 117),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R (R Z5820 u56 56) u109 109) u120 120),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u121 Z2952 121),(R Z6982 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z459,(R (R Z4501 u56 56) u120 120),Z459,Z459⟩,⟨(R Z1229 u84 84),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2244,(R Z6194 u28 28),Z2244,Z2244⟩,⟨Z3322,Z7195,Z3322,Z3322⟩⟩,⟨⟨Z657,(R Z4909 u84 84),Z657,Z657⟩,⟨(R Z1574 u27 27),(R (R Z5569 u56 56) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2480 u64 64),(R Z6622 u98 98),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3528,(R Z7436 u98 98),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R Z7691 u28 28),(R u65 Z67 65)⟩,⟨Z864,(R (R Z5064 u84 84) u107 107),Z864,Z864⟩,⟨Z1825,(R Z5739 u117 117),Z1825,Z1825⟩,⟨Z2700,Z6868,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7838,(R u71 Z320 71)⟩,⟨Z1103,(R Z5206 u90 90),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),(R Z7012 u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R Z4577 u56 56) u120 120),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5371 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u76 Z2284 76),Z6350,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3373,(R (R Z7252 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z699,Z4931,Z699,Z699⟩,⟨(R u127 (R u91 Z1597 91) 127),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R u57 Z2518 57),Z6702,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,(R Z7469 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z164,Z3801,Z7730,Z164⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5108 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1853,(R (R Z5764 u109 109) u117 117),Z1853,Z1853⟩,⟨Z2772,(R Z6893 u98 98),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4301 u56 56) u90 90) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1128,Z5266,Z1128,Z1128⟩,⟨(R u57 Z2089 57),Z6002,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3181 62),(R Z7077 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4614 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u62 Z2356 62),(R Z6411 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3422,Z7274,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4976 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,Z5665,Z1659,Z1659⟩,⟨Z2585,(R Z6785 u98 98),Z2585,Z2585⟩,⟨Z3620,Z7499,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R Z7588 u28 28),(R u65 Z21 65)⟩,⟨(R u76 Z790 76),(R Z5013 u109 109),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1738,Z5696,Z1738,Z1738⟩,⟨Z2645,(R Z6821 u98 98),Z2645,Z2645⟩⟩,⟨⟨Z270,Z3873,(R Z7765 u28 28),Z270⟩,⟨Z986,(R Z5150 u84 84),Z986,Z986⟩,⟨Z1925,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1925,Z1925⟩,⟨(R u57 Z2938 57),Z6939,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4425,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),(R (R Z5304 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2186 u98 98),Z6118,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7157,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z625,(R (R Z4700 u56 56) u120 120),Z625,Z625⟩,⟨(R Z1498 u125 125),(R Z5538 u117 117),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2426 u63 63),(R Z6554 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3495,(R Z7360 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,Z7637,(R u1 Z38 1)⟩,⟨(R u1 Z819 1),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1813 u107 107),(R (R (R Z5722 u56 56) u107 107) u120 120),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2674,(R Z6851 u104 104),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z303 7),(R Z4091 u109 109),(R (R Z7811 u98 98) u104 104),(R u7 Z303 7)⟩,⟨Z1077,(R Z5176 u84 84),Z1077,Z1077⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R (R Z5829 u56 56) u109 109) u120 120),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u121 Z2963 121),Z6986,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4523 u109 109),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5355 u90 90) u109 109),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2250,Z6218,Z2250,Z2250⟩,⟨Z3326,Z7213,Z3326,Z3326⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4913 u84 84) u109 109),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u91 Z1580 91),(R (R Z5578 u56 56) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2487,Z6642,Z2487,Z2487⟩,⟨Z3534,(R (R Z7445 u28 28) u98 98),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3775,(R Z7696 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z877,(R (R (R Z5070 u56 56) u84 84) u120 120),Z877,Z877⟩,⟨Z1829,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1829,Z1829⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6877 u104 104),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4243 u56 56) u120 120),(R Z7847 u104 104),(R u71 Z325 71)⟩,⟨Z1109,Z5241,Z1109,Z1109⟩,⟨(R u71 Z2022 71),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7021,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z4582,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1370 91),(R Z5376 u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2289 u107 107),Z6366,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3380,(R Z7260 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z703,Z4935,Z703,Z703⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5644 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6724,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3595,Z7473,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3823,(R (R Z7741 u28 28) u98 98),(R u76 Z182 76)⟩,⟨Z940,(R Z5121 u84 84),Z940,Z940⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5771 u56 56) u120 120),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u62 Z2789 62),Z6897,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4306 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),Z5275,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z6026,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3200 126),(R Z7097 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4636 u109 109) u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u76 Z1439 76),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2364 62),Z6434,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3428,Z7282,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z740 71),(R Z4993 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),Z5670,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2608,Z6793,Z2608,Z2608⟩,⟨Z3637,(R Z7512 u28 28),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36404 ok36404)
