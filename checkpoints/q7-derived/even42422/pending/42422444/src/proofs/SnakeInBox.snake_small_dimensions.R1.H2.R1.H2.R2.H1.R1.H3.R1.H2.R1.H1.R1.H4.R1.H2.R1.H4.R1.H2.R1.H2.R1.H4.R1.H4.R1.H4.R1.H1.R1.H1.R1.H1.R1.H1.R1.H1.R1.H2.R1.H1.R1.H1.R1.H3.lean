import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s30083 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506547) (lf 7453367392674450538516) (lf 90117)) (node (lf 125355869642884) (lf 15704612970) (lf 125355869642884) (lf 125355869642884)) (node (lf 8043708269824413548682) (lf 9150593961442522431532) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355080093896) (lf 114361558327376) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7527046280383705464964) (lf 139646432641035) (lf 8191210137324945391642) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 123151745466392) (lf 3154468903) (lf 3154468903)) (node (lf 941365585509941392) (lf 8043735284817523802176) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800679) (lf 104464342564896) (lf 8523800679) (lf 8523800679))) (node (node (lf 116558232961156) (lf 954865381221548043) (lf 855785096081817648) (lf 116558232961156)) (node (lf 4362592315) (lf 8043735265026314502172) (lf 4362592315) (lf 4362592315)) (node (lf 1794253) (lf 8412697194487219961932) (lf 1794253) (lf 1794253)) (node (lf 3260687) (lf 114362497499206) (lf 3260687) (lf 3260687))) (node (node (lf 12819112095) (lf 14227767303) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 126450683002920) (lf 125908377182403) (lf 125908377182403)) (node (lf 8634112179769926238370) (lf 1144039658134208598) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522881) (lf 972874285930905612) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597579) (lf 3506557) (lf 8191048005539336503318) (lf 1597579)) (node (lf 57727649128485) (lf 1026906483658555416) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249124497688531337228) (lf 8486367067296275890234) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 130857655943338) (lf 14496661516) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1433735) (lf 85771235803164) (lf 8560036937906308562980) (lf 1433735)) (node (lf 1450033) (lf 1144037459110920216) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 123158187999296) (lf 1744981) (lf 1744981)) (node (lf 136905775456441) (lf 14496858148) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269787) (lf 105562445103168) (lf 1071964475802632260) (lf 1269787)) (node (lf 140200551866543) (lf 9371954881531346681884) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701855) (lf 9371999943915899535436) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490077) (lf 130856782774366) (lf 3490077) (lf 3490077))) (node (node (lf 53330676293649) (lf 1106006) (lf 53330676293649) (lf 53330676293649)) (node (lf 47834058006599) (lf 1117018059967332392) (lf 47834058006599) (lf 47834058006599)) (node (lf 125909316706469) (lf 125358956118106) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342673) (lf 7674755338759085572108) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221798021) (lf 2684551179) (lf 909828289865531414) (lf 13221798021)) (node (lf 129205167055019) (lf 1053944574500093976) (lf 129205167055019) (lf 129205167055019)) (node (lf 5302214727) (lf 9150539925943575281722) (lf 5302214727) (lf 5302214727)) (node (lf 140203773485287) (lf 127553281785876) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 11879587985) (lf 109960223064104) (lf 828759099599880230) (lf 11879587985)) (node (lf 102266595197074) (lf 954848888546983964) (lf 102266595197074) (lf 102266595197074)) (node (lf 12618104422856248672326) (lf 981894675970048072) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14093884496544902529086) (lf 96768432144426) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1286173) (lf 1035937874518523976) (lf 999917877283504190) (lf 1286173)) (node (lf 106115624272048) (lf 864793387331960872) (lf 106115624272048) (lf 106115624272048)) (node (lf 193520556818512) (lf 119860995244116) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244331) (lf 7674521151578461880332) (lf 3244331) (lf 3244331))) (node (node (lf 2617548835) (lf 1117012562409111563) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874311) (lf 9150485875051465343020) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608643271) (lf 9371981940512506298464) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490139) (lf 6272586620770541846548) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1663115) (lf 119855827861528) (lf 7453205266386399789082) (lf 1663115)) (node (lf 11068532859376786292772) (lf 1144024264971190296) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1712209) (lf 136351925076026) (lf 1712209) (lf 1712209)) (node (lf 1007715) (lf 130851950936086) (lf 1007715) (lf 1007715))) (node (node (lf 12013756563) (lf 1138728) (lf 972891879862042662) (lf 12013756563)) (node (lf 16644571321) (lf 8043618171436002656284) (lf 16644571321) (lf 16644571321)) (node (lf 50033349713947) (lf 126457259802696) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 13557497930) (lf 3293443) (lf 3293443))) (node (node (lf 10805813389) (lf 1053954472319729740) (lf 8781695123058330501190) (lf 10805813389)) (node (lf 14161600707) (lf 112155958018088) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 136353669906516) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 7674566187574735667212) (lf 3522869) (lf 3522869))) (node (node (lf 3020202019) (lf 1144037459110920203) (lf 3020202019) (lf 3020202019)) (node (lf 1044953874296258756) (lf 981879282807259180) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 66527500755045) (lf 136355146301546) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408231) (lf 7453223277486374420500) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 972886381095862292) (lf 77978150488493595035746308)) (node (lf 6912548903) (lf 16644104312) (lf 6912548903) (lf 6912548903)) (node (lf 8634058124478159274122) (lf 9371972904725949218860) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 59930564976683) (lf 84671790792716) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 385041) (lf 837755296490422283) (lf 7453277327278972731424) (lf 385041)) (node (lf 7449468967) (lf 704536) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 9371900858127027437632) (lf 1728595) (lf 1728595)) (node (lf 974951) (lf 114359947362336) (lf 974951) (lf 974951))) (node (node (lf 5838675991) (lf 981886979388424203) (lf 8781695110963702595632) (lf 5838675991)) (node (lf 8523358271) (lf 116558702215196) (lf 8523358271) (lf 8523358271)) (node (lf 1843357) (lf 9371927886321861476428) (lf 1843357) (lf 1843357)) (node (lf 3408153) (lf 130855172161606) (lf 3408153) (lf 3408153))) (node (node (lf 14966579355) (lf 1144030862645379156) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853765) (lf 1008926169741606952) (lf 117111478853765) (lf 117111478853765)) (node (lf 55531981545509) (lf 15704342614) (lf 55531981545509) (lf 55531981545509)) (node (lf 3227975) (lf 909828289194442764) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 972867689532129302) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1144000075715018776) (lf 1400875) (lf 1400875)) (node (lf 13758980293) (lf 9371846811632964010042) (lf 13758980293) (lf 13758980293)) (node (lf 7315742797) (lf 87970862596116) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695919) (lf 1008892087766876188) (lf 972874287541518372) (lf 1695919)) (node (lf 11215841098488869093392) (lf 1144039658134208536) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 186922681532436) (lf 125357211287616) (lf 186922681532436) (lf 186922681532436)) (node (lf 136905708339384) (lf 93469628776486) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 85232590957989897477251082) (lf 12885426187) (lf 1071965575314260038) (lf 85232590957989897477251082)) (node (lf 1144019871287689374) (lf 128653330300956) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 140202833862875) (lf 981901273039814740) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244321) (lf 6124985642184786214924) (lf 3244321) (lf 3244321))) (node (node (lf 87046201075363972919787536) (lf 139647037456470) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217821735768159698950) (lf 1117021358502264872) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1044961022799544484) (lf 9371981937213971415130) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3473749) (lf 8781650055176219508748) (lf 3473749) (lf 3473749)))) (node (node (node (lf 581639) (lf 102263909990424) (lf 1071957876451164182) (lf 581639)) (node (lf 8633913990596238000266) (lf 1008911876090232856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731143) (lf 12482953274) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 90170020102166) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1204243) (lf 116557561364520) (lf 882806693175001126) (lf 1204243)) (node (lf 20669825044) (lf 10469310492) (lf 20669825044) (lf 20669825044)) (node (lf 136904298930389) (lf 8265123239698251857992) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204310388927) (lf 111062083518506) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143888187405) (lf 1117002666804314123) (lf 1044953873959944260) (lf 18143888187405)) (node (lf 1597507) (lf 1053944574500093992) (lf 1597507) (lf 1597507)) (node (lf 15101321433) (lf 123159530176596) (lf 15101321433) (lf 15101321433)) (node (lf 3391789) (lf 828747003226963980) (lf 3391789) (lf 3391789))) (node (node (lf 6644097059) (lf 1026943869403299936) (lf 6644097059) (lf 6644097059)) (node (lf 119310502125765) (lf 8412634126500250615852) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407277777063) (lf 136354475212896) (lf 131407277777063) (lf 131407277777063)) (node (lf 3318163) (lf 972862191839690772) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42334217805837) (lf 123151744958475) (lf 828753601236353050) (lf 42334217805837)) (node (lf 97318390292621) (lf 1035940071326973976) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388905489) (lf 109964048269376) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023651) (lf 12349292570) (lf 2023651) (lf 2023651))) (node (node (lf 1677893651) (lf 94567328825388) (lf 999917875672891430) (lf 1677893651)) (node (lf 1414197357364863002) (lf 9371783744745506291740) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 12765696388194831515674) (lf 136352864600136) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3449251) (lf 15570763880) (lf 3449251) (lf 3449251))) (node (node (lf 2214846491) (lf 116557292945492) (lf 1044953874765250640) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 13690830888) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181459523) (lf 1026940568519524438) (lf 7181459523) (lf 7181459523)) (node (lf 3522871) (lf 7453232280287582666764) (lf 3522871) (lf 3522871))) (node (node (lf 2751766533) (lf 15301640199) (lf 2751766533) (lf 2751766533)) (node (lf 58829174317131) (lf 11543429164) (lf 58829174317131) (lf 58829174317131)) (node (lf 66527500754985) (lf 9933119508) (lf 66527500754985) (lf 66527500754985)) (node (lf 3441003) (lf 7453232284685629177876) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 972891878654083092) (lf 1335429)) (node (lf 95668720124038) (lf 17046683659) (lf 95668720124038) (lf 95668720124038)) (node (lf 59928551710789) (lf 9371999926323713490988) (lf 59928551710789) (lf 59928551710789)) (node (lf 109412288176133265261609002) (lf 93467883945996) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1187975) (lf 900805696709787676) (lf 936849888300892192) (lf 1187975)) (node (lf 12819243183) (lf 1035947767908483096) (lf 12819243183) (lf 12819243183)) (node (lf 5704933395) (lf 1144019866924793920) (lf 5704933395) (lf 5704933395)) (node (lf 17114783975) (lf 91270471270436) (lf 17114783975) (lf 17114783975))) (node (node (lf 86871553228934) (lf 12482723851) (lf 118760007991358) (lf 86871553228934)) (node (lf 8523341871) (lf 1035913683047989276) (lf 8523341871) (lf 8523341871)) (node (lf 1008926177527169180) (lf 9371954907919625748556) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3195163) (lf 127556905664586) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 119856096297046) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 1117012562409111592) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930162274341) (lf 1144050653250650198) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195211) (lf 1071957875780075532) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 7674593214670058078230) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 139646432772120) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027432077) (lf 8265060181606887161914) (lf 14027432077) (lf 14027432077)) (node (lf 7315497005) (lf 12349243412) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473613) (lf 1053928084040663068) (lf 1071957877390688292) (lf 3288473613)) (node (lf 106114751766673) (lf 15704342552) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112149942421) (lf 136352327729216) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007723) (lf 107763280150566) (lf 1007723) (lf 1007723))) (node (node (lf 120409073885339) (lf 1144019866924613643) (lf 1071971072872398928) (lf 120409073885339)) (node (lf 1581121) (lf 864785690750451752) (lf 1581121) (lf 1581121)) (node (lf 1144037465621479630) (lf 1053958868151484500) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227941) (lf 7231790286609372577804) (lf 3227941) (lf 3227941))) (node (node (lf 123708011454621) (lf 1008926172627337306) (lf 123708011454621) (lf 123708011454621)) (node (lf 927851487757353094) (lf 7527109346167288709164) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61029942616135) (lf 136354072559706) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408215) (lf 6051207677487115059220) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1138699) (lf 112155286503435) (lf 972885281718435862) (lf 1138699)) (node (lf 26941055131661) (lf 12885426200) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 8634058113476532584506) (lf 14966989007) (lf 14966989007)) (node (lf 1144045712696983726) (lf 104463671476246) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5570256915) (lf 123154362794024) (lf 118759605190694) (lf 5570256915)) (node (lf 170432221659174) (lf 774704903586414620) (lf 170432221659174) (lf 170432221659174)) (node (lf 123159866671304) (lf 9150566955237920948296) (lf 123159866671304) (lf 123159866671304)) (node (lf 140204243271870) (lf 111062486171696) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1279039888305586188) (lf 112155958018059) (lf 8781560015069509140550) (lf 1279039888305586188)) (node (lf 5570617411) (lf 1026926274868150312) (lf 5570617411) (lf 5570617411)) (node (lf 123710025179297) (lf 125358553464916) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211569) (lf 972862191302819852) (lf 3211569) (lf 3211569))) (node (node (lf 15235063971) (lf 1053965465221333003) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906183) (lf 9371864818334892130348) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407143297191) (lf 9371981942711529554020) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490145) (lf 828750302298767380) (lf 3490145) (lf 3490145)))) (node (node (node (lf 81000834017453136398098442) (lf 126452897726488) (lf 7305676349792728727578) (lf 81000834017453136398098442)) (node (lf 792728653582860428) (lf 116554004594712) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396576851988690042896) (lf 8043699256020504772672) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859763) (lf 111061009776666) (lf 1859763) (lf 1859763))) (node (node (lf 46731190542357) (lf 1035922481624170540) (lf 7453277332776530870314) (lf 46731190542357)) (node (lf 105015911276699) (lf 9371810766343270563868) (lf 105015911276699) (lf 105015911276699)) (node (lf 14698504347) (lf 8265096220299510841420) (lf 14698504347) (lf 14698504347)) (node (lf 3178765) (lf 14497071166) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 981901273039798283) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 1008922871206674472) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772459235) (lf 1026943867054456918) (lf 15772459235) (lf 15772459235)) (node (lf 3506491) (lf 7305676342096147333132) (lf 3506491) (lf 3506491))) (node (node (lf 88255274378863047984037892) (lf 1053968765970890854) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291179273090748661770) (lf 8486484153190006341676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731139051561) (lf 792710508485935116) (lf 57731139051561) (lf 57731139051561)) (node (lf 3211631) (lf 7453277320681902964756) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 8781695095570539806740) (lf 1335431)) (node (lf 1035923583015338118) (lf 900805692213133336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162573) (lf 7527136375461634375738) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407411765419) (lf 107761535320076) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302667) (lf 954848888546885643) (lf 7453340377673756033056) (lf 1302667)) (node (lf 16040452267) (lf 1026943867054456856) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 119859653066816) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161192) (lf 107763145932836) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143619768341) (lf 954868679756480523) (lf 909834889216999492) (lf 18143619768341)) (node (lf 106115691405471) (lf 9371927859933582409756) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825498701915) (lf 126457528238156) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326235) (lf 127557308317776) (lf 3326235) (lf 3326235))) (node (node (lf 35736342732817) (lf 125353654517846) (lf 35736342732817) (lf 35736342732817)) (node (lf 8412670170696942895236) (lf 15033172008) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134568224772871192612) (lf 123159932829786) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3391821) (lf 7674728317161321299980) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074117765) (lf 85770966892568) (lf 8191120063133374562326) (lf 11074117765)) (node (lf 129204361732267) (lf 1053936877918584856) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465227) (lf 8043735281518988918842) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833839) (lf 111060607123476) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5436219409) (lf 10470121500) (lf 972885282657959972) (lf 5436219409)) (node (lf 105564995960976) (lf 1144050653250650136) (lf 105564995960976) (lf 105564995960976)) (node (lf 14295802005) (lf 8043735289215570313288) (lf 14295802005) (lf 14295802005)) (node (lf 25502367852) (lf 14496874534) (lf 25502367852) (lf 25502367852))) (node (node (lf 8043492070650799079562) (lf 109960491614280) (lf 1044957171689521246) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 1026915279751708712) (lf 106115691389105) (lf 106115691389105)) (node (lf 1144037465621381278) (lf 8265123246295321624660) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3408169) (lf 5682272791614206427148) (lf 3408169) (lf 3408169))) (node (node (lf 1008911880453079196) (lf 1053962168901124186) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1035941177349128326) (lf 8633941012189639344172) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029808136231) (lf 125359358771296) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359067) (lf 7231799298206673846292) (lf 3359067) (lf 3359067)))) (node (node (node (lf 614411) (lf 116557561364504) (lf 6125039693076896153626) (lf 614411)) (node (lf 26941055082509) (lf 109956934729752) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 9371954898024021098554) (lf 16040714443) (lf 16040714443)) (node (lf 9372022478413690945710) (lf 114359276273686) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161191059) (lf 126453166161960) (lf 7674737338654227218470) (lf 14161191059)) (node (lf 16644571321) (lf 94568469331996) (lf 16644571321) (lf 16644571321)) (node (lf 1117015867454554312) (lf 9371954905720602493000) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3187075) (lf 130853695766576) (lf 3187075) (lf 3187075))) (node (node (lf 10537361557) (lf 1008918475777507404) (lf 8781587036667273412678) (lf 10537361557)) (node (lf 13624713411) (lf 1144019866924613672) (lf 13624713411) (lf 13624713411)) (node (lf 15101206689) (lf 9371981933915436531796) (lf 15101206689) (lf 15101206689)) (node (lf 3391797) (lf 6272613637970259607564) (lf 3391797) (lf 3391797))) (node (node (lf 12013887651) (lf 1117015860944044039) (lf 12013887651) (lf 12013887651)) (node (lf 128107668971721) (lf 8486457131592242069548) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076843046387410583718) (lf 139653278580836) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424613) (lf 972865490374623252) (lf 3424613) (lf 3424613)))) (node (node (node (lf 112711552835717) (lf 1138712) (lf 855785094605422618) (lf 112711552835717)) (node (lf 3288719403) (lf 1053958868151468056) (lf 3288719403) (lf 3288719403)) (node (lf 114912724066449) (lf 8633995066380284166208) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523817079) (lf 90170691190816) (lf 8523817079) (lf 8523817079))) (node (node (lf 5704425477) (lf 11543863340) (lf 909828291207708714) (lf 5704425477)) (node (lf 104466155454618) (lf 7822338307344378200092) (lf 104466155454618) (lf 104466155454618)) (node (lf 120410684874907) (lf 9371900864724097204300) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 14497120324) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 1026937272333533268) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 1117009263874179112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 1144037459110920278) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 8191120057635816423436) (lf 3375425) (lf 3375425))) (node (node (lf 125355869642914) (lf 1117019159478976519) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314784459) (lf 9371927868729675431980) (lf 129207314784459) (lf 129207314784459)) (node (lf 136904835915977) (lf 101165002874900) (lf 136904835915977) (lf 136904835915977)) (node (lf 3482023) (lf 118759605043220) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 7674728321559367811092) (lf 155653)) (node (lf 1368103) (lf 1117021359777448042) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 8634103141776224976940) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136355080077512) (lf 127555697860712) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 7527046286980775231620) (lf 139647305891864) (lf 972867690203217952) (lf 7527046286980775231620)) (node (lf 4228243499) (lf 125351037157400) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 8412670166292385923136) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800663) (lf 107762877497376) (lf 8523800663) (lf 8523800663))) (node (node (lf 954848892909928580) (lf 954865384912748602) (lf 936849889374634032) (lf 954848892909928580)) (node (lf 69823350956091) (lf 8412670146501176623132) (lf 69823350956091) (lf 69823350956091)) (node (lf 1794205) (lf 8634058123372137234508) (lf 1794205) (lf 1794205)) (node (lf 3293455) (lf 14497136710) (lf 3293455) (lf 3293455))) (node (node (lf 14966595743) (lf 14228185172) (lf 14966595743) (lf 14966595743)) (node (lf 125907840344261) (lf 704552) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 15435874390) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 855785093665898508) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3539325) (lf 828750302432985110) (lf 1335443)) (node (lf 10920940892388331929636) (lf 1035913683047514136) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 114912724082885) (lf 105565599039546) (lf 114912724082885) (lf 114912724082885)) (node (lf 129207784521898) (lf 127552744914956) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695879) (lf 981870486713761803) (lf 828755800930730020) (lf 1695879)) (node (lf 35737416622121) (lf 1035953265466703896) (lf 35737416622121) (lf 35737416622121)) (node (lf 186922681647172) (lf 9371954901322555981888) (lf 186922681647172) (lf 186922681647172)) (node (lf 136905775325369) (lf 122056797306916) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 50031738724379) (lf 981890281211904064) (lf 118760544862278) (lf 50031738724379)) (node (lf 140200551866527) (lf 125354795368476) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364451415) (lf 136353133035596) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522845) (lf 130857453863016) (lf 3522845) (lf 3522845))) (node (node (lf 87045020344130017658339344) (lf 704523) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 56630687899719) (lf 1144039658134208552) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474179749) (lf 9371972930014716657754) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375445) (lf 8191264172823892541452) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1105927) (lf 9328459800) (lf 118759605059606) (lf 1105927)) (node (lf 129205167022243) (lf 12482723864) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989323) (lf 9371900854828492554298) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 130851816718356) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14027071633) (lf 112155286634507) (lf 7453277330577507614758) (lf 14027071633)) (node (lf 2523172) (lf 981870486713860124) (lf 2523172) (lf 2523172)) (node (lf 12618104422856248672278) (lf 1008916274136924232) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14093884496544902398014) (lf 12349423658) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18143888236565) (lf 13422878792) (lf 972886384317087812) (lf 18143888236565)) (node (lf 106115624272032) (lf 918836583665713192) (lf 106115624272032) (lf 106115624272032)) (node (lf 193520556818464) (lf 9150566961834990714964) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260715) (lf 8781325796003048243212) (lf 3260715) (lf 3260715))) (node (node (lf 2885984291) (lf 1144034161180262490) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 7822338316140471222316) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608643239) (lf 128657893703776) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539291) (lf 828747003763834900) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1155085) (lf 119852807421963) (lf 7674566195271317061658) (lf 1155085)) (node (lf 11068532857727317475340) (lf 954875276826345496) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750412365) (lf 9372062984415078187066) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007699) (lf 87971265249306) (lf 1007699) (lf 1007699))) (node (node (lf 14161240211) (lf 139647037456424) (lf 8191291208715307974694) (lf 14161240211)) (node (lf 1531963) (lf 8633913981795782049820) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002698) (lf 128656283091016) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3318163) (lf 13960151120) (lf 3318163) (lf 3318163))) (node (node (lf 10537312397) (lf 13691314252) (lf 8781650089261079969866) (lf 10537312397)) (node (lf 15235342531) (lf 1008918473160097832) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 139652204838996) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 972865489837752332) (lf 3359031) (lf 3359031))) (node (node (lf 6778298403) (lf 1144037459983581280) (lf 6778298403) (lf 6778298403)) (node (lf 1044953874766045382) (lf 1026915279752052780) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 57731273498697) (lf 139653681234026) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457383) (lf 7674584206371291693076) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 7674755343157132083220) (lf 1106053)) (node (lf 6912532515) (lf 16643981323) (lf 6912532515) (lf 6912532515)) (node (lf 1679437) (lf 126455380754476) (lf 1679437) (lf 1679437)) (node (lf 61030076801099) (lf 87970325725196) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 385035) (lf 837755301926486044) (lf 882806692772347936) (lf 385035)) (node (lf 7449600047) (lf 139646433148952) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 981890277923536960) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 14496825376) (lf 974935) (lf 974935))) (node (node (lf 5838659603) (lf 1026922976333217803) (lf 882809992917844030) (lf 5838659603)) (node (lf 4228341807) (lf 9371900838335818137628) (lf 4228341807) (lf 4228341807)) (node (lf 1745101) (lf 8634085144969901506636) (lf 1745101) (lf 1745101)) (node (lf 3490073) (lf 114362765934666) (lf 3490073) (lf 3490073))) (node (node (lf 12819095703) (lf 1144030862041055243) (lf 12819095703) (lf 12819095703)) (node (lf 125907571875973) (lf 1035947767908483112) (lf 125907571875973) (lf 125907571875973)) (node (lf 59930430971973) (lf 1144042956669141078) (lf 59930430971973) (lf 59930430971973)) (node (lf 3293511) (lf 936849886958714892) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 3441023) (lf 8560027923010472411158) (lf 1089541)) (node (lf 58827831877675) (lf 94560953106456) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 7822338323837052616762) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742765) (lf 90169885884436) (lf 7315742765) (lf 7315742765))) (node (node (lf 7600842271574581133446) (lf 1026906486276390940) (lf 855785095276511268) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 1053968763756265496) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14564368595) (lf 9371981922920320254016) (lf 14564368595) (lf 14564368595)) (node (lf 136905708208312) (lf 96768163708966) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 85232590957989897410068490) (lf 1116998269764829248) (lf 936859785516154954) (lf 85232590957989897410068490)) (node (lf 9371810785588751483038) (lf 9150638988642703196188) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202833862863) (lf 1008922871206690900) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277089) (lf 6272559594774731063308) (lf 3277089) (lf 3277089))) (node (node (lf 106113677910173) (lf 139646433148939) (lf 106113677910173) (lf 106113677910173)) (node (lf 113812943986883) (lf 16643981352) (lf 113812943986883) (lf 113812943986883)) (node (lf 125909249589412) (lf 128657491050586) (lf 125909249589412) (lf 125909249589412)) (node (lf 3490133) (lf 8781695091172493295628) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1237127) (lf 105562176487448) (lf 972881983183503382) (lf 1237127)) (node (lf 8633913991695749628042) (lf 1026926274868150296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449862223) (lf 1116994970223034426) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452495) (lf 91269531746326) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1543675923) (lf 9060401192) (lf 891813892429758502) (lf 1543675923)) (node (lf 4228177943) (lf 1116978477548240924) (lf 4228177943) (lf 4228177943)) (node (lf 136903762026697) (lf 8412697192288196706376) (lf 136903762026697) (lf 136903762026697)) (node (lf 140204310257855) (lf 12349472816) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1279039888305635348) (lf 1144024265575612488) (lf 8781650085962545086532) (lf 1279039888305635348)) (node (lf 4765294659) (lf 12482723880) (lf 4765294659) (lf 4765294659)) (node (lf 15101321425) (lf 9150593983432754987092) (lf 15101321425) (lf 15101321425)) (node (lf 3440941) (lf 7010456379322219577356) (lf 3440941) (lf 3440941))) (node (node (lf 11208532131) (lf 1026943867054456843) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147973) (lf 8633995055385167888428) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805324288199) (lf 139653010145376) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375457) (lf 8559982885914686996500) (lf 3375457) (lf 3375457)))) (node (node (node (lf 80999653353768227677749252) (lf 123154631229464) (lf 7453232287984164061210) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 13690830872) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395921) (lf 9371846814931498893376) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023635) (lf 104463939911706) (lf 2023635) (lf 2023635))) (node (node (lf 1946329107) (lf 981879282806915083) (lf 8560289140584953397286) (lf 1946329107)) (node (lf 11585104751532957843482) (lf 8412580074508629049372) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14967070923) (lf 139651399532616) (lf 14967070923) (lf 14967070923)) (node (lf 3514795) (lf 15973417070) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 116554004594699) (lf 8781650092559614853200) (lf 2214846487)) (node (lf 1613893) (lf 1117004865827602472) (lf 1613893) (lf 1613893)) (node (lf 7181459491) (lf 1035947767908483158) (lf 7181459491) (lf 7181459491)) (node (lf 3359035) (lf 8191102043237306908684) (lf 3359035) (lf 3359035))) (node (node (lf 6778331173) (lf 15301640203) (lf 6778331173) (lf 6778331173)) (node (lf 50032947060803) (lf 1116987273641639980) (lf 50032947060803) (lf 50032947060803)) (node (lf 57731273269289) (lf 10067337238) (lf 57731273269289) (lf 57731273269289)) (node (lf 3457387) (lf 972868788909555732) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 999917874464931860) (lf 1597573)) (node (lf 1035923583015338118) (lf 17046790270) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 136350985551916) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288167125515646877738) (lf 96766418878476) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1302673) (lf 918820090991050763) (lf 118759605141536) (lf 1302673)) (node (lf 16040468655) (lf 1053962166686400536) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 8412697187890150195264) (lf 6107619411) (lf 6107619411)) (node (lf 139654621749478) (lf 93469494558756) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 86871553228934) (lf 12483387450) (lf 999903583229689918) (lf 86871553228934)) (node (lf 8523341855) (lf 10469687324) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 8634103159368411021388) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 130855440597066) (lf 3244315) (lf 3244315))) (node (node (lf 35736342749213) (lf 123154362794070) (lf 35736342749213) (lf 35736342749213)) (node (lf 8412670172896167502018) (lf 1144034160575987752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134568226422340206660) (lf 8412724223781565628506) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3244363) (lf 7305766414088694906892) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483200005) (lf 9059893259) (lf 972868789043773462) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 918828887084204056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758931085) (lf 112162668904506) (lf 13758931085) (lf 13758931085)) (node (lf 13429720636300764741676) (lf 104463537258516) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5435957261) (lf 10469212167) (lf 972881984123027492) (lf 5435957261)) (node (lf 864788446912544912) (lf 1144042956669141016) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564368581) (lf 139650862661696) (lf 14564368581) (lf 14564368581)) (node (lf 1007707) (lf 108862791794726) (lf 1007707) (lf 1007707))) (node (node (lf 120409073901723) (lf 918844284206678088) (lf 122060287705182) (lf 120409073901723)) (node (lf 175926223028272) (lf 918828887084204072) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708908190) (lf 14227783764) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162407) (lf 7453151215494289850380) (lf 3162407) (lf 3162407))) (node (node (lf 123708011454609) (lf 1026940568519524363) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486430125394151096454) (lf 8633913990591875072044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029942616103) (lf 139652607492186) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424599) (lf 6124994653782087483412) (lf 3424599) (lf 3424599)))) (node (node (node (lf 106507) (lf 112159514787864) (lf 8560226081394077073430) (lf 106507)) (node (lf 24741897609229) (lf 1144019866924613656) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 119859250413626) (lf 16040730831) (lf 16040730831)) (node (lf 1076488969238724782) (lf 107762206408726) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10134659219) (lf 125351036780555) (lf 999900283486847014) (lf 10134659219)) (node (lf 170432221659158) (lf 8412490002516081475612) (lf 170432221659158) (lf 170432221659158)) (node (lf 136354476007636) (lf 9371927884122838220872) (lf 136354476007636) (lf 136354476007636)) (node (lf 140204243140798) (lf 14496956464) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 88521223397517) (lf 112159514869836) (lf 972891882009526342) (lf 88521223397517)) (node (lf 6644359235) (lf 1035933474257109032) (lf 6644359235) (lf 6644359235)) (node (lf 123710025113761) (lf 9371972926716181774420) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244337) (lf 8191048000041778364428) (lf 3244337) (lf 3244337))) (node (node (lf 11476983971) (lf 15033491552) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013061) (lf 954857684774584364) (lf 119311039013061) (lf 119311039013061)) (node (lf 9076870068535266394310) (lf 128658162139236) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3514795) (lf 7010483405318030360596) (lf 3514795) (lf 3514795)))) (node (node (node (lf 95118293082253) (lf 126453166161944) (lf 7453250302382673575962) (lf 95118293082253)) (node (lf 96768634470540) (lf 981901273039798296) (lf 96768634470540) (lf 96768634470540)) (node (lf 12396644407632502292496) (lf 8265060184905422045248) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1728691) (lf 114359544709146) (lf 1728691) (lf 1728691))) (node (node (lf 1677893637) (lf 1053936880133685292) (lf 972874287944171562) (lf 1677893637)) (node (lf 105015911211163) (lf 7527172387765978988572) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066955) (lf 8634031101774372962380) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 108864805060676) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 981901276328181844) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 1026937269984591912) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789635) (lf 1035951066443415638) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 7453250294686092181516) (lf 3522875) (lf 3522875))) (node (node (lf 125905692565667) (lf 15436144742) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 8634058105779951190060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500509225) (lf 675621316220600340) (lf 66527500509225) (lf 66527500509225)) (node (lf 3285391) (lf 972874286467776532) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 5903651740395191353366) (lf 1597575)) (node (lf 26940786663461) (lf 85767678558232) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124497688531386436) (lf 7822284280641524072506) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 129207851638955) (lf 108861046964236) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433739) (lf 954848892238331932) (lf 7674701306558673305632) (lf 1433739)) (node (lf 12819226791) (lf 1035951066443415576) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 9371927879724791709760) (lf 14698569923) (lf 14698569923)) (node (lf 25233924214) (lf 108862657576996) (lf 25233924214) (lf 25233924214))) (node (node (lf 1261025489527685140) (lf 954868683447631936) (lf 936856486981271620) (lf 1261025489527685140)) (node (lf 140200686117051) (lf 8412724189696705167388) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690034719) (lf 9150621000632472748108) (lf 53332690034719) (lf 53332690034719)) (node (lf 3375389) (lf 14899937374) (lf 3375389) (lf 3375389))) (node (node (lf 53330676293661) (lf 126452897726550) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172895966150788) (lf 1117015860944044072) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134568226422339960868) (lf 9150593986731289870426) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3457357) (lf 7453376395475658784780) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 85763786211339) (lf 7674638250666331865110) (lf 13221601413)) (node (lf 102815948431523) (lf 11543085080) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 8412670162993851039802) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324271) (lf 114359142055956) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10805715085) (lf 1116978478555529244) (lf 972891879727824932) (lf 10805715085)) (node (lf 105564995944592) (lf 774704900767809564) (lf 105564995944592) (lf 105564995944592)) (node (lf 972894631594852500) (lf 8634031099575349706824) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2089087) (lf 122056931524646) (lf 2089087) (lf 2089087))) (node (node (lf 8043618172539944263818) (lf 981894678989979720) (lf 1071978769453793374) (lf 8043618172539944263818)) (node (lf 106115691389089) (lf 11543085096) (lf 106115691389089) (lf 106115691389089)) (node (lf 1144036915530023070) (lf 8412697198885266473044) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3457321) (lf 6272568601973985820684) (lf 3457321) (lf 3457321))) (node (node (lf 8265006124671624773776) (lf 14630469643) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1646665) (lf 7527172396562072010796) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 9371972933313251541088) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391835) (lf 7305586274501646270484) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1155211) (lf 9060401176) (lf 6272613645666841002010) (lf 1155211)) (node (lf 59926672416805) (lf 981894675969933336) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972615) (lf 125356808634426) (lf 14966972615) (lf 14966972615)) (node (lf 1007735) (lf 14496743446) (lf 1007735) (lf 1007735))) (node (node (lf 10403111059) (lf 327687) (lf 972886382303821862) (lf 10403111059)) (node (lf 16644571321) (lf 9150359765465805717532) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 8486529204579442917448) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 12752191550) (lf 3195139) (lf 3195139))) (node (node (lf 10537361549) (lf 1008918473160097803) (lf 1044953874094161990) (lf 10537361549)) (node (lf 14161584323) (lf 1026930672914726952) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 128657088397396) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424565) (lf 828750301761896460) (lf 3424565) (lf 3424565))) (node (node (lf 15235113123) (lf 1117015861950873696) (lf 15235113123) (lf 15235113123)) (node (lf 8560262142083443769540) (lf 8634031084182186917932) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 128658296356966) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457381) (lf 6125057704176870785044) (lf 3457381) (lf 3457381)))) (node (node (node (lf 112711552966797) (lf 136348502523928) (lf 936849887898239002) (lf 112711552966797)) (node (lf 3288719399) (lf 14227767320) (lf 3288719399) (lf 3288719399)) (node (lf 123709085524113) (lf 112163071557696) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147495) (lf 91270202834976) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771907383428) (lf 1116987274916986924) (lf 936849888971980842) (lf 85771907383428)) (node (lf 104466155389082) (lf 112160655638556) (lf 104466155389082) (lf 104466155389082)) (node (lf 999919527894007962) (lf 13690912844) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162383) (lf 122058944790596) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 1026937269984591883) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115941660810297348) (lf 1144030862041055272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007331) (lf 1035953265466703958) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 8781415867995595816972) (lf 3408193) (lf 3408193))) (node (node (lf 1026915284114751620) (lf 1117019160754192486) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206509461699) (lf 8412724198492798189612) (lf 129206509461699) (lf 129206509461699)) (node (lf 136904835899593) (lf 909811795379175450) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359091) (lf 999900282278887444) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 286731) (lf 3375481) (lf 972885281584218132) (lf 286731)) (node (lf 2751782947) (lf 1144042956669141003) (lf 2751782947) (lf 2751782947)) (node (lf 8634058124478226456714) (lf 125355869110316) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1925227) (lf 1044949471014486096) (lf 1925227) (lf 1925227))) (node (node (lf 139275) (lf 774704900767711243) (lf 828753601639006240) (lf 139275)) (node (lf 7449468971) (lf 126450683002904) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322158224) (lf 8634031095177303195712) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1040503) (lf 108862389141536) (lf 1040503) (lf 1040503))) (node (node (lf 116558702747780) (lf 102260353220619) (lf 118759605272624) (lf 116558702747780)) (node (lf 4362592303) (lf 8486457122796149047324) (lf 4362592303) (lf 4362592303)) (node (lf 1843413) (lf 119860458373196) (lf 1843413) (lf 1843413)) (node (lf 3326223) (lf 122059079008326) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 14227767307) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342661) (lf 136347495612456) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731139264581) (lf 1117019159478976598) (lf 57731139264581) (lf 57731139264581)) (node (lf 3227973) (lf 882806691430170636) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 3359103) (lf 8191075027137100775446) (lf 1597587)) (node (lf 1333122667058085924) (lf 1053928081825431576) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 14027432139) (lf 9150449853951027707962) (lf 14027432139) (lf 14027432139)) (node (lf 1071985919098699946) (lf 82473304375316) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433759) (lf 981870490002604060) (lf 972870989006585892) (lf 1433759)) (node (lf 35737416605737) (lf 1053967664244621336) (lf 35737416605737) (lf 35737416605737)) (node (lf 186922681647124) (lf 8486529200181396406336) (lf 186922681647124) (lf 186922681647124)) (node (lf 136904835801273) (lf 127554355527716) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85231410240267290920763402) (lf 1008911876090232843) (lf 999907981276201030) (lf 85231410240267290920763402)) (node (lf 864796144299262110) (lf 9371972895929856196636) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 105785658223678075989245982) (lf 139651667968076) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178785) (lf 5534689831825006821388) (lf 3178785) (lf 3178785))) (node (node (lf 87046200935750735069642768) (lf 1138774) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98530627489893313900199942) (lf 15435874344) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 127558718603460) (lf 126458467762266) (lf 127558718603460) (lf 127558718603460)) (node (lf 3391829) (lf 8781559983183671934988) (lf 3391829) (lf 3391829)))) (node (node (node (lf 188423) (lf 94567328481304) (lf 999900282413105174) (lf 188423)) (node (lf 6862972516324592599178) (lf 1144016568389681176) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 1026922976333447226) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 84672461881366) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14027202705) (lf 116557292929064) (lf 8781442903887011250214) (lf 14027202705)) (node (lf 2523156) (lf 1026906483658653724) (lf 2523156) (lf 2523156)) (node (lf 12618104419007622332438) (lf 13422477384) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14093884496544365527102) (lf 104465013653546) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 18143888236557) (lf 13422911560) (lf 972891881875308612) (lf 18143888236557)) (node (lf 106115624206496) (lf 954865381221548072) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401457250336) (lf 9371927890719907987540) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309867) (lf 6125012663782550487052) (lf 3309867) (lf 3309867))) (node (node (lf 6644080675) (lf 1144034160575987723) (lf 6644080675) (lf 6644080675)) (node (lf 1477237857751474244) (lf 918828887755554860) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 135805726957799) (lf 9150639026026098540640) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211615) (lf 7010456383720266088468) (lf 3211615) (lf 3211615)))) (node (node (node (lf 42334217707533) (lf 119856096296984) (lf 972865490777276442) (lf 42334217707533)) (node (lf 11068532859376786243596) (lf 981896874993221656) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750412361) (lf 7822320312737077985344) (lf 53331750412361) (lf 53331750412361)) (node (lf 811091) (lf 91269800181786) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 954857684640038923) (lf 8560226090190170095654) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 102265050841116) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844703002650) (lf 9150639012831959007304) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326211) (lf 1769656) (lf 3326211) (lf 3326211))) (node (node (lf 720662262378037388) (lf 13690830859) (lf 8781695125257353756746) (lf 720662262378037388)) (node (lf 14161633475) (lf 1026932871938015272) (lf 14161633475) (lf 14161633475)) (node (lf 6778806307) (lf 9372062998708729348180) (lf 6778806307) (lf 6778806307)) (node (lf 3408183) (lf 828752500785184780) (lf 3408183) (lf 3408183))) (node (node (lf 3020234789) (lf 1035953267949748324) (lf 3020234789) (lf 3020234789)) (node (lf 1044953874766045380) (lf 1035922479141011500) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 57731273498665) (lf 9372063010803357253738) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359083) (lf 972867689397911572) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 8560199058696801173524) (lf 1138821)) (node (lf 6912598055) (lf 16644137080) (lf 6912598055) (lf 6912598055)) (node (lf 44535388921925) (lf 128654404042796) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076604459) (lf 90169349013516) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81605370723245044590002182) (lf 864776894657298443) (lf 891813892027105312) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 1008926169741606936) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 1026926274868330560) (lf 6107603027) (lf 6107603027)) (node (lf 17114800375) (lf 122056528871456) (lf 17114800375) (lf 17114800375))) (node (node (lf 5838725143) (lf 1035930177937129530) (lf 909831590682116158) (lf 5838725143)) (node (lf 4228341791) (lf 981870486714236956) (lf 4228341791) (lf 4228341791)) (node (lf 1745053) (lf 123158993305676) (lf 1745053) (lf 1745053)) (node (lf 3522841) (lf 14497169482) (lf 3522841) (lf 3522841))) (node (node (lf 14966579351) (lf 119855827861590) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 1053962166686400552) (lf 125908377247941) (lf 125908377247941)) (node (lf 59930430971941) (lf 16643981398) (lf 59930430971941) (lf 59930430971941)) (node (lf 3457353) (lf 118759604977676) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409392645) (lf 3473791) (lf 828753600967917590) (lf 1409392645)) (node (lf 58827831894059) (lf 128649974317080) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027432133) (lf 918836584336949306) (lf 14027432133) (lf 14027432133)) (node (lf 7315693645) (lf 91269397528596) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187857) (lf 1035913685531148316) (lf 999900283352629284) (lf 1187857)) (node (lf 11215908654132681310224) (lf 15435874328) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311307530437) (lf 128655746220096) (lf 119311307530437) (lf 119311307530437)) (node (lf 136904768684216) (lf 12349390886) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 102815008792731) (lf 1116998270033264704) (lf 999913478834339920) (lf 102815008792731)) (node (lf 1144019871287591070) (lf 136349911810076) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202833862815) (lf 1026937269984608340) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293473) (lf 828743704692031500) (lf 3293473) (lf 3293473))) (node (node (lf 123708011454623) (lf 139647305891926) (lf 123708011454623) (lf 123708011454623)) (node (lf 127007083520195) (lf 17046683688) (lf 127007083520195) (lf 127007083520195)) (node (lf 127558718357668) (lf 9150639022727563657306) (lf 127558718357668) (lf 127558718357668)) (node (lf 3539285) (lf 5682272796012252938260) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1368199) (lf 105562444922904) (lf 8191210135125922136086) (lf 1368199)) (node (lf 1417261) (lf 1035933474257109016) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 1144016568389910586) (lf 14027448523) (lf 14027448523)) (node (lf 140203773452463) (lf 93468555034646) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1812111379) (lf 119855827861544) (lf 909828290939273254) (lf 1812111379)) (node (lf 7986274327) (lf 1144000075715117084) (lf 7986274327) (lf 7986274327)) (node (lf 136904298930377) (lf 8634058121173113978952) (lf 136904298930377) (lf 136904298930377)) (node (lf 140203773386943) (lf 104465416306736) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1279039888305635340) (lf 954875276826345483) (lf 8781695121958818873412) (lf 1279039888305635340)) (node (lf 5033730115) (lf 1144016568389681192) (lf 5033730115) (lf 5033730115)) (node (lf 15101321377) (lf 8486529211176512684116) (lf 15101321377) (lf 15101321377)) (node (lf 3457325) (lf 7453178237092054122508) (lf 3457325) (lf 3457325))) (node (node (lf 11476967587) (lf 1035951068658057312) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013063) (lf 112161729380396) (lf 119311039013063) (lf 119311039013063)) (node (lf 135805324288167) (lf 9372063005305799114848) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408225) (lf 6125039689778361270292) (lf 3408225) (lf 3408225)))) (node (node (node (lf 81000833945388945089052676) (lf 125353386082328) (lf 828755800259641370) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 1117004865827602456) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750363153) (lf 7822338327135587500096) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023603) (lf 107762474844186) (lf 2023603) (lf 2023603))) (node (node (lf 5704425491) (lf 981879286095626284) (lf 8781650069469870669862) (lf 5704425491)) (node (lf 1414197357163397146) (lf 8633941003393546321948) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 14967070875) (lf 9372062992111659581512) (lf 14967070875) (lf 14967070875)) (node (lf 3547567) (lf 108864402407486) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 116557561380948) (lf 8781695128555888640080) (lf 4228128799)) (node (lf 46734412128323) (lf 116554004594728) (lf 46734412128323) (lf 46734412128323)) (node (lf 106993846205060452603936802) (lf 14630469718) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3391803) (lf 828755799320117260) (lf 3391803) (lf 3391803))) (node (node (lf 6778363941) (lf 15301959780) (lf 6778363941) (lf 6778363941)) (node (lf 58829979623499) (lf 1144008871808516140) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500738633) (lf 13556998218) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506539) (lf 8560036929110215540756) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1044953870738718740) (lf 1138823)) (node (lf 126455045701766) (lf 1144050653854679160) (lf 126455045701766) (lf 126455045701766)) (node (lf 59928820162629) (lf 139649520484396) (lf 59928820162629) (lf 59928820162629)) (node (lf 109412288176132714901618730) (lf 12349177868) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1433745) (lf 918820095219302428) (lf 999900283084193824) (lf 1433745)) (node (lf 11745452199) (lf 14630469656) (lf 11745452199) (lf 11745452199)) (node (lf 6107586627) (lf 8486484164185122619456) (lf 6107586627) (lf 6107586627)) (node (lf 2039929) (lf 96768029491236) (lf 2039929) (lf 2039929))) (node (node (lf 10134634630) (lf 1116994971498381370) (lf 1044939579503476798) (lf 10134634630)) (node (lf 96114251527134608856825886) (lf 8265123215508996046876) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690034775) (lf 125358016593996) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 14497218640) (lf 3277083) (lf 3277083))) (node (node (lf 35736342732825) (lf 123151745466379) (lf 35736342732825) (lf 35736342732825)) (node (lf 7822338331541218279556) (lf 1026943867054456872) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134568226422340206628) (lf 8486511200076538052698) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3293515) (lf 7453340366678639755276) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 9060401163) (lf 8191102048734865047574) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 954857684640038936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 936861435992506508) (lf 9150503897146556252218) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1957999) (lf 107762072190996) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 10470088732) (lf 8560145024297365651492) (lf 3288604689)) (node (lf 105564995961004) (lf 16643981336) (lf 105564995961004) (lf 105564995961004)) (node (lf 14564368533) (lf 9372062987713613070400) (lf 14564368533) (lf 14564368533)) (node (lf 1007675) (lf 111061815083046) (lf 1007675) (lf 1007675))) (node (node (lf 120409073868947) (lf 954873081225707592) (lf 127557845844072) (lf 120409073868947)) (node (lf 175926223028256) (lf 94563771711528) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144037465621479582) (lf 1117009263874195540) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211559) (lf 7674512144379207122956) (lf 3211559) (lf 3211559))) (node (node (lf 864779649745649808) (lf 1035947770123173978) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1035937878814244998) (lf 7527136367765052981292) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273252903) (lf 9372063002007264231514) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490135) (lf 6272568606372032331796) (lf 3490135) (lf 3490135)))) (node (node (node (lf 221195) (lf 116557292929048) (lf 8781587010278994346006) (lf 221195)) (node (lf 59926403964965) (lf 918844280247222296) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893198023) (lf 9371927876426256826426) (lf 13893198023) (lf 13893198023)) (node (lf 1144045712696787118) (lf 108861718052886) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10403094675) (lf 125353654517800) (lf 1044936279760633894) (lf 10403094675)) (node (lf 170432221462550) (lf 8486276978811053899804) (lf 170432221462550) (lf 170432221462550)) (node (lf 136354006204616) (lf 123158724870216) (lf 136354006204616) (lf 136354006204616)) (node (lf 140203706269886) (lf 122057602613296) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10805813403) (lf 981896874993221643) (lf 8191291226307494019142) (lf 10805813403)) (node (lf 6644392003) (lf 12885426216) (lf 6644392003) (lf 6644392003)) (node (lf 15101272273) (lf 126458065109076) (lf 15101272273) (lf 15101272273)) (node (lf 3309873) (lf 8781343810401557757964) (lf 3309873) (lf 3309873))) (node (node (lf 12013854883) (lf 15033171979) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035269) (lf 8043735273822407524396) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266394278) (lf 9371999957110039068772) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195235) (lf 7453205263087864905748) (lf 3195235) (lf 3195235)))) (node (node (node (lf 112711552868493) (lf 1105944) (lf 7674611231267590848538) (lf 112711552868493)) (node (lf 95119165653132) (lf 1026937269984591896) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912858317001) (lf 8412634137495366893632) (lf 114912858317001) (lf 114912858317001)) (node (lf 135255098540210) (lf 14496776218) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5704458261) (lf 11543085063) (lf 855785095679164458) (lf 5704458261)) (node (lf 102816351084699) (lf 7822320292945868685340) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066907) (lf 116561923440716) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 111063828348996) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 1008922873824018516) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 1053958868151468072) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 15033172054) (lf 15369789603) (lf 15369789603)) (node (lf 3277119) (lf 7674611223571009454092) (lf 3277119) (lf 3277119))) (node (node (lf 125905692565637) (lf 15435874315) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206509478091) (lf 119858310889516) (lf 129206509478091) (lf 129206509478091)) (node (lf 136904835916005) (lf 693635714730115092) (lf 136904835916005) (lf 136904835916005)) (node (lf 3309935) (lf 855785094202769428) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 828747003898052630) (lf 1204363)) (node (lf 57727112241189) (lf 981870486713761816) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124497688531386380) (lf 864793388808405050) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 130857656139978) (lf 111060070252556) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695883) (lf 85770967367708) (lf 828753601907441700) (lf 1695883)) (node (lf 16040452263) (lf 1053965465221333016) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 8412724209487914467392) (lf 14698569875) (lf 14698569875)) (node (lf 25233924200) (lf 111061680865316) (lf 25233924200) (lf 25233924200))) (node (node (lf 153933305790484) (lf 105562176667712) (lf 118760410644548) (lf 153933305790484)) (node (lf 140200686117039) (lf 8634085118581622439964) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690001999) (lf 128656551526476) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391773) (lf 15571026024) (lf 3391773) (lf 3391773))) (node (node (lf 35736342700049) (lf 126453166162006) (lf 35736342700049) (lf 35736342700049)) (node (lf 8412670172896167501956) (lf 1053967664244621352) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108474425541) (lf 9371954915616207143002) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490125) (lf 8191246158425383026700) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074183301) (lf 85771235328024) (lf 882806692101259286) (lf 11074183301)) (node (lf 129204227498147) (lf 864793387331960856) (lf 129204227498147) (lf 129204227498147)) (node (lf 6376005711) (lf 8634031091878768312378) (lf 6376005711) (lf 6376005711)) (node (lf 13503516619794991923246) (lf 14496727060) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11879456909) (lf 1144000075715018763) (lf 999917875538673700) (lf 11879456909)) (node (lf 12550824099) (lf 864776894657396764) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470535) (lf 116561655005256) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826438225983) (lf 127554489745446) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8043618171440365453450) (lf 1008916276754251848) (lf 1071984267011932264) (lf 8043618171440365453450)) (node (lf 106115691323553) (lf 1116987273641295912) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 8486484175180238897236) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 7010438364923710062604) (lf 3162411) (lf 3162411))) (node (node (lf 1008911880453079184) (lf 14630871130) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120453701) (lf 8412616112101741101100) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798886) (lf 126458870415456) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440987) (lf 972859992816402452) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1269899) (lf 5771558923) (lf 828750302701420570) (lf 1269899)) (node (lf 59926403915789) (lf 1026930672914726936) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 126456320278586) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 122055857782806) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 1105960) (lf 8191246172719034187814) (lf 12013723795)) (node (lf 2031801) (lf 7084387479601361141788) (lf 2031801) (lf 2031801)) (node (lf 52232909905995) (lf 125357748158536) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227907) (lf 13154844740) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 1008918476045942860) (lf 8560289158177139441734) (lf 88521223348365)) (node (lf 15235326147) (lf 13422362664) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976446263456) (lf 9150639019429028773972) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3473717) (lf 7010483400919983849484) (lf 3473717) (lf 3473717))) (node (node (lf 8338730055520019054755) (lf 1117015860944044043) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 972891882211819716) (lf 116559775957036) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 9076870067985174806694) (lf 136354877866086) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506533) (lf 828752501322055700) (lf 3506533) (lf 3506533)))) (node (node (node (lf 6346382602072256233604) (lf 139646432641031) (lf 118759605092378) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 1144030862041055256) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322191048) (lf 9371864829330008408128) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147479) (lf 96767761055776) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 1144008872681259052) (lf 118759605223466) (lf 954848892909928580)) (node (lf 102816283967642) (lf 9150503880653881835548) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843419) (lf 1117004865827684428) (lf 1843419) (lf 1843419)) (node (lf 3211535) (lf 127556503011396) (lf 3211535) (lf 3211535))) (node (node (lf 10805829787) (lf 1035944471588290644) (lf 10805829787) (lf 10805829787)) (node (lf 125907571876035) (lf 119852807929896) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772442819) (lf 1053967664244621398) (lf 15772442819) (lf 15772442819)) (node (lf 3440961) (lf 828759097855049740) (lf 3440961) (lf 3440961))) (node (node (lf 125355399856260) (lf 1144040758250029158) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314800843) (lf 8634085127377715462188) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355080093924) (lf 101165808181280) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391859) (lf 1071957876316946452) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 286739) (lf 3408249) (lf 8191237155624174780436) (lf 286739)) (node (lf 3154452519) (lf 1144042957541720170) (lf 3154452519) (lf 3154452519)) (node (lf 8634058123378647646346) (lf 9150611975841031946284) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61030211084363) (lf 81373255860236) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 253969) (lf 774704907143184412) (lf 7453250305681208459296) (lf 253969)) (node (lf 4228243495) (lf 128649974693912) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229187940496) (lf 116561118134336) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986798679) (lf 111061412429856) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 102263910219834) (lf 1044936280431722544) (lf 1237015)) (node (lf 4362592287) (lf 8634031075386093895708) (lf 4362592287) (lf 4362592287)) (node (lf 1843405) (lf 9150566957436944203852) (lf 1843405) (lf 1843405)) (node (lf 3227927) (lf 127556637229126) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 14228217940) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 139646433148968) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930162520133) (lf 1144040757645852758) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211591) (lf 891813890684928012) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 3383707) (lf 7674584207470803320854) (lf 1597603)) (node (lf 1333122667527872548) (lf 10469212184) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 114912724082829) (lf 109963645616186) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742821) (lf 84672327663636) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695903) (lf 1008892084880637963) (lf 828759099465662500) (lf 1695903)) (node (lf 91880723694654925561987088) (lf 15301640216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531270608053633044) (lf 8634103152771341254720) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905708339416) (lf 130852890460196) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 85232590831888008332066826) (lf 1035933476472012864) (lf 1044943977549987910) (lf 85232590831888008332066826)) (node (lf 1144019871287689390) (lf 126454307012636) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 123710025195727) (lf 9372062994310682837068) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211553) (lf 6051198665889813790732) (lf 3211553) (lf 3211553))) (node (node (lf 87046201075363972919820304) (lf 136348502523990) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217785703672605851654) (lf 15704342568) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127558718603428) (lf 9150621008329054142554) (lf 127558718603428) (lf 127558718603428)) (node (lf 3424597) (lf 972891878117212172) (lf 3424597) (lf 3424597)))) (node (node (node (lf 319495) (lf 102263641554968) (lf 1044936278686892054) (lf 319495)) (node (lf 8633859947400709554314) (lf 981890277923356696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 1053944574500323386) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485263) (lf 87970996813846) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 936845490254913676) (lf 116553870016523) (lf 855785095410728998) (lf 936845490254913676)) (node (lf 20669825044) (lf 1053928081825529884) (lf 20669825044) (lf 20669825044)) (node (lf 123709622493385) (lf 1144024264971305032) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310388959) (lf 108863060230186) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15944730714125) (lf 1117002666804314119) (lf 8560226106682844512324) (lf 15944730714125)) (node (lf 106115221553312) (lf 1026922976333217832) (lf 106115221553312) (lf 106115221553312)) (node (lf 193520556703776) (lf 8634085149367948017748) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326251) (lf 6272586616372495335436) (lf 3326251) (lf 3326251))) (node (node (lf 2886000675) (lf 1144034161448697946) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614661) (lf 8265060173910305767468) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407277777095) (lf 9371999954911015813216) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244383) (lf 7674539170375017906196) (lf 3244383) (lf 3244383)))) (node (node (node (lf 42333143932933) (lf 123154362794008) (lf 7453223280784909303834) (lf 42333143932933)) (node (lf 97318390292645) (lf 1026932871938015256) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 8412616123096857378880) (lf 53331750395977) (lf 53331750395977)) (node (lf 1666398940256026706) (lf 96767358402586) (lf 1666398940256026706) (lf 1666398940256026706))) (node (node (lf 1220629) (lf 954857688331354156) (lf 8781587019075087368230) (lf 1220629)) (node (lf 1414197357364863018) (lf 9150422815860589019164) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 12765696389844702937114) (lf 9371999941716876279880) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3350935) (lf 14899675230) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 1144026463994478603) (lf 999917878491463760) (lf 1302559)) (node (lf 15235375299) (lf 1053954470104891432) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 1008926169741606998) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 972867688861040652) (lf 3424567) (lf 3424567))) (node (node (lf 55528357437477) (lf 1053967664244621323) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 1053936877918928940) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 139654620758136) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391851) (lf 6494001592850987663380) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 8781559987581718446100) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 17046757502) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 9150638997438796218412) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133265261609034) (lf 91268860657676) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1187979) (lf 900805696441352220) (lf 909828290536620064) (lf 1187979)) (node (lf 11879702695) (lf 1026940568519524376) (lf 11879702695) (lf 11879702695)) (node (lf 5704933443) (lf 12885606464) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 127554087092256) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517438318590189256710) (lf 1053944576715079738) (lf 936853188446388286) (lf 84023517438318590189256710)) (node (lf 8523341883) (lf 1008892084881113116) (lf 8523341883) (lf 8523341883)) (node (lf 1679517) (lf 9150593979034708475980) (lf 1679517) (lf 1679517)) (node (lf 3162395) (lf 122059347443786) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 119852807929867) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 14630469672) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 17046683734) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490121) (lf 1044936278015803404) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 7305658333195195957270) (lf 2483134469)) (node (lf 58827831861283) (lf 327704) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724033677) (lf 8043699252721969889338) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693613) (lf 96766955749396) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731789) (lf 1053928081825431563) (lf 1044936279626416164) (lf 2214731789)) (node (lf 106114751783085) (lf 1144040757645852696) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916741) (lf 9371999937318829768768) (lf 14295916741) (lf 14295916741)) (node (lf 1040507) (lf 104464745218086) (lf 1040507) (lf 1040507))) (node (node (lf 102814874558611) (lf 1144019867529101376) (lf 1044949475108126800) (lf 102814874558611)) (node (lf 1144019321196232862) (lf 139648446742556) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140202699612367) (lf 1035944469373567060) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326241) (lf 7010429357724455305228) (lf 3326241) (lf 3326241))) (node (node (lf 106113677893777) (lf 1008926169741606923) (lf 106113677893777) (lf 106113677893777)) (node (lf 127007486189767) (lf 1144050653250650152) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 9371999951612480929882) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 5903633724897170210836) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1630343) (lf 109960223064088) (lf 7674728322658879438870) (lf 1630343)) (node (lf 26941055131685) (lf 1053947873035026456) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 8412697184591615311930) (lf 14027448519) (lf 14027448519)) (node (lf 1144045712696983758) (lf 12349259798) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1812127763) (lf 119856096297000) (lf 936849888703545382) (lf 1812127763)) (node (lf 170428463366166) (lf 7822194192156302082076) (lf 170428463366166) (lf 170428463366166)) (node (lf 1117015867454554312) (lf 119860189937736) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 140204243271902) (lf 108863462883376) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1279038238836817932) (lf 954875280517398604) (lf 8191264204709729747014) (lf 1279038238836817932)) (node (lf 5033746499) (lf 954868679756480552) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179345) (lf 8634103163766457532500) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178801) (lf 7674539165976971395084) (lf 3178801) (lf 3178801))) (node (node (lf 12013838499) (lf 1053965467167572064) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035271) (lf 9150503889449974857772) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608413863) (lf 126459138850916) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440993) (lf 6272613642368306118676) (lf 3440993) (lf 3440993)))) (node (node (node (lf 81000834017446539126980612) (lf 125351036649483) (lf 7231889373497756303386) (lf 81000834017446539126980612)) (node (lf 96768634470564) (lf 1144026463994478616) (lf 96768634470564) (lf 96768634470564)) (node (lf 101553310987325458780586000) (lf 918839882871832640) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 108861986488346) (lf 1859795) (lf 1859795))) (node (node (lf 1946361877) (lf 1026915282369413164) (lf 828759099868315690) (lf 1946361877)) (node (lf 105015911276715) (lf 105563585773596) (lf 105015911276715) (lf 105015911276715)) (node (lf 14698569931) (lf 954875276960628812) (lf 14698569931) (lf 14698569931)) (node (lf 3383707) (lf 111063425695806) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 981901276059746388) (lf 8781695136252470034526) (lf 6375612447)) (node (lf 55530505150531) (lf 981901273039798312) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504023779) (lf 1144034160575987798) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 7010528436916257636364) (lf 3440955) (lf 3440955))) (node (node (lf 6778298373) (lf 1144039658134208523) (lf 6778298373) (lf 6778298373)) (node (lf 99739700883462732043010058) (lf 8412697176895033917484) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500738601) (lf 666609718919331852) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178861) (lf 7674611227969055965204) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 8560289130689348747284) (lf 1204359)) (node (lf 126455515504774) (lf 774704900767711256) (lf 126455515504774) (lf 126455515504774)) (node (lf 44535388872717) (lf 7379562422871689527354) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962059) (lf 104463000387596) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695889) (lf 954848891969896476) (lf 1044936279357980704) (lf 1695889)) (node (lf 12819226795) (lf 1144034160575987736) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 8634058116775067467840) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161192) (lf 12349374500) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10604437638) (lf 900825487650652224) (lf 1071961177267748926) (lf 10604437638)) (node (lf 106115691405487) (lf 119857237147676) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034767) (lf 9371972922318135263308) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 122059750096976) (lf 3293467) (lf 3293467))) (node (node (lf 53328528777241) (lf 123154631229526) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412634141899923931268) (lf 1035951066443415592) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134550210374361710628) (lf 8634085152666482901082) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3342667) (lf 8191210129628363997196) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000375941) (lf 136348770959367) (lf 828755799991205910) (lf 10000375941)) (node (lf 102816082665643) (lf 981879282806915096) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 9371864826031473524794) (lf 1695823) (lf 1695823)) (node (lf 69826438324327) (lf 108861583835156) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436088337) (lf 10469212171) (lf 7674728330355460833316) (lf 5436088337)) (node (lf 97318457409680) (lf 17046683672) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307415701) (lf 112163608428616) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007725) (lf 114360350015526) (lf 1007725) (lf 1007725))) (node (node (lf 6862900449933387776138) (lf 109960223178824) (lf 130856380727406) (lf 6862900449933387776138)) (node (lf 175926222913568) (lf 1008900880973791272) (lf 175926222913568) (lf 175926222913568)) (node (lf 9371954918371161129118) (lf 1144030862041071700) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309863) (lf 972858892767887372) (lf 3309863) (lf 3309863))) (node (node (lf 1008894837821505680) (lf 1053962166686400523) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035941177416278150) (lf 7822284272944942678060) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 56631493189671) (lf 8486529217773582450784) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539287) (lf 828744804740546580) (lf 3539287) (lf 3539287)))) (node (node (node (lf 352267) (lf 116553869885451) (lf 999917874599149590) (lf 352267)) (node (lf 59926403964941) (lf 954873077803057176) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972619) (lf 123157785346106) (lf 14966972619) (lf 14966972619)) (node (lf 1144045712428351662) (lf 111060741341206) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12013707411) (lf 126452897726504) (lf 1071957877524906022) (lf 12013707411)) (node (lf 1573049) (lf 8633850931400998748188) (lf 1573049) (lf 1573049)) (node (lf 136354476007624) (lf 9150593976835685220424) (lf 136354476007624) (lf 136354476007624)) (node (lf 1148553160883421374) (lf 127555160834096) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 86322065875085) (lf 981896878281670732) (lf 8560226107782356140102) (lf 86322065875085)) (node (lf 13356277955) (lf 1116998268757737512) (lf 13356277955) (lf 13356277955)) (node (lf 15101272225) (lf 9150621005030519259220) (lf 15101272225) (lf 15101272225)) (node (lf 3375413) (lf 6125039685380314759180) (lf 3375413) (lf 3375413))) (node (node (lf 15235080355) (lf 15033524320) (lf 15235080355) (lf 15235080355)) (node (lf 128107668906181) (lf 8412670155297269645356) (lf 128107668906181) (lf 128107668906181)) (node (lf 8781695141208057757862) (lf 136354743648356) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391845) (lf 7674566191972782178324) (lf 3391845) (lf 3391845)))) (node (node (node (lf 95118293049477) (lf 196619) (lf 7453277323980437848090) (lf 95118293049477)) (node (lf 96768634421388) (lf 1035944469373550616) (lf 96768634421388) (lf 96768634421388)) (node (lf 123709085573321) (lf 8486421113790339317824) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023543) (lf 127553684439066) (lf 2023543) (lf 2023543))) (node (node (lf 5704491029) (lf 11543085067) (lf 882806693443436586) (lf 5704491029)) (node (lf 104466155454634) (lf 109961632350236) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610245001371) (lf 9150539935839179931724) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 114362363281476) (lf 3260685) (lf 3260685))) (node (node (lf 4228112407) (lf 1008922874092453972) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 14227767336) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772475619) (lf 1117015860944044118) (lf 15772475619) (lf 15772475619)) (node (lf 3350935) (lf 972870987395973132) (lf 3350935) (lf 3350935))) (node (node (lf 94569074278532) (lf 15436177510) (lf 94569074278532) (lf 94569074278532)) (node (lf 129206375243971) (lf 9150566939844758159404) (lf 129206375243971) (lf 129206375243971)) (node (lf 128108608659657) (lf 720657312494387220) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342703) (lf 909828289731313684) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1335435) (lf 3473789) (lf 7010456384819777716246) (lf 1335435)) (node (lf 57727649128487) (lf 1008892084880637976) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124496039062568972) (lf 8265006138411358617658) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130857656139946) (lf 114358605185036) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1302663) (lf 85767678558219) (lf 972868789983297572) (lf 1302663)) (node (lf 16040583343) (lf 15033171992) (lf 16040583343) (lf 16040583343)) (node (lf 981901281160872082) (lf 8634085138372831739968) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136905775456473) (lf 114360215797796) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 153933775577108) (lf 105558888153099) (lf 999906881764573252) (lf 153933775577108)) (node (lf 140200686117023) (lf 123155772080156) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825498701911) (lf 9150639015030982262860) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440925) (lf 127558247841886) (lf 3440925) (lf 3440925))) (node (node (lf 53330676293657) (lf 128652189450326) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630279) (lf 15301640232) (lf 1630279) (lf 1630279)) (node (lf 128108474425509) (lf 8634103167064992415834) (lf 128108474425509) (lf 128108474425509)) (node (lf 3178833) (lf 8781541968785162420236) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221666949) (lf 9060024344) (lf 891813891356016662) (lf 13221666949)) (node (lf 129205167038635) (lf 1026922976333217816) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449747535) (lf 116560715481146) (lf 7449747535) (lf 7449747535)) (node (lf 110621361574202983892762670) (lf 122055723565076) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14026940557) (lf 105562176487464) (lf 8781695104366632828964) (lf 14026940557)) (node (lf 12550824083) (lf 918820090991149084) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 9150539933640156676168) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902529118) (lf 130853024677926) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8043618172539877081226) (lf 1026930675263766600) (lf 972886383914434622) (lf 8043618172539877081226)) (node (lf 106115288670369) (lf 1144008871808172072) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332689952801) (lf 8634058127770183745620) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 7231799293808627335180) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453062800) (lf 1117012562409111559) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57729259987013) (lf 109962706092076) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777123) (lf 9150621011627589025888) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473755) (lf 6125012668180596998164) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1400971) (lf 9328836632) (lf 7010483408616565243930) (lf 1400971)) (node (lf 11068262641749675245580) (lf 13422362648) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040845519) (lf 9371981919621785370682) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 127553416003606) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 327691) (lf 8781559997477323096102) (lf 14161207443)) (node (lf 16644571321) (lf 837755298369716252) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 9150611991234194735176) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 13289062470) (lf 3260675) (lf 3260675))) (node (node (lf 10805813397) (lf 1026932874555457612) (lf 8781650087062056714310) (lf 10805813397)) (node (lf 13624729795) (lf 954875276826345512) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 9371999948313946046548) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 7453205258689818394636) (lf 3506485) (lf 3506485))) (node (node (lf 1351717) (lf 1144037459715145824) (lf 1351717) (lf 1351717)) (node (lf 1044949476249747652) (lf 9150539918246993887276) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1908841) (lf 139653412798566) (lf 1908841) (lf 1908841)) (node (lf 3539301) (lf 7010501419716539875348) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7526974222789667537028) (lf 139647037456408) (lf 999900282681540634) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 119852807929880) (lf 7449485359) (lf 7449485359)) (node (lf 8265082710607389065360) (lf 954868679890862144) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 991351) (lf 12349341728) (lf 991351) (lf 991351))) (node (node (lf 116558702747794) (lf 918836583665713163) (lf 8781695107665167712298) (lf 116558702747794)) (node (lf 1564735) (lf 954848888681562140) (lf 1564735) (lf 1564735)) (node (lf 1794261) (lf 1144026463994560588) (lf 1794261) (lf 1794261)) (node (lf 3244303) (lf 111063962566726) (lf 3244303) (lf 3244303))) (node (node (lf 10805829783) (lf 1053958868151468043) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 123151745466408) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442787) (lf 15301640278) (lf 15772442787) (lf 15772442787)) (node (lf 3506497) (lf 7453277316283856453644) (lf 3506497) (lf 3506497))) (node (node (lf 1026915284114751620) (lf 15704342539) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314768067) (lf 123156845821996) (lf 129207314768067) (lf 129207314768067)) (node (lf 128108541542600) (lf 792723702625468452) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424627) (lf 7305793440084505690132) (lf 3424627) (lf 3424627)))))))
set_option maxRecDepth 524288 in
private def p30083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c0b982e525b20492388c0570e561c9c3f988150e861c4495a508f85ae423a96fceef219a3ad296ecee106620b5a96dc1830aa206da1dcc04f07714b6638a8234a5af1a9426b527d8aa2060c29c4715a4fa1c52866c2cb1cad410686682cb20814b5628f8be08f2f1ddc3cb52d38de21c3e409870ea5a302f415c52cf804a0e6a966c17f01554b2e04980970a751cfe39f8234a5931a148c752c789c2463a380c45b0bb90236380808ca58b124c8ca52c3818a491622880aa95bb491403746fb86122b72238c08d08e21bea960c14103691e4640a8790a57f017c14680aa880b018420252bd818206da95dc33f03691d560468755021d10260308408a5732e945d3863717594ade04b80a9056d4ad611a800702494ace345918ea5474a8c18a52b185321952957c55b09091c16382808ca55b093415b52ab8126029415b52a98df60232100c201041d1ff640d87fd0ccd4a9e0848c4ca54b00f407d52a386620ae23bac7f30ee948ae046922b035148be05282b88db70024046922f0db54a863e48744a467017c919529f81a64a6a94ec04b02294a6e025818d02254a4e02580d325251e164018784a5330734139529781a6497a94ac04b252705fc089529186720ae2922d24501194a3e01c826b251b07340fb46fd8dfa0232918c2e5011a48c4092528b8d2a0b72118c2e504614a26249851509c94a1e28a8dbaa50b061c148832aa4f7029493d528380ae08c2940c2a5066d49fe414876d90361db293ec7f30e8549ee04982b8a4f31d143e486f8a4ef02f413682b2a497016c05e826d249549d63bc877c8dcf1b9c3d04b07a4ea03bc07a8b06a4eb29e407b8a2484230a3c10846998d3249ce35c880710362062111c22324e31d7439dc7f90e7549be025926d81a60452935c48d242d1bae37587aaa4d3121c2a152678cf21a628e0c8290f77206c3dd4809879e12023d2cab31526148c543477990162022381c70301191cf640d87a4854f1cf48e082a68ed70ccc3bc876a8d871a0c28f86c2a4cb061c1975263861e0ba2412c827104a483a930c4530155497e025818b02214976119873f811a48bc39f525b90261cf292cc18b022f012c08b42ad86620ab292bc2c323f60ba292ac8270ed5494e16192518f3e1a623a8c73f0ea20aa2379c8150de51d3e3a782a8a31f199c35c918f0ff5493e37786c2a49b1bbc907524b807201f2920c057008e071c92082330e6b1cd4924c8150e7d491e0239240a48b1bec40986f0a48702c412c82a88dcf023437387048dff1bfc046478990061e22920c1c7041d05760ae81b48ea320543a8523f80c21134055470790061c1a3aac70710061bfa155c08d0e060aac371c6e30ea948f601c81f6a4770a6c91cc04d042148de3f98714a46b20543885233839a092a918c711245f205437e522ba4561c9209dc05d02751cde3718736a45b20a43f3c81b0fcd080639b808d0dc61c0a0fcc1f90022080209fc05d01b604fa3a7c08d0e9e48ae40986faa453013414d81cb0421489e25b8100a44b460c34b5223809e0d5c1da52218026009c0fb521f8d02461636086ef904a1bbc40bc8170d711da602e813e865319e48c243278652029419346ed8dda1da28fdd1fb0ed548760ea81d70ce940ce1049032a437132c90cc5f90d4d485e25292158f561a6c375c6eb101d484e0cb8542a423048c0a5520f8cf247fa8f4d1e90ed51e7e403875990361d62374c8090dd21df419946d985420cca238c6d90f3e11c2906c68707461302905c0a90a711de63778778a4131a143615207833e0cd2902c7790ec7209c3b152038f4a206c3e6520183360cd28ffc6af0d851d6e3ad83350dd21df28fec82523f7209c3ab51f9858a46de35c91b70eb547de08482d2a3eb082416847ff8ffe199a8f9c71f0f4f202c3d347b98f72209c38d51f18d1a1b428f7c0c3068d1c2e375870aa3db1f043e98770a3d7209c3dc51e9904e20128f3c6e90ece0b4a8f2c4c123c71e8c3d7c8270f5d478617c82fb057a091a8efc71f23bb202c3ad51db804600942c051d98d16042426151d7852e09128eac541090f202440587ce88fb11f404b8486a3a71a1418482d0a3a3122c25151cf801e00941ca51cd86360be28e5c505037206dc0c08340a393035c07d519b86be466a8e3c06108aa0d7c20451c59e2a0f0478151c381f6008c0fe473385521ccc8e0c8130e9d46fe04980970a6546f622d818d0a6546ee04b80a7036d0ec602783b08b9717042e58674a3731ae43ec91b7901620728dac1cf03a219d28d9c04f08aa0ec28d8c68d0a6146be02786a70d1e0ee28d6c6a509b146ae22f80aaa353060c29941bf8122027c0dd41b9837e024c0dc51a7899a1ab28d2c68d0d55468e2288484a3430ae405281baa33f030419f82b8a33b0a4c32b519b80c211542005199830615340db442380c20d642114535889e013c1e38357076514c629a80a70a61108e211844d0801465e35c83331032206c3bd51958d660fb4314919389c6464635c87b9231f209c40b518d83a609123ebc81b0fad462e35c874d0ff2207a8c4c6b307da13a28c3c47708f602aa8c2c6990d82460e4029181904e20928bfc67d0d3545f60718138a2f717cc34e51798cfe1a6a24cc497093200a28bbc62b174d45d635a830105cd08660e98295043145ce35985150926138a8b8c2090445) (ReplayFast.packedGroup 6 0x3a7401c81150ea202fc0b1843100fd1d4671c92ef04f239c471c8143019a02d474e8039017e015c9728233049a10c404047259d6a071c02380c90ea202540498097015a02ec156821b043e3a747388f0b1d0e3c4401c87251c72058c7bf472582d209e40a180cd0e2a0b8c95a827900ae208411982a503461c943c1843b087e10f477f8f131e1e171c3668656a5af0d5c1ca52a9804e0e5a3a8ceb5038e011c13c805700b60324156821b043e3a747388f0b1e2200e408a8169017249b43c187030e4a4a84119824d054a01f404081410816069c238853d07764b5c78642ad855a39c2399c733041d1cb614f8656855b045475a80c90e5a02540498097017e3c2c05a8169038e011c13c80570ea21c0c95086e3046a0b8c15683248ea310f421f8f0f1e261b3429d84fd0a711cb60648eb5022a1cb405a875125523a72936c437087a10ec21f8f0f1dfe3c4c0c7804f24d94b960b48743249248dc39586fd024e069421b84db0a2e14f478792e1831e14ca410c74324921cac37e81a3087a10fc972472d82d2071c13c8821012638e40a180cd0e2a0b8c39692b582324ad2396c093012a02d40b483250662068c049809504f21cb439286e3055a4b82410c8211c724bbe08c92eda4b2395a410c1c704f24bb4119824f049a208474e52ed816a05a4023827900ae1d0c92492370e561bf471c8143019a04440d2812703460b8c28b8331064e3c3c366862114594b967878f1306621b3419341159d6a032408a8e87043e3b84788833b05c21a9478652e386ae0ee2970c1c724b608d496fc2e306494aa60b192a88e2b049438a8234a55300e403f850b0209498e28481b4a11f1b943ab41159d6a071c02b80c924c604547af82510162423a08ac11501624a247c44115838e015c70e82510229498e74380c92552498a96ec1bd25b3156c78652b5822e395a08ad2dd02294aa605c8f0b015a3b840c0833b0ab206f294ac44f07714a2619d82d6a11f0454198908e8ea3071c13c824f0ea1498e75a80bb24c609341278e9d0072058403e52798d9a0a7c196526d853e02aa931c1c724af09e43a8524f8f6a199a7bfc8031efe03ec2cf80d90cea1a8416e524da3d6145c271524180d649e4119521b818606da904c6b90f020cd28ebc50703750d761ae835b0ce9472e16891c98ec61d5a8e1c279049e070c3a8c751046546ce37786bea343051c40f518d90021f442a0517d8a1a040256ec0c308fd209e20d879d1001208e1dd84d6904300e4040850f00f9207e0668814822b09e408a481d85064b6240dc05315b90806023820090331abc927481585064ad2118c0570461204e357924c901714348e54803807a470a3ffc0c123411fee14092408ff31ad492b47f78d6a498a194c6af06511fd635792088c2b1ac430a46138d62184a308c6b10c21183e358860e89cf1acc27344e38d66138a092c055024901be029806e8467015c119412780aa049a095c05502550e9e02483a680d7014c03543f180b20fc21d2c04907490ea602483a882530154094420f808e083a087c045021d0fbe02c83ee80db014c036407180a601c211ac05704690fce02c83f28d7f1abc35f42e78d6a0b9a274c6b309d1139635984e485db1ad417642eb8d6a0baa174c6b505d11b0635786c08d8b1abc36247f390161ffa3d9c80b0f651d9e40587668fb3202c3ec47d390361fea3ccc81b0f311d2640d87488e3b206c38e46dd90061b72398c8030e611e0e40992a88f031e0c3c047738f061dca3b0c7830ec11c8e3c187228e1b1e0c38647d18fa61f423e0c7d30f811ed63e987b48f571f4c3d5479d8fa61e723c7c7d30f1d1c863e987208fd71fe43f547e38ff21f8a3cdc7f90f351e363fc878c8fb71fe43ed46e5904e1b923f2c8270fc91dde3bb87f68f431ddc3d047c98f921fd2395c7f30e5515b640a856c8d73208c35c480190421ae23fdc8190d711fbe40f86b88fab207435c46679002199a372c7fb0ccd18ce3f786328adb1f542b640098dca0022370c6e100111b7e36f80088dbb1b74004411182d20442108c04d042143c635992888d871abc36150c38d1e486a7f8c05f23ad3dfe01e91c888030184200408380b6020a040c05b0101100e0308402880f01842034215809a0852109c04d0425085e02682168497017c125424580be0912123c05f048d1d1602f918c8493017c12443b3809e0eca03fc05b00fd01f602d807c8227012c089471780ba45f209cc05d027104de02e8136827b017409e43b5809e0ed21dbc04f076d0a9e1af91b28433013410c40c981923bba08ac2a70465032696f80c9022a41dc86190f11efe01540b9828705ca071c11a87450f921c5c97192951fe104569738e711d6a0454764427d8ae60da208ac27d0096071c9708114a11338e40a38e1c81934b7c9369077218643c402a817305ca0a1c0e382350e8a1f2438b80c91fe34224088926f1fe1044602a80cd02860492064c04b02fe044400780c925c949b69368ec8a5d315f4014474d8eba1fe43a6526da5be4ba475a8e7100964bb49368e38a5db09f40e380cd256a4bae0a18e86a5cb02ec02d92b502824b92974d2df25cf05fc08b52e580fe141c0db52e380aa03240698125028e3fc2970c0c901a64ad4970814502863cca970cf5f028e3f5296cc05705ca08d43a287c90df24ad4001806aa56b)) (q (ReplayFast.packedGroup 6 0x16402b8ec8a1031b4c36882f70532117c329504da4e61a6a820c05500a640860cd814ca03f43c47cdcf0f0f793c4e0c883429e1f1de434d4ec98ac6184a743c48d09d1207e02d80bb01551dd600781f68e870d5c1e483b08347068c950806a8e2b00ec03f4711807a07f2387c71102e21c3a388c711203e05e4840471182ee05cc0bd90208e1f05d40b9904c862b1bcc3c342358306030c92241b58aee18720cecfa50b723e6a068c29308a6194a064c05d0a5614a405580170271031e2bb865481130a040e3924080df02cc018841700dd000e0018ec8810f02a424040039ce202240688eb50006031c06481b51dc2021c14081c71d0e06743878e57252e034c77782e5046a1d0c3ba83150d76044c05280a7031a3c3c35e92f11e251c3e16582b31ddd06d614081c70e21032604480d1036a3a1a044cee11ce2031c19f80d1015a03240448eb5018e0cfc72b87150e1d02260688089036b02dc78540899d0e06d40688eb5018e3b84056833f1cae3c2c0598e1d01121c3a0dace8701a23ad40638ee1015a0cfc91781b48e1f0b2c77741b5815a1c3c05681c7067e06d40a0881e903b15fc974473f89b614ca2c0c4510a7104a62c08674819305fc06440d19d6a0a040e38003018e03447388e870e223b847388129018a1cfc97b8eee8e7f04a4062828102d2071c02382e50e7e0b2c11a8e570e86034c3ba9041211238740a292ad1039422614080d32082012c21b80c500b602ac0c68f0f08963c4c97886bb25454106052811282533b8478590411dde0a441408169038e0ce494b8e57019e4bdc04980bd1c3a0514094504182d2071c023873f087a3c3c165929f1cad1c4674381691c724aec08c8711103d034675a80c7018203448209089221a06040bf90cca08303040e38e712082050440f833d03024b72820cee1067e4b640dc40d1818e030475a81c7008e03447388f0b20824224886c15f0369422619e92351ddd03460638eb51dc239c419f8f0b01820a040e3804700ae41040da81bd0282207c14892591cae05c478685511e1e10f4068504182ce06040c18eef20823c3a1b0c36306c219d2820c43d0e7d37b602b828324611cfe02b828305ca1cfa001c0031d911c56148924c8a2f410488642b385220ce4926415d86ba0e52003c44f0765000e7388003015a3ad40638ded000e057470e80af1d0e3b8494b82b31cad05760038ee1052202b419c80891d0e02dc9268f0a811306040ae4007800e422470e80af1d0e145c9764007815a38e438792bb1dc202b40448087010a1c3c74380b71e1603340e3871505c60a44023833924b249dc72b8e9d00660c94053818f1e1e001c38386dd021e0d2425f8f0d1dfe0f341d84007811202b43a08006a5831fcc3de84e29bdb37b475a926f219937b675a81c7000602b40638ded103f3bbc40f8e389bdb4aec0a08ee11bda43368668eeea5774bac71c5293891a138a001c0031d91493606282b8a343008c07d40c9819237b60bf92ba80073ad406380031bda39c284cc6470d9d37b614081c71bda024c05e80c11c3a3a1c0a2816921321c4672b8ee1252e1c4471c82e3019a1c5284cc16905220a040e380cf0e2a0b8c19283391dc137b697b8ee085670ce40c092c10a2d034606886fc800f001c15948158ae21692388c18b05220ce4192451783020cf41488281038e05c40678129a5be1c52068c2b32492001e126823280073ad414081c700ae011c06380d1017a03040628e711dde3a1c70e90991e160b940a287110e2a08d400381a50006492437886fd08c601b2068ce711d6a0a040e38057008e145c8d09099252637b47778e8705ca205440e8711046a034412b81a50e86492491b86fd102e49340945293828a3a1a8d0c1c71dde46841658e392526395a92dc293056d145e75a8281038e015c02380c724b64be484c8eef1c3a3a1c17282cb00b61c4411a8e57034a1d0c924804b0a7a48dc37e8129086e136c28b8f0f031a46f40558eff05261124789525b9d6a0a040e38057008e050492d92f921323bbc70e8e8705ca016c0a182351c72492401b86fd00fe0b2c21b8e57009602ac0c68f0f087a10c478552f9a4b63ad414081c700ae011c7778e1d05ca05cc02d823524921bf416584371cae4b3602592cca4b7031c1498eef05ca0bec3108a40a13305cc0b49098a46b0cfc94990408e1f0a4419e82b8800f0b94141870f24b648d40038234a46b0b940b981248e4f48d439381a2a5ef0ce414882b8a5eb0c6405552f38522063c96151ab831e46aa978c6570caa4b962bb8622a56b0d2c1d252a18de61c9a944c45b077146ae14f91aaa4db116c1db51fb8ae2188a156c5770bb1031e0638ee0822b116c1d840c7818e3b42064c5090379031e15680c91d6a045473880c71d91421e8fd82e68df3105c03640c7a10e4a2497292890056071c0b48055016a064413d80470232387471c8f0d04a2051401882331dea492495084b70dfa1be40808071003a0094205839507a6031c9368f0aa10f071c13d908725ca011c13d81c725694bbe8f587cb0a814b9670e8e57005a4a5c71c52b5819e015405a8e1d04a205149728232a513071c13d90879c3a02d40a282512481045606481152512421a410c50707290ab61568ed08ea3113c1d8472585861d643bd8332855b3b240648eb5008e071c39282ad0436) (ReplayFast.packedGroup 6 0x1e0a4f1d38110864dbc04e80990a0614cc9c388789107017c02e907f22260c3c1728883021240e24e3c9e31362147c4e349e38a2a148c4f14f27803a003407d8f26a713219428a886aa70f04248225385824641fa7eec09b11ab007c91c41fb8d520074006801f0bf607ec07e937711aa3f729c0c8430136026404781b727014e0e1608674a0d3027404c806100ba19ac346853909f54076995854284af1ad48368f49203a095c35c877305d20b2c91c9068a7030adc1a346678cce4dfe3d584a284ab095447c484987da45ca12ec6310a1e212212ac8430cfe1ad402d805f0d36201c3ac87d30586097412a8f6ca6f718c44245379900e45e282bc6570c493f4629986d49e5b3f447e181451e59406e0db819720b93f7e1628f2f8ec2204434d4f27914a3cbc1728f269f9f016c02f82729f8316547dac7db0eb93ec607782c49f5b1f243814f39861e0ca2795cf391e8a0b2c7a54f2780b6017480d8f2e92e713f40db495fa36e0b0a481c80711db1d6416148d583ca07b446a48cf8ac61652421c84305b9229602f8fc1114a05140a38fce914b3f0402d805f1e56050c7ac484980c2017c315862f12bd210e9b7809b003e48e4452917d06760cfc286805b003a003402f801f0202143c281827303ee210c467897310ca23b407a81e51f623f6c1658fde9087210c42489031c8b03d44a7c2c510b34da4454484390b2210a464c0f51151210e16282c3119203d442181e51089232646481e511cd2166359876110b23c9c07a894f1c8a239a793c7610d66214c4228e458c621ae2483c3ed09c521663af87ab00c2016c483884310b2214c422848d03ca129c7f084131e4d241e3af87ab0eae1d8c02f805d1f6a25b4454c48d0949229604d801f24724dbc7d68907114a13fc077884910ca048c454805b00ba399470482cb029239ac19d8e629153017472248a589fe20f49bc88a10212141445088a5013a026445485330a2a415a483c01d001a03ec9b7805f00ba241c445883d058a1d5c3b18fb511414de627f88a5013a026426488a10a6622a408485151cb9241e7d684ff003a003407d809b003e48e49b7890726f22122483c01d001a03ec9b7937b120e4df60848e24a6f73eb400e800d01f613fc9be4fad9f5a4dde9bb80ef01ee21629bbc83d01ea226a7d6cfad003a003407d936f00be017442c8903058a1d5c3b1896d1f6b1a2c0848fb505a53eb600e800d01f64dbc7d6883d1c4a04244504fad9f5a0b143af87ab262a241a7d6c01d001a03ec04d801f24724dbc9bb937a9e4b3eb479281451f5d4df69b7809b003e48e49bdd37900be0174162875726f63ed408482cb1322048c7df4fb59f6a0b947d6537b8ec649541748123132247de34591f6a6f3017443282c502461d5c7d68fbf24aa0b2c174537789fa4ddc162875f0f564c544cb5377858a1d7c38587ab262a217c0cb811ea6eb1a2c08480f10986478c2525373894a4dc616293698ec21eb28bec05b003a003402e917d02c9406e9b482cb1f5a406c0a48f38a6df026400e8112a6db041c169536b8b7e19d29b4c05b00ba41647df81491e8948be35a922ea0b71fbc3ed85929f83016c02f805d1e8e416c0a48fc0a6cf0c3c4e353658136023c15c5363801a007c0fe524da49a18424b0d35d0d2d257e4b091fb12bd4d7e35a87d29fa7280431588f89f8b27b43138a009e5f016c02e8f2f1f893d7633f935e9e5f3cbc7e981471eb9479e3b68764a0bf479c4154fc59f8a417a9b0c05b00ba41747a481491f854d7e169869b26bb1bb4408535b8a3213929acc6eb09493d3e0a481431e9d4d5e04d808f056d4c0e98184a29f8b3f140a48f4a9e5f050c0a28f2e9ec7051c7b153558cba1994260521f8d5e18ac31b921ea6a707640ed8674a6a345cc28a87bb0f9a150a9a7c539269b024c241534b818a120a9a4c18705e604da9a3c6810d814d160609343830602aa9a0c45d076d4cfe1468267267b0734122533b83020a4419e8324a67317b467053378bce178466e4825904a201299ac5630b314ca699480ab00ba0bf2798c40f081a3cc2999d27322f147068e084e480131e5c004533185ae1aaa997c03d02014cb60b880cf02494cae3e88800a653017c14b80aaa64f15340b081baa64b03843b44755808a1d52991c0410b4607f20e1c1c304a64a0a990c2b100ea09ca224c4490b620e9a06dc18501b6044a98fc61105fe08a417b42bb817a020215ac2bb012a0ad298ed1dd0ef94c6e1879179230647fa98cd1810d7d3c4e17f8f12a62f15842ca531589161292988c48b26214c4e3e8882ea6231b0c25287a7105503fe082800f01fd4c3e22f8656873b02fc24143938726004c1ce530d817e0202985c03b08564c261ac8394a60f1a9c33485a6a60b1d8416153038f562002980c5190a853b263138ec8a5ff1cf43eb85930cca128a97ec377083d0bae18182eaa5f70c2416952f98fde1fac309435b8cde169c2d2804106b60e5297bc38d0b554bb611f82fca5d715c430e52e983620d0a96fc3870b494b7628c84e6a5b3203c34d52bb80aa0164743848d0f7a1e9c25252ad8cf21a6a951c8070d354a862ba857300514a7e93a8334a4ef03dc0a7524d8fd61fba922c2ff0669490692a871aa46b08fc30f52318d72196c34d522f902e4954176510d847e0bda866c79b0f7d42260e682469d93))) (q (q (ReplayFast.packedGroup 6 0x45be00b800b020143b68768f411e2d3b560258e5d1e3e3b5410f9068a2bb23440cf88bea1db25d404f80a30a72012c72e8975013e028c29c88750996005c0058101021238fc07a8968a1d7013475d50dda2ba43ac86e85b121d945768b7915d0b66457a8b7c5b50b7245ba98cd3190f95031e2ec80c70bb544960279124a6130c243fa883186661e0441850f584363b5a49ec7590589245e49e884f033e245a83fc993033e24724bad07f12ea012c8348e5892eb25d47a0507fa0fe1a944ba868d0146024424290f4a5cb042449b52d38a1e06da87ac04f009a002c00c90f503fa406c7808f191d6e16d44f94f6d841221c2797c50d0a1e0e524bad07f0d4a132c7b683d312ea3cbc46551e39cf6087c73e49759eda0b5c793897492f3140c0db497592f225d27f3c31b068925d600b800b0202012c4c9897510ce03d49be497992f2150447687cc92f3005c005810103be3f9c8f180f512f13f9e0ef804d1fce087472048978f72225a793c68d0146027c7938339259f14cc369497983be07ac2d689789fcf3fb47ed82211fcd4a562818532a3c707ac2d6886ca34f03d49b889e29edb013c1ef836b1eda232c46290690d16122c87cc4c323c6128a7b6cf6d1e321a3480d804f009a012c7808e591d6e16d44cd810910e13db67b690f59e323a7c026821d1d6d41fe34686a920fe0f64771507f89a2028c04f8091090a44b4836c4ff0a6541a641f90578212232a81ece9704363b2a81bc2091281406e027804d1fa715bc2ec4f99809e3b7a7b6c00b003207f27a0c0a301221212797c04b107e042472c8f2f107d3c960778f249e7f122c4f191e323b13cbe46880a3012212142658541118a1f3439e89e29e4f028c280934a93c703d498a420184f6080237cc0b302ea051c26f86f925a6278a581c01300360084013849909751e4e3c28792876711741d946258aee1892509c0a7012e06f2503c42b14030d6420049e3819a051c09349d789ea1da24e3d21d24711e561f8863d0f921e524dcc04502f21c0a3a3c3670ce908ce11987470eee18f24d6cfad0c79185e22c861706ce100a4d2c7ef0fd6183a4cfc7eb0f7d26663ab87610dca20442c286969323264451080f51605264607780f714e9225e41c80f710a91ee607780f5112d05363dc814c92db1a44367495d87c24a541f2495786ea251649c84a70cca16647da82c492731eb4489c761058d23f62b1859291f3197c9b944dd8ade1372479c5a70b4a010498448f18ae208e430f48e98fde1e6c21048e78a32138a458c07b04e522461be838b0051221e00792ce910718bc0f382a504c9217e18483348a2f018402f92e48447145c00188e113ee082402d805f04e609d415081df04460b0a422c20921a9145e42185df0a2e211435488e113ee17a450648458a2e177c04d891310864dbc04e809911c227dc2f485eb141a251434691a7134a0cbc50989d70a72147c44145179226210c9b7809b013221143478691065e026c00f9239013a018402f8a0d11c2284c28b85ef061e27b487a91fb140219543069116908b177c001884300b6017c3548a0d0cfe09d412ac1df1e5e0b0a0fdc68f0d51000e489884326de07ec2848255000623a442286ab12ba217c4794845910e016c00e800d00ba132407e88e7108a03c408485571e49217e302809d01360264347868d11e2196419788fd0c6e0c3c88b4003908614249b780031142217c458822b00be20f4084903690bf22840308021001a017c8fd895d11561aac26484cd113620f4448839902120dd481e40039086142404e809900ba000c26d812310be1aac346895d0a7641fc47c822b133e148c50348f980be0174836485f803a003426480fd0aae4d82001c8431fba14249b7806100be017442f88f90456000c49c895d0d561324266806100be47ec9b7805b004200341cc850709fa15544c8895710ca042479f495d813a026c030805f0cd21a3c3469056927313f44dc48f98136026400e800d00be43d419785050d1a1aac2ab80fd1149217e27e82ff1fba14249b3868d1e4e1aac2a886d28b7f03c498a425584aa283226ec5f70b4909763448567231d095e12c8f6c83f70954506895d04ae07ec28686b511d2265c4b6825d09ba1234281899089bb016c02e901d100206443d5816501ce12920fdc25712ba210c0fd84ff09ba22820fdc95d1142095c4ae884303f6137604e809900ba2644299938483f7210c02d8021001a41a4474896d03f624e4280895300d20dc41ca8f8484af2574421809d011e016c010800d04ae13fc834850311d2265c450896d0a0207ec1ca847f12a624e4034837108ce3e6212bc95d1086095c26e89911fba018402e805f0006137c04c808f00ba265c450901b10bd13764c888e900be017411588a1024641b212bc8431fba4dbc26e8fd304ae26f447c806100be08ac87c822b09be48ba12bc09b00c2016c02f801f00ba23cc4dc800309be095a26ec50f108625747ee806100be017430291fb0c42188c00189ad0d5216fc474937b0d6a26444ce899909ba1a242b0918e935b1a344c889970a3226b24aec8431fba4dbc04e809b00c2016c02f805d2702278c2898503138e4e2434686cf02121aa4355850d09a217e41ec83d70ca618140018f3f0a1e257279fd38b1e82103479f495d92ba14544ab538b881e104c82750398502) (ReplayFast.packedGroup 6 0x5c00592270a0e10ac1dd80a3012243d2215c3511bd2111c8168e6307760f047208e81071a10ac29e91ac885710ac41a804b1c4a05e4205804308e602cc2198e0688e71b9c239442b80a60164703842b1c713a066f4902d0782390473186a51d0137a687c8de8a52312cc8d650f9a1f2398a816ce63096645bc7184e63802e002c73185090a0a040c71e4e639c7a0eec73180a3012240b423f4e6386a238f494893912712027c0488e62a723005c00585090a0a03f29c6ce25097e26829c4c04b1d163c5472d853f097e264a948c04f1e0547168e28f1c83870a040e152479f6a166a81ec281248d0d46948903d06a2013c9c48f0307763c541de938d1df120964129266a71b006c00584b910414e2e1928eec8403086c1005389a07a4a442a58f1aa70b1a3435352e5a4a20b12948d03d0aaa0d4494892e51e2e0ef487c8efaa5cb152481e4e1f9e16104c70f5291809e40f42a48f04a1f312dc8b7503da07a274a740c3bb0c05389e49e880686a30d446f4c04f1c6d273e1dd8f408753142409c43519c7e40f41dd83510d56135c71e43518096389471880a3008643e4714816b1c7a153c71d8ed51d0210ec1e080b70d4a0d4441a83a900a6016402a8e071c72389c27b8a06906b013471680a101220a1c13d8e33252238ba1d4c16b011a1cac0b5810905be0cc40d441c983921b921a8cde9009a38b40258e25008620d44d383510596273c72143518b720a2437f878907520d4c1a882cd252b1a5c3728804a1f3154471e49cf9c660ca436689a893930dac2af859d0aee27244e786270b2543d62428e3aa07b14f481e50ed8eba1cec112507f877e3bda81ec6ab122e0eec0518091090a135c78a50358ade169a816c0170016142c28781029d7b43d475e4f878c0618042b785aa8bb71d6416445d78bb619a42eb406d80da3e1a7ccc69d1daf1bac8e84e6382be06da72ec2f10581382e33c86be92c70fe430e4917809e237448b8f0291bb1aac1e083bd14121a74403873d11ba260c8e889a091bb382c355846712c60ef41dd88dd1df20e343014e0b87820ef478e8efd09660f0478e83bb0d56133a704c34f07dd25d60f582c2924f249c7148e07028a389a493c9271c16051c73149278292050c70449178776237635584d6917f027c04881bd26f51aae04f809112ea1aac76b8e5d0d4a22fc46e81bd122e0ef476e84b726f621d248bc6a51f3123767cc83bb01420244026801b00160ef47568edd073223742d182b9207922fe45f887491a31d6c16248bf9dae1aac72e86a5122e17e4026804b11a2247445f89270212082481648d1813e02440de804d009640d483f819f021223448165035809a012c84290f92045245e04f8ed7012206f43558e5d0d4a245c73f4f27809e3b7c1e08ee89d03013c72083c11c6d397694a809f1dae024443a81bd0d56028c025801700163a0472e8e470a66245c26581010f723892740d295013e3b5c0488875037a1aac4ba8461009e01340848937123a264c83f84cb07be4e147478e7b1d0a0dac87685b505960b3481a8f271d014a5604f8ed7012221d40de897521d641fc0849125809e012c72f83c11ca943ae0278e8f07823a1282bc68d0d513b5e49f88749dab013c71b83bd1c6924fe49f89a102121aac352804b1c9d3a360848e4e918b4e24462493f8d56028c04f893f09963a348758533009a005c00581011c5a1ee628187b89d1b1aac49f84cb009e25d423083df06d6415c89286a31dae087c00b800b02024b947468e2f06720b2c7194e8da5ca028c04f81190f723a3494a8ed49d1b028c04f833f252a3a32972c01700160404051809f0096389472e92950f713b5e0258ed71cbd44964658f3f11893b5e76b804d1d793b5e83480170016040400c90f9203607f47208ea50232086c747833f1dad43e60849380a0af1aa433b868f21da449487590350b6a44e281ac97d1336122c08490f8927f1aac4ba804b127e40d44f983c11cbe41a402589f30782397c1de8efd009a3af4351801b0016006482b901b03fa0e6475284b70436390476b8119067e3a3a82bc9f3078201349c58ebc93e71a8c027804d001600647598f0720ae17ac10e8e9b03fa406c4f95057809e012c82b8e54a06b25d435490ed224a0f0478f493f8d56134402592e50146027c026893f20da40d249fc04b00160064460820912821a3c80d893f03fa07ac724515d81ea12a281bc5f91ed91aae9c680a1013e0244026800b00323c6c75c86ab21da1a9c81b81bd1d16245c2fd82b91da607f4750821b22ba20fa81bc04b1cb641a40268eb90096396c0058019206e07f4750821b1da60ce49c7c2cb1de14e364ba804f009a012c00d800b07763c6c87686a71cb63c0c75c83bd1df241a49c683990a160e5a9c6c5f5271540de2fa85fb206d4e2e10489f2a6fb086c76952799f6a0b0a793d2790bb525d64ba82d726f925d64ba804d1e4e3ae29c4c20912f943b6051809f21d93c9e9be938912ea028c04f80910096002c00c8e5b1e2a14e4834868d1e4e1a9c769821b1d4207f42fd8484a71325d478d48d1939a08244684f6d9eda20fa9c2c09f0122067c0de8e8ca6fb25d49be53819336082446546ab8146027c355537d8146027c89986ab8d5643b6346853892eb028c04f89750a7243b29bdce7f1c62012c9b3c1191c9d4d8672c81191c75)) (q (ReplayFast.packedGroup 6 0x1a5a90bc48b242d1f2e2a291eb0f954d2600981fca6730064050824aa66f0ac413b5335814a06f2996c5670c6e1852995c37523a14c9e2ee85d50bf20ec290bc0f7242d4c6e1c185aaa42f19f490b4e279c4e45e297cc38f1ffb07d42d54ff59fea3ff435e8ffaa5b32cb407b8d60943f03d407b8a1ea5a71ac497c52918d5e1f4c403926685730a3415c527f853248cc13b5273900e1a5a525c1971495489e07b9224911f03244475225927212a28ebc19b029546b60e982950495467e36a86d30d22219a8c1c68d0da5449693f86c0a1f31ac4313856325f143d635790eb8cf2413283fd2730d39419633e904ca05b122c12e501b8d6241323cac4450f293d8e342931a9bdb05cc6f648458bd221127a8c451269d208e313882288c305f42304f418bc24ce2797c183264d3c9e245937484630a0c1184ed183aa085227bc18909ed06a60c481a89d3b189c99a4e8586121fd2071c18901c51d1614a87449d0719942744e7580aa015c1764e5988be391e14c80aa9c733a7410d8ed09bd3116c3a14cdfa3be0b1266dc6af0d662712569c66d05ed098e0f682628dd71bac8bf49f38ef21a5a4edd1eb09d1275e2fa86a70baa174c14d845b0e8616a44e7c1cb2471273634186be93930c6c36841e78bca079c31793168e730a3c10b4225844a4c5c3eb87389327008c00781fc92b3072c10a493f880247ea48bc6710bb123762b885a690cf116414c86190ca520fe01e810290470ddc99a48219042374c3168d1c904318a43138d148197032c7b190648eab2a9c535837714f51cae06280c10ab91ca666f933719b5038e07189d68e0f02cc21f881a8dcf19e491286be8ca30bf419743b38b8e0eca327c42d08f9156e07184f90ed113de22b84f70a6d15562aa81e503d62b4a2aacabb03da2b12230c15512e604e2215c64f015219421a8c23f04dd0ace02a80cf02e21b6a07ec62d0b25032606480fd021f012c72d40fd809603240878351077603f41598e470ab638e472c929122490ace064804b01fa273c3738e5881fb15541dd83510192208471c40c98566032407e810f06a221d408c846108560eec28284d488c3208c215c3bb0d4a37a4230855b08560efc74142b38192043c15986a50776135425980c888d312cc26c43a1891a128a159c2b30192043c1a880fd074221d41dd84b30036002c1cc846920361a8c26a4469809a10ac23485b51d6e156c73d446981ea25f2215cf190ab63a3a1d0c9f301f90696403848d03490b3635f91830d350ace07e89f3056508060e082008567032408784b30776006c0058395013e0244283850f09b206dc35290ea83774cac2a341a989ee04e20d1c0af0345069639e84a282f3127c33a40cb8292050c7a840c986a20b3406483a110b5032616680fd02f220cc745804d1d72043c1a883bb05963bc40648e8b06a20eec78a83bd1d0a3be44108866819305ac0268eb90196028c048804305663b4c13d80b5011a1d5439584bf1e361214050809f012214f40d481a5066205040a1832d019239d20bcc3bb06a210ac78a83bd1df2208408783510856237407e80cb059a3c5421d87070146028404f8091008606ec0a08729107e3bc4234832505c605e40468755246e12fc78d932d235204c473a417988563c540bc810d122e264a46ec04d1d72028413d919f1da520fe026883585963ae2234c46d08d241fc4ac472980a6015471081531ce91c1e0268eb906764e3a215c2cd06a20eec0518091090a154c2158f1a859b0d4407e83bb02323a2c1668ef9077a3c542ac8f40859b03f408c8e8b0776027c048801b00160b3479781b6859b0eec410410f9dca012c72780fd01ce043c9bd83510776027c0488707059a12fc7738551037a24fc26b470781fa039c087937b06a20eec76e83bd0ab63b8a166c10f01fa039c1dd82cd104222fa166c3bb0036002c38382cd20591c1e08780fd01ce4dec0d880ef11390b3608780fd01ce4dec04f809125a5043e0258e4f06a210ac087835121ea3b8c1de8edd1e4e0f047728ee70aa2237435589db1dce012c727804d1d5a013c16582cd1db6209434b89df100e1b3436587d71dd616e44e689c90bb9043e87a8ee306a210ec07e804b1c9e032c0268ead0142027c04880431cfe20cc0b580b71d0a219c39487070596043c76d84bf1dce20d4046872b03520694198814102860cb40648e68906b01347568207107d1ca60258e4f02d601347568043002e1ca437f81a5050e0a040a081431db620d476150f58776028c04884850096393c1a8885b1dca12fc2a78ee6a0ff027c048850f23ad3a1629e8e84a05b12cc1ca4f018cfa13043da92d89dab1bcc0354e858a7e245a1a8c04f06a23c0a410c01b001614144104351809e0d4407e804b1caa21d408c85571d091be601a86f893e7046443a4351809e0d4476f46e78dce14fc4e946e7922e274a1a8c04f07763c0c26b86a513e621d207ec3bb0146024407e848506a2013c3738e819dbe3b741de8ee28dcf0d44373804f1cc737a47798f0107863c1a6f4cde91dfa0ef478c46e79cc603f43734835a69239a207ec3511cc6005c00585550a0a142407e88349c73012c72983bd1cb137a61e0907e906b3b5471d455b8ab63d02373c6a5104511ce2b785a4885712fc42d43519cc60eec005801b08560e5425b8de906a2012c9c6442b9cc6) (ReplayFast.packedGroup 6 0x205c3ce87ab0fa21d843f28ced19a236b44df89c117ee341c6da837108ce4c0c25488e90a82106c332848f092203e403284430a420b0c0f082530dba184431d86fe99db205c8c088010f8252dc68f94bb19da52f46724d1f9a3e349c30986850a324b1c30586bea1d74d6ca60947528d619e46e2c48d0d36201c3ac873d0ffa0b0c1d0855f2751335e2868d4702822ff466b4d9ba42a0e8266bd35b05c620043ce87ab0f8253046878cd71b9a27744ec94a71b363714a5c83710d0a46548c783ed083e52940ba856b0ad200b40768d65824a48dc36f4d47a6b6351ca5f8d651a8a43ac6a14d65a97e35928ead1d50d353596a608d5d19ee51dc6b254c1a6b64ccaa5fd4bf0c6218a45ed54bf99e618ac5e14d47a6b6352c6a39332a97b0fb49c454bb86e25052a5ccd0f294e366c8c48dc4a96f342c7438d2707da3792a5ac48d231152ce0088027072952c639e87d30d66198c35894b10945517e0ef85ac9b2f1acc3588d969f370fb47cd535b8d62517a982d3052461342e246935a97fb2ff4314862b178d2ff6685863117f9351e67886291a8d52c66818371199952be6ad862b17b952b698287ac9a7f1acc3588d3ea95719fc16854a9854a0ccaa53cd9b091a352aa52c4a71a95528e064884ea943008c080549fa9120bdaa4ec6792865526e28f85191ad950be346831b28f247c422f8533013250ba977d0f10a2a4bbaa4cc405292f115c22c9400a92b124c8ec549189c60484a48549385f20bec02f9488a923144c9f4548f80ba017c17d548d88be46a24a1c0c91285522e3598daaa9130af415f8028a8ff0bec17c805f0cda51fa9f4d3e928f15216162948523ba196c3ea548786360d0aa42c2c51fbe47743ea94838d661ac46d654818a2a465264bc6b30d62325aa39c3ed28e548c64089230848f0a34123542f831250baa3fc31b23c20beca3ec2990da151ee0548532a8f30c6c369547787da184aa3ad4750c5218ac5e85475982218c469054738a2a4bbc8b95459a8b218a43158bcca68f119c667531f8ace18dc98f9346a8e336ac3158bf4a8df37843158c12a8db51b4314862b179d51b660786311a3d51aea2c86291a0951a60d78344906320c436049cd8a462732a33d3ed0b5151962ec85d508ba0ec2a17c0a5031e4782309c6b1102e47ac3f787eb0a324b7447381210cca197c3098819045250baa31c0e71fbd51868da81f6a79f124c9e7545f8d5e1acc6d74ba9975251760f282c2a82b1acca0a545b8a3e484aa2ccd1d0c623032a2bc7bd28ab1ecc8ec54118f661ef28cfd19f2821514e6e9862f181951468fc865b1fbd513e3168800a89b065c0a5544b8c5e50f2a24c49309c54f2628c93c8a88f0c24361544583da07ac59b53f181de06549f85443a7fa2fdaa20c2dd068550fe28c9416a87b07b44af543b8d0a50daa1cc1ed03d62cf26bbc5230a3235daa1bc309103150d62338540a86719ec33e8d86a8630484a17c2ff05f549d60cd9274a85b19c417b542ba4d21a6aa14c0ef284f337c0a75425807e0e5a5cac1e517294e7e8c087f49a9b4e7c9074bd99a9a4f645ec46e98dd21a5a69ad1731a691c961848724a7f7124c69a522da7f648b4a0b54238c5e1f4a47ec8fd26ff4dfc3ee54218f921e2aa0fc3772605507691c85d8a83701041cc54198c562002a0bc6370d021afaa0ac48d26054a8e3fe92a29ae3148c6b848f981ea23e29ecc1ed27b1504e0f28b72a8230c6c5695371a6e212a2a07c51f0d7d503634486e48db30bfc36c540b833e06ea940c78125015026245937289f313e433a5403a806200250cc0f51431501e0f69405920645e2a01c7ab13c5500634686ce8b3349e42cc53e78cf64f9a9ffc03901054ff60f682c28e8f0d943a353f98c4e4fe29fdc5670c6e183a689cd130c5e18b45e54d13980618c468953f98c5618a45e453f781ee23e29fac03900fd482618492089227244c3ef53f3854209ba864c20906e2432247cc8f91fbd4fc618488d0a7df02fc03f53ed83be0b0a9f5c1eb262d4fa633691cca7cf178434b53e58ebe1d843d586b90cc6129a9c6c62927194f8e28f901ca7c30d7c22a840295a72b4c36953df861235129eec2fd27b70bdc0c38138a7b31ac42b18627237216529ebc07904e5269635885630c4e26929eac0f725754f4e34785dca7a3066c0ca8a988bb7176c34d53cf8a46138a525ca4b15d54f36053832ca797066c51253c98a3e35a2787c6791e1d3e1e7c385aca78f0a3412544098046009412580a908114ebe05280a7275d4f16012801302014f0e8b98d32a783122c3f953bf81ea0b12935c0f524d54ef634283090d814a5635885670cf64a529ddc48b1ad94ee6348856f0bb9449689282e6a76f1ad48fc53b58606499c8f482e6a7671eac3ee52d388b20a649d74e83902e4b4c8f58e82a7631a442ee436786ce0d642d241db83b607342d353af8496009c2044f9b8cf23e6c9c453ad858a47f436053ab870613729d4c1df274f0dac2d553a5818612129d1c9030d39467e18d919ea743201c34e539f85fe048417c539d8bea15bc9ce44738bea11ca9cec68f0ba54e6e3ab82c2a73318dc67053978c6e36f29cac1091cb54e4e31b8d54a723146428f8d28a71f03dc07a8a28a71b159c96945db8bb6201a9c4c48d11cd35ce2918d72a6eb1464412534f817211c293ac33724ea)))) (q (q (q (ReplayFast.packedGroup 6 0x296c233940b146e07b44114a5b9786296a5e9cbc314c9291e5238c97178703d48fc4ba99a161acc246941f19ed1ed63d487b4970f2d948ee945c8fcb1a3499847b58f6a019468585031b561ac45c347b580ca342c3598d1b0fca4e1426587b517521ebc40b47b58f6a1acc68583ed1786205c3e987d523d61f348ee917317a64ff46964bd9892652025e1c6b31a16320c63f856316bf124c95947b599e62f0c5ef87b518f51f963598d0b0bbe17e42868b5f0fca32145ed8a7913ba2dd23f2c6b31a3e2f643e987e50f9a2f4a68fcc8327b22eda68dc6b31a1633dc68d941510020ddc3d58aa513c635f268dcd0b19ee12346858e45282a46541bb85151505342e9fc8d1299ef123435988010faa1eac8ee84a501ea28ce53393fd14652f4e51a8bd3033e33be28a854299db124c28a945721e133961b083b899af0ddc1d08cd1a766166a411d1b9104523f61bb88fc96bf298c6368bc313ba2d7a656c5a5008207da64ac5fb270931ee358941898ef19f480f4c69814e11fa4ebc56f13ad1efe3de87bf0ef21fac34b865d0c21303e05482991fa1303622f85329803037c94e4bfd8d221b425f0d41122e52f0628a8a88970f2fd45c78a95193227760cf92810d71276622b8404937f47ac2724947833e4072356c4d10d590196281806484bb0044a50406580ca0974a17850d0a1e251c4df945926b61f543d388170f5e2f046d549bfa6b626fc2868065128e18a440b86b9230247ac3d78761181e27641f6917327122fb4a2e8b8693b3270424589d90d06147c35f84c1282e18d41cf939d1b4927065f0945d16f926fe286806504ba27744a3942f0a1e4d6c4df8d2119e6340c3429459091a463c2af89c0937f143ca2c935b102e46044df8bfc93bb019412e89470a06143428785fb0bea50bca2c935b0fa620a46008c0d13ba333ca3b8cea981f358ca3b8d4093bb119c35c87610fa61f342a08c0f06e250544ee4c0fa722358a606cd5b19c652ec6d54c019a3a2ff66928d05287e346212ec50304b90fa62338cbc84bb019412e850f128e14341f48bf697f3144c17f918297ef0b5c82b4bdf99de15a45314bc19752123425280f515612ea66988a790ad3124c28a91d887d317ec2fa94590ad21ac435c876107d227765d48bf487d30fa46438c7b092231a21f4c6b10d721d844ee83ed17821f945ee83e9177d2f066aa8ce107d312341f447e587da1ac440b87e50d721d842b3938d0c1e18d48f882ff232e093c16149dd979a51745b44569a916516435c8761181a51745d3425d8a0615a412e89bf8a1e26fa4eccbf9058607945c949bf8ade4d6ca2c89c084bb26fc9ad89470a1a143c4ec8d631b665164246825d1bbd27669ad94590a1a205c3f287d3105227746d286810c6e159c360861105fe08a417d812113b127e644885a493bb184c28c83ed282e3a1463b49d990021f043e9882913b227744fc8c95205a322a4fcc309277a1b0c31b8d6a93bb2f5469e8c8127be487a4ecc6131a1614641f68e8518d9270635c876111eb4fb42d345698a060194287945913821ac42fa89470a1a050417186b90ec2276402a8569182a51745d645698d6251643e9882913f21ac435c876123f227745e68bf511ea1a14246856893bb0b0c5d481e5091a14648ca8b6893b31ac4a2c88010f8227644ee8d6293b31ac440087c10d721d843e988290bea27e44ec8d0b175351745c749f9a7264ef464349dd9a4a52d46d949d99a162fd24e0c503137f143ca2c894726b61f4c6f18829137e3a1465649bf8a3236aa4a4c023004e127a3d4c7a9026250ba4a3c50f17fa370c35886b90ec22ffca2e8b9891d3025c29c47a9863651fa362c6af0d6237922b5c7d310521b1228dcbdf1ab50196281806483c31ac43e940658a1e01942b58db10f521234a41946d10021f043d59415094a03b407c88e9128e07845e783ed22e62faa0f0d48328da20043e0848d06d61f548ee814105c609744a4918906da465402a851b024a1c4c26e89f903c1252668d856f0bee519a4a3c48d28da1434a4187d523ba20043e0814105c6343c4ee89d9180252e41b6919502ea33b2474d48328da1f548ee8ba9181d1ea6286948328da20043e08d4b1aba33dc1f68d348ad7143c2b5946b17be51ac5f992310ec20b0c0f28b8c848f0734123456b8a1e23a42b546ff8a261b4a2b5c50d297e1bfa2b4c6b30faa4774161803310021f048c7856b0d6646543f9918902ea15a40668d648c770a341a240658a1e0192248c48d07da0fa61b8846707d2128a20ec3ed292246221f4c41b0f361ea2032c065083a18ec35d8cd728da520c3e988010d721f343ce87ab0ec2251c6688dad137e27045fb8d0706e2119c98184a923a206ec2a0841b091e124407c816f07d214940f087c6928f51b435c876110021f043d581411a46123417184a5282a03b407c837106da25244a38bc119ca46548c4851b19db049438981e18dba07841614cd791d251aca589378997f197c8264bdf8d624cca474c6b30cfe371237fc6b32665199633f8d9a8c7737246cb8bfd26651076286863b297e199465f8bdf19ee119c6a18d3f100233dc6ae83ed0f3a107403186b90ec206ec0c882c3290a094c0738e8302420592332d4bf1a7e4cca31dd4bf1a7e4ccc6a540658a1a351c0328cd68a4314840d14065a6b643aca3688010d72) (ReplayFast.packedGroup 6 0x9cc150934b0182143467985fb1a021a9468181df049a33dc7c590cf21f6446c01880889a072e6466a8dbd1a1a43246a44d018cda4cc267bcd0116d233dc68c4d0188ce33845ae8cf7a2e249c41614cf38bbe077c6d88cf302ca039c5ef82c70eba1d7c39d87ab094a2de48b88d5699e70bc42998ad2992f14242b8823f0c3e188c22c850f08020d642d2801b192601842868c9708e617dc2678ccc992f195c3968095192e0bea666c2d91dc9332e2b8823f0c46187c22c840106b216ac2d281df195d32ee17b8cb98d9219d2657c5df2745329e32480ab0646321264bc12d02b602ac14982729927140c287823f0ae2188c30f845918fe0184200801b191a0bec09680ab055e056c1394c8d862e4bd2642c12d05f5320e287840098ff01cc1588272810300e40404c7d88b60f8a63dc5ef167531e692382c286d30da4a4445e38bc6377263ac5ed0bde2d72633c48d27753196148832c98230c241994b558bde2d52601c68f099a48625f9c6830a46124c8e086be97df14240324bdf891a4fea5ecc32128fa0bda5e9c30910912f2e357943c8b2b49e42ca46678cfe199a5dec523100e20143dd91811a9a13925dcc19128812df63618f0f10552d6e93c8e9c80cb14340324a87833e042481147f38bde2eb228dc6850fe5124628c939f0f450196248851b00ca2a1c60186b116b62f8a543c49100ca146c5434b5b97524192543cdd30d6218ac99944918a3601942488dd693334c143e994150b1e4e82333c6e50cce266440282c30b1e1a5a51bc67f2545146e0328ba90a36140c98281ed146e41945f4451b8a36140c24894830faa4774a218a87282a16241614a87a9061f548ee9443091a0b0c5dd81ed17d5146e0328ba90922146c6b049c1a6d2129a4a3c9bf0ead1e762658cd28e4f1e749c2441ba19a106a248c49100ca36e424887271b85212634184930a4647048ff47dd87da4f3a393c4910a062ffc2b186b11b3235d40f684930d16423c1614613a3061ed4299460ba72e372a248c49100ca1c9c281935b0fba4f243058d9f1afa124c4e087d30f624764552460b80ca1c9c28184910fba1a149ad850d0c264f2430588488c27143c9fc460b8c261f4c41486bf0c162df46bf48499ad22fbc69d862b28062a3a3eed35b1b02368c6ea8c090926145431587d30f624764554472780ca212439385030a1a1f744a389c18a1e344a4a3c7dd0d5e1f548ee87a7128e270469888c9150d270635787d3105214643fa82ff102e47ac8788bbd0242017c8f0828d068a064480e4947a7fa2fca3eec6af0c4e1f542b187dd0c262df4699848d25911f768ee856313821abc3ee8d408e4f212424880650a061434171935b066205045d488170faa47ac3d389471b5e362c6af90f10a2a278c39349478fa61ec43ea856316b62ee44a347278faa1e9c3e987cd262a40742a0811102d202dc3934bb98f4e2ee424688c915162eee34587f2977334dca4a8a7c96b7158c3ea894713bb14546c749479ade35143eec68b27811e3e3c787dc9093140c032850f1092342c248935b1952251c4ee93c91771277668b8dd517b236024a3cda31ad24f2434194369093019428784910a062774685935b16b6251c4248519177121269ad881723d62eec608884917d92eee9ad943c928f342c5ad89470a324d6c6858bb98fa620a47424b7d902e47ac34192c721e1251e9ad894696b74d6c5dd8b5b287a51dc5dc4b5b98f231bc2b186830926463a4eec0650a1e1244281935b193236cc68589dd2875251e67f8a6f0a2a251a4eec51f148e2d6c4ee8b7c9793197c2724bbda1e250c43614bbb98fa324464d8bd9195d2ea6a29862b0c4e30125c3d3190a852d6e28c92d494b73a1452cd1fd0585291e28c851f14fd233e0f582c31f6a233a51bc6b30d622fca519c6b30d6236aa4cfc6b30d62367a4abd207104f4c7416248238eb21c223ecc2090b791ed68f8845f2305124628784908f53115c2994599933e183a248c7a900ca12442cc87b50a1a353a3dac59909221ed403286b10fb2342c411882712ae14342818d3a92af1ac4233940b10021f041f691731505209e685895690471ac46858c7510021f0441185031925208e1f6917319191f666858a4717791e7616185df1f81166624887b500ca342c3ce87d9104628cc4138661146e0dcc2818bf303da166251bccf309fe340a519c50d1909208e3598823104f1f548ee882708ce502c9fe8a38904f4ff45e54823a87a2ee23ecc50d19751e7624887b500ca342c358879d1046209c519846706e61f54a0587d91d3a07b42818a36904f1ac43ea91dd0fb22d6c1b98e9d03da14345db482380ca1ed4248879d0a1a140c65c479d8d62342c3ce88231466119c1b983ed104d28ce35887d523ba28cc3e9877b033e40744d2c513248a460a411c79d0d62342c40b87d523d6477441183ed22e6269431a94010a261ac480e819f14b11e7652d86b11a1620043ea879d23ba2d6c233837307da106a5add3fd1769296e2868c6489231ed42484a478faa477416181e516b5255e5e48b870fa9208e9fe8bba892301946858503104612445238ccb1b3e2a3c68084670d62502a248cd0b0d66255c52d8ba90922119ca058aa49753391452e4a5b9c8a299a4abcc7518ce124465348239a162ea45238823199a2a4c5f980f503da255a411c6b117a6)) (q (ReplayFast.packedGroup 6 0x12c50a82dd208920e60df89d3002e002c0808839142a227626592a290731aac504478b8d06417c36142b393a621ec94f86aa837f028c04f853913a6283c15981bf0146027c29c809100963c6c4d4885b1aca06dc0a087368567147c78d41bf802e002c0df8100841f40cc86941bf89fe26a4051809f0a723c6a050c0a1037e0acc10786ab1072274c04f809100961e2a41cc1bf041e1aac4d3478b90f606f416d8a868f0f013c0259123097e410a159c9d312561aac346892f0a3e24720dfc0a1037e212c34a867705b6518c45f41bf8566274c0df878710c2145442d478793a61a54050809f0122067c0de82db1cfd06fe34a80a10096005c00584ff0a06040c0df878709a635923c3c83927ee215239bc503113915b605c8336841b08342de42b38d2a028415982db0ada22fc42d456d8cee518a159c2b30cee274c050869b101e1f442b6884b219e1b2e28188388adb1a5416d804b1d190ace050809f0d2a028c29982db1dcd0286051809f014214e410788e313421a5443a804b056514761f3861c897b032449b42b385ba4e1a050c20f11c6274c051809f014214cc365850309da19dc280869b101e1f44048800b00fe150c7ef84bd1169028647189d3041e02841598503056613fc33b88971fbd12f6026804b0286052479542b38cee1a4434d880f0fa220143b18807097a0bfc36485410a8602dc28e86b30f5e1d8c3dd876d0eb2010c16882d30ada266c486849322e643c416282c305ce13040e4834f088200cc14082b28adb013c78285b91e4114764da88cd05a112f633b869b101e1f4434a8bb90a850286348820f11c619dc4e9831b15a61b5418d80a30142024434d880f0fa2150c0c8834524b608fc329420f93a6238c10786770d36201c3ac84bd0a3a0b1427f88968a3b19dc1a9885b21f6227225ec6770a060d4c42d898d24d614344b443538a2a0424430420f93a6238c10789a906a6147c94f83a7a2fe201c39e89e309fe26221a9c20f1352274c94f850313a6027c048804b002e002c7d7889c841f238c33b8691041e266c46593810bd2258416a420f8d22144c4e988e30cee145428e84bd136a45fc7ae8807100a0bfc3ac87630daa0b54107848b09fe25f2107c8c5050e1ebc06480a3014213140e486e506a60e9c3c3878b0e6e083c16181eb0ada181432948c5809637aa25ec8e30cee012c25e869b100a1d8c3d784c505aa16dc6f58a36897b274c28a8691009e0134025848b097a40bc96384ff11894b1e027804b009a40bc466c20911994ace24584c0a067012c165904491c740cc50489d3013e024400b800b0d561a3447186a31352040494f897926f526a64e989a90a3e14644c652a38192252a94fc87f0a3e216a471c68d0d1e013400b800b11c625a49c0810110b603d47f548e3809a012c471503393a6013402580c914121aac346868f1296132c4d088e38a3e4a7c4fe903311c54a7e027804d0a3e12fc4fe88e30412436a4a5c9370a3e252a45dc87b13a6027c048804b002e002c45d8faf81f606dc0cb80ef1f5d285650a851f134d4a0607b84a8a4f3046474752459d5a16e476f521f80963892908d3590d2d47fe18082d099e715bc027804d19e547f691a823f285947861c384dca38318649694f2f81763cba7b3c6af1ecd275e34789d6a373150498991fea31f0ac415780aa8af315e41d851898d1a1b3c14f9182a2e31a4432686d0a26303dc1625121818649825ecc6d105322f6417d80e10271447e0d98d4aa2174a7c34b50fb81de3f7a879c48d01e212948f99210a1df0d04875c2932689352e18f831d0155209e4138d4aa19f066c2a150cd9bc218a469150c984ee09d4157824aa15314643fa50a580e64cda851c03b007e0592847c61f0e8a17726a3cef91a8e3c72816c66b0cda039280fc573070216926a6c57503e6169a65acd4d19693f460c081649f83147c8c64261845609827c0ce7f26ce38c27bbc24f06653d9e35986b518a93c3e35e90aa9d3b017402f82fc84af43bc12b90a29bab442c88f86bd224135a60308d689b8b063c17c4dbf9b7e43cc7c08253215136fe6df824f04b23dda6dfcf6704a242926d6c28d0526187a6cfc2df222131a60498c689a7715c42d38d3b1b3701042d24d97839a0922656c671039e32b26bec1870ed11dd601187749ad30d640144d659c7a396c6afc1191d15357614b824a86cb0d94200475b8eb60b0a1b4c6730ce20da26abc29f0cb135361808c629a970c0c19a4d47877e3c0a6a1c2c323924bea612c3091849270e4e18e969a7f0794152825e81bf037c33a49df93be44b269dc5710c464a342d349c393863b2a23fc45108fd34e6184830f168134d614e8212859b19e41664c25861e3092698c4670a8d34ae9c88d2a9a5b34441f68d9c93bf44c435e910e9387086c75649a993be270c28a89a8948b0c045224d2b9a56148c69c4a47948e2a342918a809a3f2a5c68dc5151515344e160835c9a1700fc0804d03861e306a680c7671055035e06b80d90ce933de16b86a899e717d434785d8815b02b47654ccb9206499a52cca59277932ee10491d2994f2e6c1048dbe992f19f467f4c938d2e499ca1940ad843e3ab2044c5030a1215c411f861f0c461164287840106ca0d642d285df0b56006c0138ccb192601840a08605192e19243208ca7197648e404980ad00e6) (ReplayFast.packedGroup 6 0x395c730828108820d3c306863f284211221d2c5b51339034606885b513ed0a0e2f888d881a3007404c809b003e084c06881131c95034604d801f0426018475a834f0882016c707805d1cca017c75486bb0092027404c8051019e05c41d28ebb0d9a3abc14182e51d720fbc29984db02561c6491b8797011a0fcc05880b30c0a3aac0688eb687df153c2a88eb71cf602cc0a28dec874b0174732817100c23ad41a784410042003425f84df0a4a1f1c3e287890f220e941f783bb077e102c1cb8eb0818f238450685df0d1e027404d8fdd018d23864708a0d00be01742ef9057136a0bec42149b58bbe2fda470c8e10bbe415c50648e185ae0c6c42142599c223a4c12c8ec08e6b1a442bb89b4838723840e18a0c84630b9477641c38bbe1a3c354868f0b5e026c02f801f00ba177c91c85d90ce2070c17e88428387026c00f92391d6600345dd805f1d8e08740e187352079070e02f8ec7038e0174737805b1c36026c04c8253038608c4171938a91c33bfc4f685e511c13c2678485b31d653bfe46c809b001a007c1098eb3043a2eee0fe8e9a93e33d1402f8ec700c23bfc784860d14064e744f84a15804e009416047e98ade2852307c6290d62124c1f68bbb0fd2183a7dbc6b10c521f4a467c627119d3ece13a827726724afa7d7c26905220bf40c380aa9ebb17bc4d34135805204d4a494f498ae2009411f82bf246a47ec17e8459026a10027a2c05f00c247ea79bc3911ff93cae11f83511e5309d476bc0bd00fd03ae07582c49be711643964bfb8bc22ab25cad445172a2fea4fec62f13f910be1f083e31be610bc38a4ebd8cfe442a752cd510bc2355272ac5ef1afd37ce05f83e29a3f286c07b8a70948f291c68f8aa09bd715dc30f4dc583d6332a3ecc6890fb1350e86a904705964452689c17d257930860c1817d27d12f2618d87b5230647c48779486977315dc320861e950f0c048ba833304524fca50ac1d30bb9283e18d834093fb07b42ca49d7a5fe49ca4e9c5dd243a48ea4dac6410ba526a600892a8934f07ac2ca49a1a3e2275ca00499b88be43aa4c6c30f0cfe17a48fa935d24cd262622f8457036925f60c48dc492f31a4432085d492df3af4752416982e205a40ba902484f30a1414082792189258602280491ca9069e29f81a68f27500497991f087531464705437989fa0ea21a6c34d07e21e4c1bc494b80724c32483d1d109164792462c30f05cd22ee249890689f313e417e41a9847e0bec17b867101c206a43114753929622ec46242a98ea60aa24a5c149118924ee0a481431e8924de655830f184124be1298413179924ae0b680b70e092476215865308be1b4a486c299049523be344820923fd1dae8ba83010ed5238e47190af220e086c86a48e391c6088410e90c091c7429c10f909c8d7f14648c091eb17921afa46acd4b0da5232e4658f28855b19541568656919b3cdc7e481451fb1232e7df81451f9923167ad81431e9122ee0a3905c913b22ac44e8baa915722ac5cf85e1174922ae2f485ef1b9d22766eb85e51bb921fe2f88dd690f722ac4778253114921b646a80aa90c317bc564485ba6a609123cfc6970f3e517242ac4571401212e26d8138908f1a543014839850e1e0a3dcc00f0f7106360c681169067015c02a8f468f7300941cb4787804e0094689436986d20bda39bc56f052b17d42d341d383a60a5491c46fd88aa0d7c1dc46f3889610fc2a046cb808a011c16a46ab853a085a2dbc0f512791656929865d0b2907fe02081fe8983115c2004427808235a21cec42707390e9e76b92ac86ab1a146a143538b7216cc893420f974e06fe3148b68821f05f409b4071869e1104024805902e21c1437e879724921bcc1f79283024601c2086d21d042902861dc80270429027e2b8861e808726840df80a100864e1435580c9009e01340878109097e213c81b90da8087043402189d302120284051809f012206f416d884b21261e1c899819b0d9614ca021c10d021221ec05081bf009a010c107831b05ba071686882cb22210436050804b05ba410a050c1bf0b6e043408480a10d56144c36982ff13a6145434580c905a61d943ac873d13c6071449a84ff12750716265896f0f720b12086c6ab13a61454064884f10c2132c2818855112e5022085d3692629010e085810d037e274c8bf880f0fa220143d78763100e1eec3b6875910661a2c05080a3013e010c299835310c21b4ca3c86b3092645cc17f8847058615042a187fd098211041aa94ab05ce0e9c0e280b7050200cc36d45b78b6e21d237fc2ff0dfd16de26985b70212143445d45b7837e134c08480a10146027c7ae82ff20da1b4a107c87b041e211a1d3c67d1fbd083e35a867d22fe201c3ac873d09fe0b0c42a81df091641948e887fd0b220dac2af85ab10d906fe0df89a1041e4a2c0df420f93a645fc40291810146027c29c804b041e21fc0849045074e26a2107c04d0a3e083c36142b38aee48d20dfc1bf13a60acc4d386ab0b6e4a8c00b800b099604022dbc2b310b60acc4d386ab037e274c2db80f5113a25a22dbc2b3134e1aac4d4809f012225e44e98e29032e1cda159c839056606fc05089d3009e0134025868b0212032446286ab0a3e252c2658989091603d44f18fb71be63eec7d987a30d4a1b942af85b70bb227f2462c2b30212028c04f853913a6))) (q (q (ReplayFast.packedGroup 6 0x137c077814a813313fc1f68099152d314627f8b2f18be14142858c51148e2a5c9628a8a98bf141427f850b18a20266314809898a334246888cff14de30960cb9350970f14645c34a07a68e3412394c62304ea116450345e38e52178c2f685e71b9d178e2f18dd6983f1ad48264bf7847e09d22cccf230b323afa1f9cbf707e639e4751853f1d3d0fce1f9821d1d7614fc75b4bf79e323a3c29f8f1e977b0c6c3da4bbb8602065475e4a4586ee03f251ec025002603ea51ac0f501de2c2250bc0f501de2c02501c06108ae4d0a4fdc0ef165927de682862d1b4127c66b5851f1b2927b66cc949b1b65279669a861e937b222c781441b8c520fb420d88ba936b097c3a682c2936319a496f499d8c6a027a3cac34f0f29265e2498bbc930f46dca2e49778486224440a4973861252a24b7c48b06ee128a4abc5b7100e45fa4a9c1ab02aa045c8164539831e14e249bc23f0c4524be1fc862290db21b4184830f147924b60c38fd0924710d428091c68e531ca47a08ce8924310ac32b84590c45246e276813891430a3445049178a1214ca48ac5710b5522b606184531159236606288d8921f02a410948fb85f2092a470c6cf0cd2187246cc29324c123361de92b491734d4c12546198aee18642ea48ad87b24aba452c21904e9228613382b691370a7422e865281bf044c06e80de850b14342684233850a08ca44ac5c526d5222e77c83bd1e2920de358883690f718bc3168bd08ea71d4c7964879926e0c0462f4873861224da436ca4514a521ae6128cb490cb0c3c60f4853a71e29f2426c50f01fd20f641e80ef01ea2b3a41eca3501ee285a41bc6b30d6a31423e3cf3120051f163e2900b08263cd23e2c417081a3cca3c8c04107351e2601f81028e3311741dc46599dd23ab410e8e968cab0bf40c382f68ca3288c07a8b048c4b388c709821f1c1d02b60568ee88c13478c74745d9995a07e22ccc21d1d4d153e81590a1059642d2292ce7907e7087473d43a59c5e0e94720413781c204da1d2c21f1c590b964b783a505ca0e9474a43cd98860c0464443c7989a0c0464843a592de088410e8eaa85cb087c74842838786454a12cc42909d621520ffc399004e07fa118c3c70b4908be07b91f8837b45e48f491748197032c466409981de5142010c5171f89000e010800300b601740738165045d000e71380028043008404c808f24c600840d881bd045f21e407788b8837b000c34a82dd001a007401081b101f638c2010c099011e00840db850d10f226f4722898681a319e48c240218132023c2818972802b0fb4314859909c5000e5068003013a00841dc809d0042000c1d88003013a0054030805b00420074006805f003e01742ef81bd03f646bc861884305fa524c1e68743020219c419d8339086a05941d28fcf26ee07dc2d480d0837b430c118822f0132023c0de82e50506026404781bd001a0074080805b00ba05949bb825900b601740b286b51bea37bc6fb814511150a0e28b828285cb248442691a712350a0e02d805d001a0074080816526ee0b143af87590e421dec172828310d625dc8d3899685cb20f445091a711350a0e030819b114a475c7ea83350c120b9448742598132023c0de805b00ba003400e810102ca4ddc8fc42318462136c001822f013a0264047806100b60074006805d0bbe070c1e684cb0e8606f4080843502ca1442118c68f013a008402f805d04620bf43388fdd264d08c61178099011e016c00e800d00ba177c0e184cb037a04040b29377013a026c030805f00ba145ca4782fd0caa0bfc366867309f6248c4d8895710c9070e34786a681a303440e1422f800602740108a0d0762300c1dc422da3da13a2115c06100be1892093d2f10c41033e04e809909fe132429940c789261392038c1471ead000e06385df0a4a000c02f805d0bbe01c4111948f06360bf419c854f0cda1aa44fd4071a6ca000e00180cf04563f3c093831b001a007c2ef81f700e22fdc47d422b813602641118324824f033c00180c71e8a027404d809900b6017c02e85df065a19446ab854f0cda27c44fd82830d520cec46c917d043e22b47098e67028a39f2067c003018e026c00f85df2472026c04c805f00ba3f4c1f986910ca101c602d805f00cf09640338e0d049e384a033c25104a63a52001c0c71e8a018402d805100be017400185d9106e280c496948f26de245411883011cd63b1470b8eef1d9a3944116822b045e02c4220834f02e2033c038808d0db60fb491b8067024d1766063809b003e177c2ec868d0cb215bca0e4659a3e23d1404e809b0ca5176606385d913ee153e04d80c71e8a027432c801f0426153c78445d99e8a027404d8655273908c602f805d1d8e08c4737454f8b6a0a0a001c05b00be523c13980028a4b023c00a8099013a026c4368f450ade175c2ec86910ca9112604d809900060c921f9c66d122d0e96006801d01f60264089805b00ba254c44a885302123c920e1c05b00ba05940308fe12002163c43d8f3281a3016c798806100b610d402f8fe31fde3cd44979002818f031c0e18099003a003400f80d1050616d4439811311b207f41d28109043a39221f7c30f10310a0e04d809d0cae026c00f821307dd034604d801f0426034414183ef9d7e16c44fb42838d760264030801d00be16d44f283a502260a0c43981091c9a) (ReplayFast.packedGroup 6 0x260e7158e2d043638ba45ac9830a1222d24c1c50514124fdc4c145258a4a3a3a263c2d7098d25a626d840092870c047bb9174917f1acc3ea48758c5a275a375c6eb23a1131e43a80170016131c2508101117e012c00580170942040477285571f01131e02584c71d1a25a2263c9431dca131c02141c5838a410a7b8c4cd00853d962bb8ec58c824ec217ecec52095090e12182fc9a430c6ca478d209ec3352c6354f578c3a188c14c885a9e9b0a5c7134f41831a49648c14f359152077c49c4f3387061692798c5fb09961a9a796d1c905a92c862ba81cb0b4d051e8d58a030c3905165908147028a3f5a590ce0702863d82587cb15161e148c59040b989fa141424f40b181623e2c05c8f7c816302c4059910290ff21fc63acc7519ba17cc5cf487f99d221fc5d5424f849e3d92792c6cf065d0a0e1df82829e1345248ad83bd22d1328664c8ca10a2a323a77fc16b02ee426a77bc05300b23d32777c67509e713cc22b83649ddb0bdc3b44ecd9ba636846a894b51a293b1e1528c1296ab1a545aa4ec5a28212fc89f449d8276039224dc675093a126c0144ec18da214ea75fcb290c522bea5aacca916aa32c264fc3590706027c201483f8ae2327c6d74789907e1e242d54ebd88661c5275dc93708b248d275bc03903f9209e55a89fb18c232c44138de69d6b44c46a84c638d5e1ad46314eb19b7235fc28f8dd89cb318b49174dbb896e03fa305c23f04e510ee3058dc2862b10ec18a806e95e3017c72c4ae98bfe17f41e891a4826f061c1788136890b024c05384848df71bec5788ae88b2f15840f585969ae335c46dd4cc78a3214546634eaf86360bda755d13d06a64352754ca3501ee289a21fc43f269d266e368899b0da5031606284849d474f941624dc79b8e379a74cc05700a63dc274bd271044d3a5611f809e9d2718bc3168bcc9d232acc2ee45978bca165a741c8dd07061802696cd2d066939f60cb90f29cf747b496e4e798cfe4b92614c309185139be2af93a68cf719ec2f486969cd717dc81a4e679ab618a467a46ff8f9a1dec0cf92070dfe150a21cc0b3087139962b387d89cc30e0c48a4a5195de03bc5284e57a3f6027c728c45908012c2e14f832a90a74e3c42980ef1615393601280130205391e619862d18b5327e32281b493f335344fc4231879e08c24a3c123128e0b1262fc12318bd1bee37d8af186020c3c5784b1d942e03dc5394439881e10e440d414b824603bc66f814a93f727ec55a42e986020ba2413c195104d2bb6138821905c90f2e2d583cb0b4d2a765768c9f163a065454e4233889608ca6a9cb231aa24fdc6eb4b259aa64fdc5924e278cda19cc45c4e2381ba497a704c30f27591a06070813c8b7b1a042de40998a1a0262607c683281d09863158260919b17bc6e2451b8d5e146a44dc0a5181d11062208e08887710ec46645d18ba2226a4bcc45b24f920ce2bb8978873b11341ce418580a620ca09fc185027d386e357920897b30c845ec4cd78d663a0a669c03d1efd23f631388fc93331acc4cc4cc98c5a335a131c62f04c5303e18e8c0e99833304669851f1991385e30e862308ba391a48dc1f9253207f206ac18901aa056448d47cb8cd219c43e5429b8536085a576ce17032e067c5764e17a796293a4ebc37713ad1e3e40094150f821e3c2714e138a3e46e2708c76705a113d6339866b28f213d48e64e0f835e0d1a706c2f527ae52221f7c51f07dd37de934917e853b1a3c9ce8fd3206a0a744e74df587ca4b8c1f14def8bf207ea6f6c56f25ed03c607892109bcb36cc0918b2e9b8f377431b8de08b7b159c31b85bc84cb01a48c582649b6b19040da457b8aee15ec1254daf8c4618746cec2990cad365602b925c9b17042416a48238212208a0eec24303b9355e489931698d731ac3694d2da40a0b42690c31b18d651e2688c1eb12bd33be35a87fc99cf240c9564cb587b211f264bc5c90d553246348852b0c961b3a644c3830b5931ae1a1834113361b4262fd20f18a320a43b682e8984b3bdc2078ef49727018c1288256957300bc0188e9895670d841d846518ca203dc0778a76952f1a443694a6fa3361e741ee4a6186020c3c635479d889a10023c7c40d082246322c9c0a7269915163ea86610b25131611f8f4901124f7220dc03727dd06ee01b807e8133026420d8d911566142c20d8cff0c522cbc27f935b0a0a132c5458d790376331a20dcb2f0a1613fc282841b1a123444249851514de065c8ec87b30f9e33ba20dc50509fe2acc04c8b2f083613141f685451b9a309455c4545899633646128a60898b1e746da441b956618a459784ff26b6141420d878f098a1512411c0ef02361a1e41182c48a8b36740ddc19708ce06ea262d35b0926151428a8dc10ace0e8c3438109249e13123e5c3610769151624988bb0f7a1eec3d987cd241a370423381970a891e3e54b8a47155e124c45d94112419106e5598099165e12cc27f85050f1e2a8423387cb08e62a5c5238aa906e6106a3e5c46728e636d23c7c3bb09ae11cc6e58467032e1f2c6d1856306e62e4c2f883c50f1e03f23e5c3ed0a2a1f2c8b94ab381322cbc28584ff0a0a371c6908daf1bca132c6738ab31b16119c0cb851509261514a2a87ce8133378c597850b18a2026464b869b0a0a13fc2858d2d013229bc0cb8d09100e203c38e87d12426)) (q (ReplayFast.packedGroup 6 0x23e46fc42bb84da0aea63ac67f0d36201c40287590ec631d453d8b771a660b0c084821d05a931d663a83bb0bbe501447c81df1562400c80d4e559caa2e0a0bfc11724b205fc1a14bfb97f62a9a792c50b104137e651785ef154d2b7e6a885ef16ed199e56f85050cce3f824abcd050c5236aa333c6671612289c4ab8b128ccf31d433393ab1bf2356c53d8e670d6228d48fc4df998ea199c34a82dd01fe3aa48988df90ebe1eac98a822f27562d4a333cf250bde2e9c5bb86b10ac6199c5c14f259aa22c8c07b91310ebe1eac98a8d7e8ccf122c3334ddb86362a5a56fd04b0a162b7c63a904b070e3c946ed85df20b2408a825cfe11e4b412c56fcf2515be4ccc91886b10ec22ca47d88ab0a0db2c9c2f08b22a0b313fc51950238d721d84a2f82c29eb72b242f48b269e4b36e46bf8b2310462a9a6b9c45108a63c92681cc6709450f3661f83cd0606340a5a9ccfb0c52362256fc58d280924ee84a90911eb6422c846801b2045232e9e48ade90f3100c27d487390e621e2038c8cb127601c482c4b498d6a1ac45a449f193e214646b94ae195c217842f78b52875f0ebc2994ea381ee0ddc7514c7598ea179a026c04d266532b6656826ea0d303dc9b8505f817609ca57bc69515ed417616e8d20a0a30b749744c7598ea412e2ef856f1412169a823c1e5280940de81b88b4872b1e1c1ca503d81fe381a81bc663094534e669c86c080cb06c40325033814a51ea5d9c6b50d622eca817c71925121b3a815c37f0b49409604f91fb0c8e1002147c219051d3f867f085e92017360c6aa9217164d40267b681b30689376e6ed85e9041d376e6ed86291a31401e1c685a48ddf1bbc60750039562297c3148c8914d53ffe558862b1475378e35786b11bc53ff695c86c081b303646854fef870e16b2147c213051e09ba7f4c34301820ada7f0cfe116ed3f8e8bb8b3a9fc34fdc5644ce1812a02a424145e78bce2d742f48ce08bcf17cc2f38ba49fbf4d2c8f7848293cb08644f24fdd812e37d2069c0db01a534d61098d3511e1310e35a8c429b271bf421a4b0b830e2c2a656d3f504e52d463388cad0b4d2b8665285e916a12b7e6b88d9291d3024c47445d595be148c57045798bae175422d85789d6f09bc75b82729fb319e428c91d49faf063c0554fd58a0a2dda4a3c493128d099631882649fa714346a8464d8c9a192c05540d381a6032a7c5c48b01ee24e42524cdd8d2a354a57bc87f15ee201c3ac8cdd058607ac5ae4cd585ba44d2628c30f2152048c62849c1891a27041624cc3998214642918cc28f1704243c54c298a3220623fbc30f02461fdc2c687f88fef048c3fb4c1781ee4b923fbc81724aa1fda57bc67f0d2d190e32186450155298657b8a61182d2bde1808c28926724cc0da414d829a13a246bcf8b15ee297c46b8cd5198a208e0cb88229fa324743684fcd8d223482043c095010d235e28288d69f17143446b4f89825a3db2578c1af035646a4578813105f53e1619e899a9c3f3e2c207ce1f081e10347c24e1fa232105c7c44017802e387c20684171c393e2e7c5912b0826446a094c787058204a2224c4491a953f2629686530da93f16369948d0da13efe16e83469f7714b47b64fb99bee19d27daca1515653a4633786731d21286607b8a18981b0c6ca3c8c0d0da1051e08490508017002c0a34af180162bc27b0c00b1ec1126e005849a9a43002c690499b8016266a70bc00b1c2d27e600589f89793002c5e44c6b801631aa706c00b1c1925de00589769407002c5014faf801648fa213c00b084d236600588d89eff002c7d74135801604d27bbc00b2541235600588d48f27002c3c94f718016527a1b4c00b06d13db6005918e9a97002c6a54e8f8016447a707c00b224135a60058d68991b002c6464df780165222448c00b112133ce0059328903f002c40f4235801608d265fc00b258502ae00580aa984b002c8c34029801600a224cc00b093129567ff9007097e3ee24ebc93913c526761bb8a549283040491a49358a2a37da499c2a70bb923460ca80ef11a1235e65e8cc5234e297a460c04d20fd22d665f930290eb13449c240fd86ee21d432e865f26fe03f244bc1eb0ac250349cd41e79f6a079a2c8c5910b164e8a14bc24b121a0a5c368488f8aee423a438c2290c3d213e0058c6b063e3d848c78e0e903b19ac1b284f32131131e3239400819308fca168936809b032465e804d0a06198c57b80f726e512f627592ea857318042d3410180162072064c4ff0099028e32082b2812308a44ce404f89fe1342026c6b3199d012e320896c80871acc8c9401b897e0c5200cc0c10571005e6128e18801722d400580432946300c7b6801b009a3ae2005c0430a0a002c26380170202006c02180190096359474781b1112e3ef44eb90688037032445a8043002e002c7b884c9109e24d425e810101ea042490f40198086006400588b503fa33cc064804d0a1214148b788970036250443888d71ee217ec74783a4803722d42828019001607f4284889722de013c026801b1ee217ec8048feb0b6a405200dc00b0a120244283807f0a0a45bc44b8e070146006c27e84010192077c02688c1111e24d44998209244e104c7f44e8f898e012c772833f1ac928260ef94048df338c47348e151dba3b8437c8ee68617081c18582d0916b22d402149d7809a) (q (ReplayFast.packedGroup 6 0x2cf65658b6b00d22cf28f2ceb304363b3a8f1c57712653b1e7638cb0a3b3177c41988aa8c3315c434886410c3224ca8ebd31b0c01110637e8440a3932e3c5c18c771731110638c8620869f0dfc7c34009869e002422051c78c92191c05551778d1645da15dc0390575174e348864100961b448c392e0875f1a444b686d10ba6063c1d751b999ea18c45ee51b78aee46ce3488641231e36d48cd85dc9b0b36145cf51aba6a60a5a8b8c31d22e1464e68c862d1b9d463e32081d31bd546361f391faa30b1a443208db500961b4422b831f0a654276320909d21964ee257fd18515fe124c580518b864a08ca30cc09f25d617dc0e98618a13b4274301518788ae36d247ec48b11f94616246848b16193a0e7418914a2f7066c49a5177a49e15a26c2c62d16d130e6344868b1b092c8610a90cb164130be59d863116d1291646e8915070e18023ebc40125d5198634b8699100e1acc33086b5220e1f5c61c8a45185d45be2ef88150ccd3f2605280a7063e3f2289ad135182545a644d933c864b19046f5804b17fa08e4192511fa23e20ca8b3d1f30b7d456e0bc85aa98fb31f46fa514986e2299a749ce931a45451622c86cea287188c30e864926793b06812835923f50c9629683248daf13043674245848a3fc405280a90c923b0436b51418c3e18842be8400a27f04ec0c381890da544d63188d2294a32944617512787f6448e323861c883706ec20d8097222944661d08cf494bf36e43168d0c86bb430452f417986ba05e2363c6c70982187268bc40110aa446243dc87b1a2d448622f8daea23f1d145dc4c1d8c5a1ae2432cc1d0612219268bcd170c623022869c7d5206e0eaa196c2f70caa0cb2435c3cd078e1bac4354f299572388252ed0d31c81267652b899d14b93c2627f8117014e2802708c30f061230626e0c0a92799328e6b193931ab531667948dd6983b31641808ca29057025404b8656878f30741e346c18d0a1b04708882a983b0c3c1848c1c9a8b1abc8d949f193e237021d5c6af0d663512141cf09050645141e0914286bf0d7c1d58dae9e5318b46914ea59e5209ba3a9cea51ac11bee3a986faa23729ac3168aa68b37166c98b83771a31446632386d4a22b0ee41ee51078d661ad46274da3a50e368a1fbc3f70c453a4e1bb8d609b533a4c60286311a2927c64f88da90a2a361a6e0c9f11b81440ea4e869aa1e7115c367439987323be2678c37306ea33c2877c3f723f5031695b80c49d530e4c84a43999d520e62875caeb08561662800c30f14513c4626f8f108f8f082451147c58f8a1f1c80050db9732119c5b44ef99df23c541e18f1ca1af117436750d3a4f2397a868c5312182291c8b350c1a1822a7a867c2a726824baa865c1d3192e027a862ce8111ad2bae5758ce2a183119c53550b5a16a16cc2da9128a16b432c2d890d6a143248430f509d854e171c975509b8532091284cc61f0c42018408050959cc6235a038c20900e1424e108923b0689424675c937d1d41423e2d189bca11b156490d41ff8b4607fa845c0af24553b0e88990450596434a754c357238939fe04a80a5036d33669488b7a848f099c1234cc7889e0312661c3b1137933066618cc1198e3362737cee31dd20f0c76e4d4f88fa26f24eec4bf225114e629c89dc99a349b49a09400986349640c686d2963f17d40fd4aeba73233aa4f6c4671a4527766ba8dcb0a4627b229cd49b13ba27b2197c18f0a7202a41974a9d8186120a549c2930ca529e61ba8cd12655294661685151861293e59181231b41121e698848722f5151634b88070ef21f5c2a24a398d6a1a6251bc05f00b609d23ecc5670c6e1f62516c1df150d2436336890d05de1b42512c6950c0118367708eeb0c1a3b0a332c49328190b7e44885aa84672bac333867f0d2e201c3ac8a51145a08cca2e8a3884672bac5288a2d04662894333867f0d2e201c3ac82df226229e216fc5050cce19fc34b88070eb21a5416f8aeb14a2293c51682330586077c4088781153a06e475442338a1a29e4333867f0d2e201c3ac82c312ea2c7c0ef850315261acc24686651cde28da102c20504652bae5288d4f0cce19fc34b88070eb2289c7db8a6b0a1644c453d4a518cce353c528867f0d2e201c3ac8505193a0b12528c69505be19fc34b88070eb2294457581b91cfd2bae0ca8aea9a9f1424286869509a6353a842c275278e09da815c6b120fd3aa619b82a1043609bc0e990849a9f1a546664c9d9d5228d453d4a5194a20b1258fcd4f277e2a92577c62914d518e62459294841b159c31c820c95d72bbc0cf8b1e94972ac482c8b2889632bac9e88a4b1939112618d8448834f02dc0d340d9896203627bfc5fb13613d362b9902a9def015477b42ef85de3d320afc15f096a03fa394c7290c3d254e0af8952887f09fc21f4bd980b63dfa1b4d48f06d12f2e0528bd88c5f18bc5e5429d8bea0a724bbc05f12ed416633f90fa97270a845c94135a91e04d20d3c16f034d3dc635a895e9637523c7b84aeb95d628840cf8b1a9d2319ac748504b8cce20dc83f439b807e0e6a811c37506e6298a80dc64b1ec133ce333869895c7134c89a432186460c8467940f18d6a196c33186b115c630f40788a40a00715a46994fe186363f42764cc5d0bc2316a63acb4b0bde316a333c6670a1a31d26fcc9ff1d9227aa63acc7515be) (ReplayFast.packedGroup 6 0xabc072804d1fa1096e12d904a81f328cc59c867f0d2e201c12680f906d616ac2af856f07221ff207ccb390cfe1a5c403873d01f20f3220cca33167219fc34b880708320dac2d5855f0ce219a42b787fd07220c6c8404391967219fc34b880d0fc610842468d63072233d2210cdb31b561f646d24419967219fc34b88070f761cf41e68d031ab635246a083ed27850f3688c8d0481f32ce433f8697100e1cf41e2825b101e1f4440687e30f320e448ae84a9074203e46cc8dab0fb236947358ccf140e50d4243852108410e4659c867f0d2e20343f18d5b1a9235043ec8fd91aaa39ac1f4425b9cce0e844ab413d8d2a006411d830d0a1224541b5808911ba19fc59c8697101a1e341c882d906fe180412d8327027a3b6a1c8cb39061a006411d8571122a1ca40448f45214a08e633f8697100e1cf43b6823904520dac1c882ed118a0b9c09082ff078a4b9407383cd0356471c055861d224e345a1e6c16504d20d121e2cdb30742358a1c8cc53074230fa186c50300310c2e2ba8f7700ee432211dcb391b3e0c2c11d94590cfe2ce45d98698861700645f7823b803224541b58b390a0619fc34b8d9f100e1cf45ee83a117e906fe33f8c1680332ce433f8019193a4b920a1cb7722622b2200cc019070e245459c867f14961ac41e6907e826b1acc358849a809b0bfc9b64019809a2ce434e88070832006434a8f8707223a940e98143093a04d4999935f0d6230cc1c78d1c826b32dc59c869d100e19fc4028763230220343c6876d0d2a3e1c1c88ea500be08a41c0836b0b060f14232846d037e0abc1858605061a34944628c331bee08ec67d86c3132e0bfc09a8d04861b017c7c38391070212cc2578f1d0c0216743488fb911710c2e4b286cb0452093468e8633047e30cc18582e7061a1e0a24ec04d0a0a34320a4c6b320fd013659c86951f0e0dac25b8149093a01320a4c6950a0a10647c383911d4a2ce434e88070eda3edc0a444b796721a74403876d08321a547c383911d4a08a41b585050c52052424e8ce311ba08fc3008c27118a4274675449d8d3a20343c68467078906fe2599090829308a46e188dd047e180462b88c5213a372a0a1c419096e141400c8143056206fc5b48b39093a2b2433f8697101e1f444038759058a23040a48d30837f2ce433f8697101e1f444038759058a2da40df847d15922d745d390db1a6224540a4871509663e9a0a1cb390cfe1a5c2828419096e09dc13780630452050c5b4849d967219fc34b88070f321de47db88c1117e436c24e836b0841050e4038759037e0b145b4880f0fa2201c3b68ac916ba2e9c698835102860bb45a544b78a0a2e6220cc50508fa106459c869d100e203c3ac87d1096e130426a8bbf179a119c34a907f05ba380226ac50517fd13060f29304896f141434a945911ba180425b945d177e2f34a1a909d17d2147c60a44b7a8ba2ffa24ec915093713fc5c6441996721414617847d00321a5434e867f101e1f445cc8b5d16d250d486d929120fe307c2898bad1c0a2d2c6ed8600879b18a457d90fb14d507768f792ea8033006428086950466245446e81dd00320f3416c838d06d615c41e3832710d63b6a1e6d0cb0706186430043c7847e1ca20bcc52d0155006634a823303ba0dfc7628915071e0c9c1b58b390cfe006434b88070e7a13541e691d1078d006627f8018827b298443283c508ce00ae7088d2480333b14119891503ba0e3c7b3869506fe0c9c126836b11ba15c459c867f003252cc8e782c1027a23ec0bc85cd0b8a0b64975886b06b2108c260930b1ad2444c7c190c7221e41e488b8699005605d4023841905121c1a00cc233122a0e0472b8233122a077434a8ec5071e0c9c00c85050a620b648889133078e219428a851f19360c0462a4019846619fc34a837f16721a5c40291810d2a08cc0ee823d0ae23cdc48a83811e8a0b6c25b802909323b1433f838f064e237459c90cb0c02126c3368681126618d451889c31db63b5c00c86fa893712dc1c0889525d6100478480a709390e3e795803b17ed0dfe46e891507ae333212dc57123650776119891506d623742b88b390d2a2d9416c90cb056a096c30c8cd91bda0dfc1c789630c6a17140ee832710d62d641948b4d16f507762b88f451bee077424d4cd98466245446e8b651a72432c30c82b50d2a0b641b58b3913861a74403873d185e336269cc4ff04b528c669c8a3096b342ac863821b2201096e1198b65167224541b58b591bda3b1434e8779100e1cf4869867f1a06096a762c23316ca2374865861896b308cc46e8b6521961a5416c82b5167215c45ac8ec5138630bc9488bac83bb0af40ee4d9f83ca4e8a66cd03719b1096e34b88070eb2358c5ee825b190d27ce32d89f284b70c24161825b0dd132f69408ad8899f0f5c2674bbb9aaa34cc1d18cbc96cb1a546668233122a237434a83d70c012d662e3919b25d506ee75281bb012a092a0eec8dd219607720bcc69302f1135626a8d9e969b1bac6c74acd8cf21abc9338699100e2b34a11862d16652ce62ef88dd0ccd2b3659c863116c928c65188acd16b22eec5a651f59cc60f7c46b4ec79d8e2eaa8adc6b5187d23ee2b8915a851b252490e42499aba0a3447d4245848a09228ebd1d70b4d47ce320809ea3df3d148e34cc39986235a8f6c45308a21b528f4c0691825)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1abc70d8309232e064c0cc80d1102609fc22589ac8a8b151432e865b20b51a063168ea28417082c92b452f8bc2501c60543fd8a5e0ff44704679a80e3052330c71507b918fe811899c8c6719fc928860f954e3ec459145e981ea275a0ecc1d912190836344820c8ae715f489343f78afa0fda2a7cf7f1e6112de35987f6883b1aec7fe441588be2bc21f7c6b325810e9e34183ee811f023c8044353815220fa144c6831c2508160a08b1c80bb017470640f9817a2f62017c205082a03e401784b705620a24320864b08390a261028019082a03e418d84b7005e0ce4158831f0446471c14440fd85ba213a017c019040a078407e841501f20c6c1d384b70a1a00bc18f896d06a6208433f8660883b0c6c18f8d4b00b63eca1a9c51713123db2017c2050032078407e841501f20c6c1d384b726760ce418e831f02821a542fe829b044642bc86a90971eda00bc144c82103c21072017c437227a0a2412686bb0c0a153c22b8cbf08b61884897835304d202dc31f8f8f0fe200bc76a454f8c0a10dc89e8289008e1aec89c88e102de466c2268353225e27d431f80b71f5912de102801903c203f420a82770d2a05847df448385ba238a07cc019040a078407e869501f241442818483152e192c16e91a90685120e24182050d2a00640f080fd082a106415780f90a0612dc41b8821123a19dc82644b7840a1a5420a8419056203e4a4784b70d220b7480d44b7840a1a5400c81e101fa105420c82af090603e428190510c6a20842fe86ab0ca6117c9f48ad30242036c1148633239214343df854f03d63b3207cc0190906208410281e101fa1b4433b850301f220dc34c40f9840a00640f080fd0a061b4433b84830a1a1a5c40387bb01f2006410281e101fa120c281882120fe3d744cf4483882a1a54102801903c203f420c82b10c32120c3208223238e06aca2044838a1a106415885730da21b5433486910a0618742fe919b10aa115c24183df1d51105600c82051b5210541d384b70bd20c6c82545e98d2a10649ab92b715261a4416e8c6a882b0e9c102801903c203f425b8695082a0c6c41b8da920fd12de1d38019040a078407e86950a120b742e980191b52107634a85fd1c0641fa20ac4190daa4aac95b8916874f081400c81e10a0603f20f0c6950cce227409ad18f23b103f620a820500320e9c6c2841d01fa41fc35a8b4a81fb0c6c2908d850cfe1a5c40380fd026a41fa07ec1e101f9107600c8ac527ee41fc5b986b50d622d1c26a8b9c874f081420a83a7090e006420e8cdd09fe441c83f8019083a337427f84b714bd17167b6826e896f391c4fb8a4f18ee35fa20ec31b0a4220848158dd2874f10541028019096e36141d3841d0a0a19fc2e2441d8d2a0c6ca4784fd0a42107431a8b8f16d22e0c5d385630c1d0e9e6c283a70cfe28e45a344b7896e121e33f84870d2d171627e86608ae72ff4111841c896f006433f8697100e14143ac84b6883b1b54295852d1eda10621d3c69506360e9ca4784fd083a18d42908d151afe36846e9860f0ace373c6488fbb1bb5148611f81a915a5107618d948f23fa2ff436a8fc90a563db220ac019082a36a47ae89fd1675105600c867f173e1e7c60243a785ba283a102c3a7040a17bc00c849d0d5e15cc8328b82840b006420e83a7093a081433384150c32148220ac695003210741d38667082a0814290cdb918b60c3c5be8e54882b000c1a8823f1e560ac4009889d0aee0acc75d84c10c8608be646813305f508161d380190a0a142424e86af040a17bc5bb8ac91b0a08ba102c41d074e006420a90f51b0a19e433385050c0a09342f48c5b096e35445918757061e03dc8c0876324aa483c17394ab040a382220ac41d074e199c00c86951e56004c44e857709fa13021d3c415074e14847ae8bac8a4318b46924415874e00646ec43a78a42143433c86af00320e9c2b98698874f171400c8db91a2a19e46a892911d6235fc8ea8415074d18ce6e18d8918ee36aa30cc35117ee429402d80770936323475d8671020204bc97645c58a12148600c8521252215ce4668d848a434a4488d867921f62c8a26ac23f1e56003c00984ff098219c49ed92ec898324dc75d8400896f3ad459140fd96ce03f45ba449b847e032417d91fd08b23e2220ec019083a126c24ec7f31bb1126e6d490f4884331ec602441d8032107400c8421093621ec4d3449b803237142104487900e11963ac8974884310742108464883b2b3420e44659b3e3022210cda92521107659f89fd1745106616e8340879b28543a34391a5961caa1bfce6720fd0c3686d8b5c837707948534037806e06ea185c6b50d6230f212dc6b50d62311a11dd1e51d3508e62b985aa841f39fc1a2413d8b560f5c2d3409181ee3afa026c0d70f1100660268019061a024207ccb77174e2da45c7848d0839024633f8b391466083c34c401981f22ce433f8695003204f4044830d04721a5c46e804d012246dc1bf86008473006409e830d0ae224543948b39214a02242b88f45047104f61868b390cfe1a5c3bc804d185e04f2048c8070eda024209ec8bf171d02465d68b4b1e72024446240f98a1a0062026c0190a1a006409e823304760c3459c867f0d2e20143b18509100e1cf41988141083203e412d836b0b5619bc33886690aea15bc14b90c9044609bc0ad81630616) (ReplayFast.packedGroup 6 0x14c24d6cba103ca301a1a7c695069e00624d3c6670bbe282446e492f8a1e00621b7d08705890c1e2b892f9047e48d449b90ef163637dc6f9836f060d0f1e249852307dd0e3e2b88089047e24541e3892f071d1fd634282d11a021fd23c5c30f0f1526761048f2d28b90a562b782950e871a3c2fa86a70ade11cc14e83570e8651924cbc8dd21d5258e3468bbd28f2255c2398de90539255e18d890d0da251e44998a93012a0a641a2827302c2466249ec20928ba07948764933921a3f42491c0f5127a1bfa48bc1df005d2436044852091f70f14260474d9bd6074c8f14743939e02a43a1426183ca09843a6945c8e571cac654411382262a9a473c1f503e600a2471cecf1e0e087c7594289861e0a22470c0bb27e9237e2cf899291b716cc10f8ba49197504c5eb48c183c208ca43dcee11dce137c734486b9b4e08245c8480b9016232c6c040079df2001c6a343f986360fe42904717a5da19c449b4655870e2452196c5010ae23a5411f92f907ee2c6c6fb829f25da19541968717197121867da83b090ab171c9a0483f85e24c9240cc0572071204e4a491b49017232c6d141818302060c8c147fd942620ac99a865686c30d8481747f7897e3c6a307d29d1802003c012860e8fe72acc4de47f1a37e11fa3eccf1d1d72087c76947478e8e10023dfc4bb0cd61a9a1b2c3651b5d126624c84ba8f3f0a6c35591f08f1b49b49a086ce8f132f342338bfe8f07114c32b438d871a16b23adc50b00311d3e40583468e03117c38047358a6210ac5758cc122751cae5cf82a518090a062fb86fd06be1c6497541c7838e0a046ca4145828a418c0a28f4f1f8d1a6634c83428e5315d40f985aa8e4b28f45814707a0be32b237dca9d07b91b8e371930089b34b6426c80ff20211b8e90188a88dc315c485046df8d5e1acc6b746d98f96488c2d246cb88aa385a0e5c1cb13c91b0e28c8b6282a3477c0a84699a57a0d0233cc51f0d061abc9f18f13103119760f681eb1675044e0f681eb1455018e08982c703be09dc13780630452054492082e682271d5c3af92550e420b9c0a8822900c609ca06fc0df23b6044a322c747080d18ce35a86b1148118be34185231a89183e2858397097517b63578c428b1b1abc7e0452f88a60f72294cdc913da33a223cc09708f2445224dccc712450eb684190bb217242f429f8cf085b7448430e41e189360eb42f78583005e07846c282da875b126c2f78a2f0a16160c8bc88070e7a1d6456f80f522ba163c163435f875a0d7a25bc50f028512c650191448937050c28783f487f3126c30543f5860a00ba1e2c02726910d5663f8c8c864b14340a142e98a12050a0f7c1f9005d050e0a18583078a0ba4119869503de12c4051889c86432ee40e9883283df050c2c183c505d217bc2f0823303de19fc190832507ea03e40ef82c30eae1d8c365849d049a0c24392835514b2296c3ad816b0c6a09fc22580b5056627d43a743f587ea30546d986b328950fd62c1862f08410c860a18583078a2d52174c67f0286177c0f783c504660ba41908bb91b6a447c419873504520fe48c58203073e0fd425b852922ea479c8ff452998a631248bd8c56896f06f457243f5991e326465084931e010c862f0858315c241b462e830111a22fea174c67f02860f1411981ef06420fd42bb85290a023d9c2978301096e379417487f90ee6163435c44b78bde12dc5c7452f8b0631d2294cc23196612dc1878c9912c624bc31a822922490fd60a181ef0a0214ba190c861028501e611f8bf700f201d41fb805b1bee2c6c32a8321238e0fd431040f9847e0d445fb83f700b601e46fb8b1b1b8203e2196c23f06590f1633f81430cce17b42ef81ef0b062bdc28383c50a1614a4320857712c60eba1e2c1ef0a160f12297c5e11bbe369462e84b7164d0f160f781430bde199c25880030a0e14a42bb8501078a08fc75d9321191a0bec09091c8878b3d9c34d904d100e162c2c6873d19ce0f12294c5e1201512c60f781430962141c2c181ef0bbe199c2f688d70d2a14a444e83af8c8215dc1d745298cce0fe46da852e896319e40a192ad21ea201c2c688ec828712c433f8697100e1d6416181eb028512c628581ee890f2b5c0df8bda86df08fc8868ebb26423232192c50103df160c0f74307847e0acc322832c83df0c1c2f781ef16d10c1e068830583be4e8a0f7c1ef03c207bc31680d105b7077c24e86af12bd07be31680d103be16520f1c3e711cd03460f78019005e034418281e30d2a419416d81b9096237f2182c1e301a200bc00c8305060e1274192836f0d6636821b7c7d523ba183a192c2330d2a14a4025889c860f00640688632860b078c87a41ef81a200646bf41e38032078c82c911a83c7034400c8b228333004c2604037806e42120c9c77b0efa27cc3e94135a21a1b641a840d181a217bc243412b81460c92068c0d116d103ae5438b4281a300bc1198605003218b407585e116aa2b245d28135175a237c46d80d081d718b4095859503c607bc2a2837706de064c33f907f0d2e1acc35a88050ec61b2c075819909fe14145c4419996e213f45b74193958213fc83f86b3158504ae0178233005e2af431689fd20fe1a0459886b5169e13545a040eb8cfe1a5c4088781100e1d6438e80eb24ea410490086e10dbe0c1c18286e3246e04ac921902081a3)) (q (ReplayFast.packedGroup 6 0xb4353868f1b05119e2878466927b07ac5b944678a1211f466281539aea3c542338cfa805b16bc0168cc5127a054c2ff493d8a1e1e24284847c8f1347149118ef882a7054c2d7850f0a1a2904248c21502af082475c41538a1200b42878cc508fa054c3c48f1482a717ac49e402d8922054c2fd8be9005a35fa0a9c4910d4e4e14336867715122ecc5f48d8f177a08244ce8b91020e0bfc1878c4905f2054c0ab8d6497673b9424886a70cd24e142d78bdb179a2f6419f82e50d5608645628dbf0c3e2eca5edcee5151216bc5ed833f0fb208644ac806717d12f6e0b280db1ac92f6635384910b5e2f345ec85090b5e124495b8df50a1e4d2a5ecc2e505360d125e6c1f90eea26c499749f983d633d410489f895db523c4214491892217ec2ef8aec977b03d42868d3295db35fc104850f03d633ec4fcc62d0449124635393850b5e140c28491b109221ce429c820921d1124635385090a0614342878669270a16bc2228fcf177a2bb45df89f912a60d1417f8a891b1e35b469984911ae92efe1e2879112b92ef60b18161177335945444bb397da18dc5f34bad8f220f725d5c993265d243e1da83b7004e243a5d3cead041216fa5d2c2091d5a29b614d87390681052e5368d07029630d25b9c1e517c52c6628a8b1889c333b45a784e116e52a5e54b8aac9747171c08a940097430b942df4b9d8bf6415a038caa300e2288252dca5b06124c2410d87f4819315c430f86e1105603225cccf4d07892e468e582c4971b1a3c90c4b89a92e100a50cc67f23ba1de41618a190d2d2e0e5c18a2093930c1c48689c88ad714642b54b8383d616fa57cc62d1a2118fe4c883bb06e60dd431f80ef15f103ee4e185be807f00fc51e80fb284a167406b4b65899a3252564c6691e6528be2b8900687df0fb41f745bf96ca14342df8b99159228ba5b2ca2f16ca2dda447cf45111d28ee74e8a3a87ef017c1fb4819808e2062070c0e11cb922964ac88a496e3029c5b84b7b81ba4a7223fc0c308fd2dd633f8c38907f061c41f441d8c0a1072413c82716592dce35991768ddf014c84546c78cd21b1a1ccc3bb073115f635786ee882b06c420a435f8afa0d7a5b8c0a91ae507fe02081fe811f024c0474b6f899a46925b4c1df16cf143c01745bf8a1216fc517437186e2235a5b2d1a71705276e1f389db0ead2b26564882317052d8e077944c8b7f2b245c18fb10ebe1eac2df8fd4892312444644a39932604e2196c5711e8a24dc0448427065a3d2202ec05d147108b6091822d05d52726287832c8797190434889c9079513761be84dc96bb51a41a281830c992d665018db4911f223c1c74b559d2e0b0a49cc3730c5a17c40f5924712e9079e07a893922b900b60f38974803700b47038e351c7e389471d801b1c6d00b601680351c31129e49c84a6967b4b640a189908adb270c59e856c9283471c4a04b4f97c215a25a6d2f700312d2e287911a8eb7077c3ad4b47870e45ba59dc38716752d0e22d90d696833dc451f4b3fa34a0cec8c14b3b8bee20520e1c5f503852cc66d692d0963b07ac6644b0383a648a41374445a5ce49641a241f7803e00347e781f688871114221844b22a111168a7844522bd2bee37186510746347a57bc0f714352bd698a915d06e23312578cd9b0b4d2b9617b82fb057e0de2570cf0f215924fe910928d127d2b7e910840095af42d47554a3b991a0bda4d6c9ad215d21c62bb887093fb06cc0d69171192202aa321c643056515b696c903c834306842b68546879719048b8804b0d220f2a4c4c6951d060062486c31b121923e67308018911f15c449b81f303ea3d241ff802890b7082475647458c821d321e5c56f23e6223c4c4874510b64cf41e58e90872f01041cb84cb0f2120c603b82728cbb4914775429d88e61cdc14e804125ad108623983c987920a72170c309106106ee0fc8421180a0b840dd442188422b5c32e89fd0b2a36a42858bdd11f228ea4fecad7084227f2395c5070a120342210cad703f2108416c940703770ad439581bb173d2b5e15a8ec703f226b417090a6949f0b9452789c2959b085c34889c6942b1c6450a8ce4958b3b6479182211d4d16d6872916d0b72455a2a9d0e70b6a4562209d14d1f56104c8b2447f8aa611fa561c46711ad202622788089583117c0554abd89fe46f254bcaa70bc22ad2530c50b08f9297e8c184d294b31c2408f4a57a4421dd424f4a4f8d4a4242520c7291a9a17eca594a1983be2ce24cbc50f0a163272371ca1914ae03bc57a443b85ba1a62147c50f071a3274287838d01fe169c33485ad206a23746a68a4f0a0e2904147850108660abc8648fe108762eb45bb8ac9145e2e643718b8e8877237421586590b32265c19f8e291c8217ac21d8aad032e2c9a527c5a7206a19a433788dd021a0b5c11986590d522eaa525cb1307462c9a004c04900b20022520c43304ed0fde6fb8e26819336b4656405da21a08fc8fe80c903520fdc33682fb2642116446a919d00b928e611f91fd019206a48cf84591056467465646e3832e1b8a0a8c0ef1f62065c0a844e98452463427449dda27627748244a318b460e4a228c4511fad0396337867101c9281e0848a070d4a28ae78183bb076a009494e8e5a940f0eec78383b5004a4a7472f49f3802246824f6c4db0a6126b6a1c89ac93cb26f446b49d789da) (ReplayFast.packedGroup 6 0x3fc1dd86a10bf6204c1e2899326c61e44014929d14de00e423083dd0e1e3bdc38c8c9d0f8a10fa03ec02d000e034c2df807d017e0d12069c5051806152c63e85fb078a1e4445283dc817f13f41c882bb0a0a142407f8c030aba11dc450919d228202fc1e28993177e1e441dc929d0bbe35944e0875514a902fe2ae84772282300c4ac81df0bf61a9c336866905ee08c42d2836b017e4a74778816901a606a40ff8853061e17520ffc0ff085d06a63289225160905a607f90dd0ca238fa05fc0ff1aca06a452187a515de3dc203ecee5180625640ef85050a1203fc29e80070b7e0cc417f833924b207dc6b2807d0aba11dc23d80bf191a1cb452182c30ff21d5c0b4925505ce08a413c827303f248842fd83b90c12238c31281a912c2111c377407d89fa1414601854b031e31f429d85fb08b60f145d640719b5201c403e41678b321ce456240c59c5a087471540a1842e02a4050407d9fca19444c882090449001e283800680e307ac2aa81131e4e232a003c071000e031403e81f8818b001c5c680710a1e059c0628ee50e720ce401680cb2556045c859909f059640a2062c00700e2143c426850b0189059e2fd9306818b16fc01680c503ca20f47f98221202a17ec3a840cb8aaa044c4118b94818b32747f24007909a01c4285850f000e16fc75081e5107a38f2003d22103f2070c1da80cb11ae0314003842d0f110316062908e819748840fc81c3076a25643ba929d0b7e1f640ff843480e321340b380710196140435391b10d1e4e141b4842d132e1e24660901286d32e6400388d6819701c442681670a02143c28585bf1dca0f3c0e181f50b4625641c2833f067209b4133843911ae168c8478eb9090a109408b83690276032a21cd0cf09350e160168445086a33441c2443591ae26f42428e3d1cb63c0c8468d5f15f50f3e0b385010a163b94350881300e20f14a0d81fd007210d42ff83cf11ae46144de84850c26303419c829704e50f3e0b3802d0a02264c94e83858a623c6c72d8109148d01c60b381df0a02143c28585bf1dca01c42ef86a10bf617e440983c526c607f4991803908f20f3c1ee8475070a23546a59199068a0a845aa43858a02142c426850f07090f3e1e78d92870b14c429c8c9d202501c6426816703be140428785bf1dca1a9c5cc866d0cd21a3c799895912ba4d8c4c9836b08660e14216929d0052246c6fa83e3039a0cfc19c80a708823bb46b2807116b62ac2146c99110a6286c32881e98d5e225a0d4d0dd0ca2404a0b3c501049a143c426850b0b7e3b942f2818d0a6246c48df938523320a3420d83390352184c8f888d7234621540b38ef112c23a844de8eb903d210cc21482871c423c3421c8f14883742442df41a98a02142c426850f0bca14c49c285f91dca46c48df9199031a359419c82af0c2647c43da8fd1031206a450a841b13e7249c513441b9d7a106a146c28d212517962f281c3260e17ec4f9810713e3074c39c826e820f16fc0168ee521220cfc78d8a4713e233046b283a3020e28aa4f9c5bf1dca28d48c145e58b7e3b942f289f32306461451ac3390f3e42424f9c5bf193a27ca50dc493040a2bfa2f2c5bf14361a3c51a8991138217943284a358d1a27cc2df4a1b8b7e3b9435385df1436460ca008339192e27044c14a1b8bbe16fc4e089f39fca07ac4059012938326444678b0686c31a341b048a588b64a242fc91ae909b142c426475183ca07aca048bd6886b0a9c3a884348cd707940f58c048ccb1acc33244fb9046054e8d38d48805b00b42df403b993a38aa016c4fb00761a3c35385f9005a054c64e8e3c89f700b407f803b0d1e1a9c2fc8153998a1414285847d02a500ee6c1803b0412256475c403b8076360a05cc1eb0bca355a01dc209005a00ec4f982151d7100ee01680b9151200ec5888d7b01de07ac7f242258bca089201dc02d007602e454484fb01de2c4a27dcfe5127a2294217c2091fd502e605c85fb0d4e19a42d38a891dca256405c85fb085e127e19f87d8885f02e42fd86a70cd216941b5854f12b219ac01680ff192a359406d8117031a11140528093014e228432b8c9f09f628d47f582091a5e27046b5407d8bf62b24353403b817200b4217803b043208544ac82170e72004404a826f00f910be2fd86a7085e19a479985a704623f749fa403b805a00ec4018993078a492c01c81fd253a073c0e8849f11c22ee224fcee50a16140424f87d908631a8433a403b817200ec218850b005a3b9407f8a6714362a145418a71041207ac07b8fda94cf299c6b24431a53a045c01280a7077210cc20dc43107b900ee0168839005a106c01d8ed72121106e77280b9005a106c533c33f2121106e20d8bb890734a74222800f1dad106e51e841a815f07ac533406b815e01ac7f586f1008e20e221fce2d1c5e011c721843f1c752dce10c8ed105360bda248c31f184902fe05f843127e9032e6b280cb0f8d02e66c180b904123ae43cf82191da20a6c54582f71de20c3c52140b9998a360c2f5802d092208240738ee51d72085410b8023004e4a746b28f1d1cfe1a8405c810c8923360c0168e3d13e612424cec0ff1c7925160f5862d06ee25122cdc1f91aca166a489c5770b8e466c30e459b88fa235c86081132175119e5568dcf1aaa464c0f580f51226166a016c467005a26742fc8d82933b))) (q (q (ReplayFast.packedGroup 6 0x1c01685a5018e021c29a8f511e061fdc72d4087807e1a9c33485a712b201ac06380870b4a0dac33b9385007200b41f1839f153e29ec483851f156d031e01c8007022e1114053934b1be9021e01c803f270a021c07f85030a6214e478d406b800e00e4035407d91ae02844de406b91ae11f43c4403f8a1a00fa020c8d7174626f201fc03f1dca01f4020806b0d42168c0fe81cf03a212bc33a406b807e01f403584ff00721a9c9c2868f12b212e40638993253a021c5238f1a818f01f42a786a70d1e00e432780af8f12235a043c5bf1dca127c6b2407d807e01f435387bf0cd21694401407d807e3b9435080af0b3e01f406b92a480fb3b9435080af007e167c0038039010e031c392807d038601ac27f84bb1802359473f91bb167e10046d7865715d6330479040af800e00e401f8087018e1c9403584ff100612ec30786731aca46ec59f88e115ba02bc20080171982404c0778af2818f1c945c6854f1006264c94e8d6523760ee437d40879dca1c9401f81df000e01ac27f8087171a153c537895d10061a8425d911b0cde031c065861d26b6257a065c66f08561c642978364818f001c88d947916821c9c2b08aac810f1c9401f806b0072001c46b807d10061efc04394010766353a057d1bb15ba1fca043c8d709fe00e400390d10072001c23e407d8386032a01fc06b09fe00e400385bf005a01f401f8087148e031c51e90bd015e070c06940cb876a353a057c1eb148e02bc2498a8e818f13fc52384bb091219bc2d590bd015f044c05781eb153228845478aa918a2290c8ca84d51549021e01f807d1dca01ac27f8039000e16fc0168087097619bc60085ab14ce35940e9833f0e0e032c7f280ef020e42f2043c06b09fe01f451e803f0072001c2df8ea103d6031c04380d38a9e0ed423e89e4810f16fc03584ff00fa3a840f58039010d031e0e1808790163c6a01fc4b91dca001c06980d9067e16fc04383891dae00b403584ff00fa00fc2a78039021a299c08a89270242291c1b581570f7a051c3ae87db018e2a3c2cb8a9082af47740a3c975154d04565108a29143a288c3578493112d043606d926f124e3c6c083cb0f0a3e2c62043c03f000e034c06c807d00d613fc25c8039020d00fe772800701a6036403e806b09fe00e42df868f171a1a9c23e8087007e299c523835d1e2d036639c821103862e344d440d380fa3b9403584ff0072001c222841b03a6034c35080d903862e3401f89a92472025473f87151aca09c40898ea081b300b40508039000e043410b829b16e6036404a80a51cfe0bf409d8d650e2a290c493900081a700e4353868f0536083c10b40a181421a3c2e786a6810f30049378b7b0c1e167433a407d80d616fc77293852306500419c8c97212101ae01c800709fe46c429890330d4e01ac03e879f0b9e2b345c688d7095e1fc44de406b807213fc8d886a70bbe3b948df9199206614c40c6800703be034c19c86130f6a47c457681890b26496c45082fb022a200c1e28d6500d6446c0438b4106d631e208ac6a70386168c0f981f51fa2126451e902481a73b9400393f503be46640c68fe7068a07dc17f84511a96334c22d8d6514860b0c3ab925505ce08a413981f9192a168c4f2407d88363b9401c84ff237e466419c8aed01a6009c0098a3d00fa1262069c03909fe3b942988339000e184c2c987b500d6034c25c808681a701ac01c84ff0a623b9419c80070c26164c3da91bf233201f4043c3dd198501f601c8ee5237e14c419c86130312063400385bf0e2a299c4f9406b914a045201cc5050a1200e4003806b022e4b9c0c68093014e12042ae406b8072001c2df802d00d61a3c0e186a70726177c038899d0dc618fc0a34071872603fc46b911b00e201f48029023229101f6531893914e901c64c881eb14f224e4531406b807216fc035890f02ae03fc038406b81fe01ac038c6511c7901ae0358039000e16fc1048eb9010e085a035c039000e16fc03589e529661c5410a80bd00e24242035cee501fe00e400385bf005a01ac8e794b3042a01f446b878907463ae4518823b0f8e0cfc49381690ab901f677280070b7e3594533833f00e328c43ec406b93ca00e62828c03000e00e43468c9500d6034c1e293630f22460c8c4902f09220f72035cee50072325400385bf005a141428480ff18061e7c848833915da460c3da85130a5a3db403840398a0a142407f84fd1806001c2df803900fa01ac0c6854b2596359463e85df0bf6059c33083dd110e27cc0b4c18906f1059e96580ff0dfa4a2422d92e300260d7c03f89c10f8a02bc715406b80fa00e427e85050a12300c29e85bf1dca157423b847b00d60ce414d909080d703fc00385bf06620d1439c919d00d620241dc852502ce00940098c9d253a01fc7198e3f1aca381c35e828b02da112c43e86ee80d70d148ce873901fe001c016806b02d24c1c1f08c9d017e221c94e406b868a4674772873901fe1a841ea8c9d068a001c0168e331c7e05ec05f80db16f6045c41c89270e8e4aac7038ef7049a2ae4714806b088e110a05fcf03097e3ef203ec03909fa14142848c031dca156403e82151da202840eb894908620f8a03ecee5005a0cfc07f85bf05ca260c2fd828c80733b94282850901fe13f460180070b7e2564069807d06760cfc0d98559007232741d2403992b2) (ReplayFast.packedGroup 6 0x513c47f41698002015402c8169121626cc73a87710a1a1f04743897a82d300040b4815b00f6015402c850d1482060c0d4826b122a23742fd930b1ce106a652081830ae2015402b91fb1d820e748cd85a520de41d483885fb03470ef446b41838d1a015402c805729320a5c839400182d2056c039807700f6093404280050002022c028805500b2015c0d08503293241cc13582690306419c39b90770b060864835821b03e21cc4154418380a2056c0b4850300ee01cc0d0807b00aa016402b8821030626cc66b89e68307014403b8073034201ec286818283434bb411f82bf05f60c8c4a0418380aa016402b8821293237ec40b90f923d625fc74389b682db336c02a8059138a259c4c58e8723d6205c314862d140a02244f741698a06015402c89d5125228444dd92dd0a321f044178e8482cf015402c80571252284448889bb1cf60baa0abc62919ad052e494805513762f4c4d141479ed63ea42dc8f9c826b4ebc2048768824f1af450840eb81d614240758a0b024e001c2668507026a13f40a3883b27aa218a0a3c05500a603d495d8af511461eb43919276826b0154029889310a225448b39276824f03ac50580070992015402988572852226208ac05500a649da083cebb047e0d52075c9d501d6282c0038055022a049c08388570996217446b84930a2a43c43de87b3241a27d4420850b09662144239893910dd041e0938007026a051c2658106828f016409a9173000e014c268850d02a2227a09ac0550f861c8c5b1813512d6143444f413580b22d3a093c05900aa3a1c3de87a7119221da08ac98f10c6469c4b888230a1a228a089c7ad0ec24efa083c05500b23a1c8b9896a81d7140c45b84ff00aa014ca1380f71309026e27e892480c307840308325020e19fc25b940722f2201c089809b176a03ac5db409b8f7612dc460814303c20454636848b0dd6026c60c8cef0b12161c7b8409b8a06026c63841158f7623040a181e10c5a03ac9af8c1b0a06026c6404113864a041c03084b703c231cc0758d48813731dc04d9172820f07840308143020e140c64541078d6601840f084b718de18b499940618286143403040d98d2a06ea030c4b700c217bc06c8b61096e33d48bf88070e7a47442c5858f260903662f785e10c5a036408380eb22fe201c8ad87d2820f2db406c862d06ee22d435a8c4881b323040a1940701b203ac0838b350d66140c36f80a31ad5041e1bb862d116903ae33e921512dd036631688c10286501c99986b317ba140c1d580a31a7901864608143280e018431685450b2a064c1bb81df20fe1acc06c80eb0a062f52075c65b0a06041c1d540d98c5a15141bb8f5d0d6a2d12030c4b70d3a201c4028763101e1f44408878101b201843b68759058625d40ef80ea80c31d644608605096e501c5e38bb10cfe06f403091ff12ea1fea06cc0d9096e1a744088781100e1d64a03811312ea2cca089c8c10d2a028c5ba810d9182050c1828107847e0d445fb8135146e0a8405e8077057e1ba44a082ff1909036625b869d100e1cf40a1850301b233e467f8d0923a216444cc40d9896e1a7440388110f02501c402918101b2041c34e88110f024e8c46081df06a20a8460841079182050c33f876d0eb2181425b81e1020e3844412910b066602d42818a5119964ed446691c2820f30dc51682c281b32f445e394471789026e09083e70e2d01863b6830123fe23bc8ba81a104160cca02fc05f00c2026c04e812681af021c0fe40d3a6c23a2205fc00d017d032e1048dbc818f4a6413b4087804e021a05fc01f1e8a01f2043c57f010d02860fe81d1010f08f4038407d83fa28da038c61f1ca2188a035c14b15f901065ab8acb03362e6a01fc50f219900e60b08346805b060c560400780d61a3c353802d0b9e001c01c8b8d08fa070c01f839313c900b60358b8d000e00e423e802d06ba3c52016c02d00d6070c0208993253a4e52020c04100fa00b4772803900d62e3434786a7000e16fc527833f00e2300406d8b7b253a045c0c68c3102ca249c44a8025014e3c6c083874d10f101c6772803f0b7e00e4016806b149e0ce419f8b8d0082070c00383931e5201f434786a70bbe11f41988a670b360d74038824d1cb63a2c7d381411dfe068a020cee50b7e293c19c8041253a021a020cee5007e16fc01c806b149e0cfc0038b8d08fa070c1c9868f0d4e003c0128ed70082140c2988f1b101633040f583ac80fb3b9401f806b03862eac93785bf00fa293c19c80879de220d472d407d807e01ac0e18b8d0072001c23e839300f901ae772802d0b7e001c01c803f00d6177c35080870bf611f446b80a109f64e5450380db16f64b9c4458a4b21460572050c8d708fa0d745568209074643840509152810f00b42df800700d6177c05f80c70ac2032c069848b13c6021c3d186b72819034e01f85bf000e01ac2ef80bf13f2031a065d11b010d031e553803f1aa2469c01640bf8b7e001c01f806b0bbe119a043d3eb0fbe1d844ba406b807e00e400385bf005a4e14035808701962efc17280c701a63d449a5844f07c2221c6858f1b017e14e42818c9c81a73b940038039007e01ac04385bf01962efc17280c7067e0f8c63e83e506ae0fcc1cd8a67153d032e1c9847d1df2235a043c0a1042a085c0088ce107320f8c46b406b80d61a9c33493850072)) (q (ReplayFast.packedGroup 6 0x14c0b481831299014e0b487bb0e3a015402c80531d0e067428092770a1e228a0cec05900aa1eec743871d00a6255493b85031125066e2818954830712dc00041278a0204d2075c19b01d6077c0ce818303be1d2409f805300ae049c12f419d8e9204fc029805711ca097c15288c683371d2409f805313d6066c4728883118d066e4f5874900a6015c131818380b201543dd8e8711d61c74029819a81d71eec38e805500b2014c0758749027e014c02b81831a7e231a0c1c05900aa1eec7438001003214044dd416982d2060a0cdd2770a0622120c1c05900aa1eec0c18e87081606140ef88ec830b000400c80d10a0626ca0c1c40b0eb200044bd816da7da00620b4c7790f320004316815702d201820a7c167027e0cc411f91fd0a06053a0b4c4fd117e25c20b3c001027e0cc4119413f800204fc8bc414b8cfe000209fc929027e052a0abc05900a618b497e414d9cea242a09ac7bb0eda015402c814d1cea04d20a6c76d1cea24020a5c00103c227aa09fc8070eb21c74000805500a60b0c0ef80190a1e142c45b9277130904d67438908822b08fc4e480c881d7239493b8e87110a140c475400181d624a408a800111ed045608a81e50b7d045608a8127854a16fa08ac13f00a6015c12f874b23ba0b2407788768137014c02b82a503ca26d2000c00100b2026c09a8115024e228c453889f0a2a45cc24987bd0f8647743b98e751112142c44982c3232a077c26a88ae824f04d404d8053024e26bc0a88862824f03ac4948127026a282c4ea805500b241040cd871b0e4247ac3bf89a509cd04d6282811580aa016408a871f0e3647748f5816701360004451913112e1045600088b7022a2612093c127000222f407589310136271402a805900a626ac249814d032a2202093c14b13aa049c0ab813f026a05a40b6850512d505b69ea813482d3015402c849300a6015c116884917e6053417f8635032a47f45214157813626ec0ab87ed0f82015402c8e870a0a26120b3ce871309055e6fc89ff141603ac02c8057265a27d434785f519ed053e6e09140829704fc075809b00aa0164029814b138a24c40cd814d092626aa0a5c05500b2049c820871b23d64b7409ac9bb013703ac02a80530296026c27f891924ee03dc66f409b829604d4505809b01d6015402c904103361c7c39091dd0efe0b0c19b833503be0a8417f918304ee13b42758f2f20c104d60a5805500a6055c3af8721026a053a0abc1350589026e0a5809b02ae13f44f0415780a60544440414b89fe03ac000888d013622f427e88a714161a3444c8923107504d627e80ef10d1026e0758929013604d4357805500ae04fc820871b0e464954175850112ca3074488888f13d504fe00088b6813703ac04d81350d5e04fc280888f09fa256c4e5862d00b2014c3f7879b083e0ddc27f8d48827f24441818001116e234443b4135824e14044ff813509fa275209ac0010d5e04d445b90410e461ae209ac62912c9049e07589288003282c07585090a0626ec000850f0a1a1acc09388e5129a18c44c388c6824f143c359805500b23a1c3de87c123ba200447b945d0c62230a071c0f51a91000600081a901c6049c281800100a6055c05480a7292e116422a832b0296059c09f8135264a156c30d86750d1e05b44fa8219033a051a0abc0e3024e140c0008157030a052c0b4868d0a1e460c41f874682d30614029805716163dbc0b488b124f6060a0b4c05700a6061409f8f3b1ef2466c74c84bf02d1060e3b480251905052e000818501c6049ca00814b250a09ca0a5c0530002015c7bd80e328023de4093850302963dba0b3c0e32802049c281800100aa014c7a98f5502963d2a0abc1270a06470428780e32802049c2818001233610040128157027e35f40b68167030624920cec16900a6052c7cf84bf1e8505b60298f971f263cf425f8995135614644c7415781c650040938503000201540298f531eaa052c1938f4a82971af40b489e10a2a2712071c1270a06000402a805300ae038c0c4818f1dee3d1c8e091f10a61038e281812700021ea48d88ef70ed24c9407180230cea14cc029805900ae3dcc054845f08b615ec0ce89f4824f143c2818001024e052c346949729321d1c11f81bd05e206120a5c1270296140c000805300ae055c0b6892d03863de40e7840518ca182a0e7c00100a6381c02b844d14263dd47ac853f0a1a352407a886883870bcc11f8165142610120b6c0010a06049c0ab919b00a6052c70381bd080a143422c8a1302da05940e182f50c8a1a3c4fa8219028e291c07a8d2a8387014c02b8f7b1ef21af47b741bd97ee02248fe861711f5055e02a805300ae276427b823f1e8d049e00080530a06016402b8f731dee0bcc11f812d1f2a184c0938a131ebe14340b6815713ae3e8a0abc05500b2014c02b86bd1f4a114c7d0853f12b626bc0ab89d0824f000402980591dee015c7b982f31f2a04b411f8503024d052e0a581bc824f014c02c80571ee64ac429b8fa5024e3e8a0dec001035106760ce82131ed106a602c80531c39052e28180010352525c281814b142106a62028bf7010e02243884183861227820b4c91f13560c0c48240018a06000403d81690a1a015402b81a90306255472c89088307015402c86b303063a1a0d4c05500ae253472c890083071f0c3b987c11cea) (q (ReplayFast.packedGroup 6 0x69400c913f0e6e19041108211009a249c59642118d2215bc10d85ab05421cdc25c892704210886320856f0b56169c0ec9085112a12bca59421b867a03044cd86d1146e496a0d2c6910ade4bdc2d584291b6a0a841b585a70bbe1cdc8b8822104360692110c6910ade4bdc026913f124d086e0cd8274834b20dc108907f0d3a51c40d294ae84232b6c5738b2b04c22b2a0ecc21b03b2084210dca370ce216ac2d3866d0ce6001c3528963096631ac18f821b086610a413b82751eda448c8d5421ba39e52cc16042118ce20ae20ecc7370422086c0ec82dd1f99086e108867322e22b3410d864b0e6e28dc336826f05620b747b0421b946e19c433686d10bba1b3c177831f08b61712108c66d0e890006000892a841f000436d420180020802105c001137107fe000847083ef0004382408d800202320f8c0010e0507b600086dc83af000415541d39f022ad2035ce1f00d507461348038839f49548f5812309d20bb20e3c95913e1071607b8859058d070e39489151ab906f620585108353176417b419d8d4a3a020cdc8b91292092a0c9c8d90f2505de6d98a9502ee066c0c9800683372a543f281938992064a0bbcdb3152a1a346cc819b1932248c37f8d410eb23ec40bb419b9b322a5402e83bb000e35b4268882302ed0616264800682ef143458b405d9b6601746d888d7030a05dc0c28b651b422e3c0f58a950bd235b20c2c1851b42153c0c141939a82469c6b64185830a36ac0c984cb270a177c4678b8e832706146d58627146635045e18a94830b06146d285610306132c5c781eb03262be42858d0483271adc39341858bf20eba0c1cd6d1a82469c54a417b98423f9a06cd1a71569017606c805c82ef14146a040d983c2368406c810c82574fdc6a0405d80ba0364629812b13ee00640ef82c30ec220448bf8d6c82573dc40ef80191b423d742df405d80ba03662878b1727ee142c6a0405d80ba036400c81df17ea34143189304821b282400c405d80ba04340308da0821b017433f8233025636946d08c9913ee17840c9810c80bb00640f981df04660cb48b793a280ab0c6c02a80a300b905a61028167161a469c50e416794e62c0427d8d2882bf0f34200415784ae2e4c12990a6829f134c7fc414ba0ae07ec35486691dd2052c1a382b1055e05fc0a78e4f1b060424556414f8e723ab42d985bf0cb222844908eea829707ec536814b0d523ba40a7866903f6415c15782b1114224845368ead02ae16cc775415783f6001c354814f0cd20abc82b82b1114242842ab815f02fe055c6c38e8d155d057e82b86ad0a1613fc259847d1cde1cd20abc6a9000e0ac40a7855702ae19a40fd9057055e2284490833d000e132c2ab815f1fea194428185391dcd055e8d8850325b5053e0fd8a6d029b19642df414b815a16fa09fc8d7274a398a09ac31f056202fc6a591c70c3e188433490f2824f169c16f8600821717f430085a307b9041e8238c0481f312f436a40b38d1a026e16e807980f2006c3488a6d1d5a140c27f868d0d2219a405985df0b4e077c07c9405013503e61048ddd1eb635547c58d828167140434686910b7e08241fa8ddc81372e145658f8b16f101e63488a6d06861a342fe889d25ce350a02cc085156a216c8d3850516f1006e00d869106864b9c53685570389006e3488a6d00362e9c6de401b81f21a44536805906860d04348868d1d5a026c97381070036199c59c916f0bce099c1c18ec080374b9c12685130daa064434686910cee19a434b880f0fa2042c300807904ce09b42d1812714be22b41e8815f0a8e143476d801b087a46ec0bd82871526181470a80470166206c0e3841721ed049e973824d0322410c2a3911d1f1a444487e8177087a01bc05988190de1042e2d28ae309663b92083c89d0bfa350a07cc0590682144c36a82931fd1026e6ee886b194e1454042408b82160b2202cc34303220d043488a6d00b219dc346808b174e1a343488ddd01362e5c49a8b8a81371a443468ddd1b7a24d48238bf0811729b40458ddd1702411c5f2408b9d5a0214104942b16fd021642d8b8480f34c6c00c40598d1a016428684d31dc9016634882af018201648dd92cd23523b0a02cd48f0445015ea3c897d1819015618d83f9047e2b4c8fe807305f606248e34051847e15dc3218107190900168b7907e800316fc02a8a11000204fc028880702ce19ec4fa8577000a20a43bd93bd12e618d491a88f680ab059c09f800100a2201c33d89f5000a028c04d88f6800b244402b813f22ea1dbc8ee80010ed60144403867f0d2e1d948ff821f010a0014045805527ce4ff4399405580ae000409f91750ede286402888070cfe1a5c3b5876523fe087c469405182ce23b40ef816900b20d441c7805500a2000434a807901a2052c34b80f9014614343a940f9827e0a840a786350a1a0b844c5407982ce04fc198807901f1016647681df00aa01443b680011cea240433f869716720c940a64055894205a40b3813f06620154280812701f204d202ac05900aa1eec7438799000203440c281570335049e250816902ce01e4093416991da00040ef81691672014434e416991da23dc0f689ea80a31d649f68183000205a402841838a1601420b4c50d01a103ae9f6838e80a7223c26240518eda059c028816901d6014c4a68e751202060c4e4897a8307) (ReplayFast.packedGroup 6 0xa6402286d3068a023c01640459d1e1b342ae401b8166021c01e82b10036228409a82a88037008401e80b3008a006c043831f146e3db45b88b4304be0064287913f00ae1a547c383dd0a16134a02bc0210032143c01e82b104be3af41c18275034a076402b89890aea0922043c0b30036008401e8087003209bc13b84330385021e34a80871f7d03c632385730dae448a043c021007a07cc7e780b3063e0c74022801b0676021c01c81af109e09cc25881dd052d021e010803d01662c0c12f83050bbe45bc33388330b42179c0438b470a2102ce022825f0d2a3f14a20407da6760282022c0210d2219a4022916f00ae077c33b9252808b008401e86690d22015c02282b11142097c35d836b00fa0eec1be8383070e017481286b30cce1a74403873d07420dfa03ec0210cd21a4402b85a30d2a179c2348260808b1a5420c80210cd20114364861f0cce1a7434888070eb24fb402b4045804219a4348805703be19dc02285df24a50116010803d003619a4348805704be226c919807d0c3a07cc2d28423084e10a40228511096626c405740458d2a254c7df401b84be1a5418d804505ba006a02bc69523ae0062022c021007a0c6ca47805504be51e47e28c0d00ae40cc8df8345031219c449982fb04220fdc45084dd069d00f6010803d0a1e02cc504850b0cce0114078931b04d103c6010856f007a143c059850b008a199c07840b3804202cc1e5898881fb06fc1d08b16816700842b883cb007a021c182403d807a008412f8019008a02cc2b89143103a0f348da8245204902ce022825f106e516411e407b8eea204c52b9382808b075c01ec021008a0064910803d0042011400c86770cd2097c34a82dd068e521c99f9025106e03f201ec03d035a0084022801903621a4433b86690cda097c35d92210eea04e48e680b30776017435980fd267a365c0e6909b063a01ea07ed025043633ca059c69505ba179c3008ee8808b141c01ec045004200f4348825f131245a403e809e810f177c79985e680fb1b2434a809a808b0c6c059403d8cce19dc34b803d209a201c39e866900425014a2c81df0a1e142c2d5836b04c500f612f8a328043008401e81ab063e4a2c1a1403d8042143c0f7802104be00f40b88045063a01f433486c90a1e187405f879d1f5e11347b6801300e6246c852407d8042143c0108171007a011418d8b7104be1a54043807d01f905c601e82870042097c0b881e104fa2dc418e8279015605ec852427da3da4b3a0f0c17103af1a5482e41718cce19dc0b8891724a505ee18e8b71246631fc6a541718a1e008201ec287007a011433381e104be1a7440287af1b722a9c6d085691afd028619f8078808b008412f804504f20d142878f6d0c8e15cc368807b8d8e1b52022c69505ba00841a0827d16cd00f6126828700421a54198831b007a06bc99d833b00f63f3c2868d4b238e10dc97384d302c20554882904320fa44dc058804502e209fc0eb407b8042199c18d81e104be1a74403817b0142143c410935e807b008401e807700f609e4149825f05560a9401442ab804200f403d802f0553077c1554029810e00a2050cc4f187628fc33f926a807b008412f850f0552059401783c503be00f405082ab8cce4e8a014c57300510aa6010825f0636143c6be82a5932600ba149cf6d0d2a3efa143c509004105ee286802180420526283826a8043052412f85d304be05ec35d802107760174143828d8a1609aa143c1e10cfe1a541438753152e41b47648e7d1b710a1e34a8b3d25c905260f0866702923c94143414984be1aec01083bb029201720bdc17b048f0784083417b86361484333825f051a1a446ed8179181a05ec0c481e105f6091c068850b050d0a3618d852104be0a4c285831b0a42199c12f86bb00420eec02e8695051a19dc0f08697100e1cf46a88b3d11510a4e146866d239a3abc068824702f628e2146cbcb1fc10086135850b03c2008434a85e3050f2c8c0df8d5084fb0cf419f936300f23e1213cc01f00fb003403e4179992245c418d8ddb291e023c0bc40759eda0ac413c4021a2e2211c12f81e104fa0bfc18d831f220e0a1c1908667051a41fc3258021104202ac7b6932100ea49fa146c96d0d2219fc34d88050ec60b441018578850f097c0f0827d0636441c423911f050d09f634886d10c8209f2143c667175241fa13ec6670d3a201c3ac825f03c2267c34a82c520fe3c9459e42798a5a2352135ca0901a1041e0838b9e81e303c483f94af27ee19fc34b88070eb209aca2e862b158d09ae2438ad1159e18e456a426981e21a54a0281df1f0e0dac83f94af1fc607949fb8f9915a1098ea578263250218ac5944263997a52ba12fc50304bd098634a8cd484bf13fc27e869509a613fc07f869504be0b747fc425f89fe327212dcd49143e4dc2129c5530b6616c486c4041808208246ee424b86de312ca048c40847b199c83f4201a77a3a1422583090f021d843768333066a0b0c8e980b502de080211dc68b02121d8c3d791f717f2130a118c25b0616469c319406780ce2aec59a8823166d08b601e9460844b125c13e422195e24a3210dc07128b108460fa92f90031074e4af865b24a5069639b856f0b561a4410d81a50032084436886cf0672088425c84af0a0a074c55e89d2844301348e7929b03a50846348856f0436))))) (q (q (q (ReplayFast.packedGroup 6 0x604001831b1a4251e48f8833f0aa2002c2658c0d082a13d473f8acd0d1a348407f80070d4a01d2005c68d000651e400385510302002c27f8c0c8017001c3468d210d4a21d2001c007003a154400181810d1a002c00f8029173a016419d891d0c26140c73f40298052415c00e847f000649b400f85bf008a168c86240458d1a1e7c1118f85138500a600f8007003a154400181810d1a002c19d833f0d4a47c47e8879f053239fc022816117421a342d0802906b609cc2ec8674808b001c00e855100060cec3da86a524da04fa014c4ff0c25007e00e8003000e002c00f926d08fe235c014819d1cc500a6346800713520e4c3dc84ad0251007e003801d0aa2000c346879f0446007c19d86a523e21ed450a85bf00520f141cb8a9d07bd00a63468f8505c9007e00180070f3e00742a884cb0a26002c0c890570bbe208400f8029169240740a98b7e8053000c003879f001600742a884cb20ae0f441eb8cb50d1a088c7c289c3078a2e241a0831d0d9a48cc30680570051007e2df885b15122aac53b8aa311fa29a200ed401000e460c19d9057115a4cec8c4800303021a3400582170446007446a9497003e17ec2658b6f07ae06dc0b085031c3e066c13981f913860114599401fa3060cec00e933b0e9e460c19d9057000650040039189042e22b499d801f1462270c2ab830d1dc5007ea00800304461a348c1833b20ae001c00e88d508ba22b4862401da8024624001800b012e194a001c1810d1a001c0059171000650048c1864b26760cec40f807920ae37bc58f81b3035e030c2e485c711ae003474089a90f0e0e5c14b82771386019a006c35d1dc5000e8b8868d000648e400f8235001a1b444d0833b20ae37bc2e788d713523a02006d171000648e400f82350d1a3e1400389cf001646b42a88513030206443258c970d9a17445ae881f0a6609c427f945910ea08c41ef836b203a096a001c0070aa20604346806323e21ed454e80030c9a3e145ae800d0d4a012c86180ff00e900360c08003009e1932001c68d000e007c006801d0006033c42182c11dd237bc0ae85c72189018e00385510676018c6f78181000e0a140db407981563f3c22440638676013e6f780070097154402791be8017002c34891710aee012c32086d106360cec03c809700c637bc03e886127a501f66da84f31599018e0108063156901e6025917116b1018e00586910c821b4419d831b05fe08ac7c289fd004201f40d7806300f233f2031c19113f637245968c6102a2018c8f4407d8d221904115804b230e3d8203ccd0f10462bf2022c25702ae093c7be400b8016011403c807d113a021414d8021174e3772042c0210682021405080bf1f0902160fc89ac80fb011400585fc80f30b74022c00b000e1a34022831b291e34843cf8f850d4a01540fc8ba0808b011432481810d1a001c00582230d563e1470780790d4a2e8432481810c8e207c0fc83c51326031c1cb82c106c247d203cc181008a088c8e381af0c92383c3468f850d56191c40f80070016415c2ff83d7099603fc2df89c303f2264c383810f0682219c36686f91dc50116003800b0c0a47c4a0082230f3e0c7499d833b0aa208d482b85ff15d20f5c02294972376015e75681611c3e3b2c13d8ee11dd63b7c32e8794808b001c8f88223063a002c19d90570bfe132c574879f030202ac0d7802981fe38c432e865080170114346800b25d647c4a009497063612f40af400b9e8a01143468f850302001c00580290ae2191c324881f00ae01e45e4831b0d4a2374578928d035101e6014800b008a06047a2868d1f0a1924323881f00ae191c2b8868d000e134427f84ab02be3d5a02bc68d000e11f4486827703ea015c40a86a50f1a431202bc4b307290116014800b08fa15c40108ddd0a52180446e85a50396488c01e8045035606bc8f740458042136425980ae807b094c2da400b80520644010800b012a06bc06080bb007a027c9758b2104520f9c02c8ddd05ba3ab4653804500ae283c99e404580420b741dd86bb121a0d0417f804509fe01749a8808480b347c419d8b9c807b002c06180bb018206bc04980290ae200f448680c704e634d4114886700b21a6416e85fb000e153c2d28dbb00eb3274035c3a50b7d01660c8802105fe0cec5ce804509fe0e1c035404580424b64125403d801602ec06081af012e00a42b88021007a0c6c14d833b0d922e7455a8b2d01de015c91091430802011427f822d029d015e32a856c808b19cc2778746807b15c401e85fb23061a345a88eef1a7500f6014800b035e008455a8b2105ba3ab46ee8b2d194e2c84411808480173d1400586470c9247bc6a5802d0302026c369400b80523d142b88045007a47c4a00831d001501169758f45121a23c450186cf0daa01f46a58573237605844a988e704ed00f6014803d07fa112407c403da5d6027c2b8889b14061b548cf833b1fe245a40ed86550b56133c772402980422c840148b651bba0b7402c4029835a06cc8f792eb0ae214142a688f328021802010c0210cce006c182872a804300f4010801b0e5607d428285090a0e097c34a8f45121a015c2ac8557035a06cc470804502760b7407f817f00f240b40148d4a80af1a5416e803d00361cac1a183470562228409a404580423d1400d803d121a15c4283825f01e201d40af827325d6) (ReplayFast.packedGroup 6 0x12440584e307ce06d431a8e0b1bb10066910834e800328240004009801204d4285810c801304d400482a9000339ac0004009826a199c004850f060a0062004c667005a04d464988070eb2050c004801903be02440a440098286102c33380088293199c0e941438cce00b4649880d0fc6328c2df8d5b1cca3552048c091059104e634983cc826b04d409c81430a0a012a0a1c12b02720184591802d0cce499c40787d11d62484c553413f96d2332a09cc50900c2374c06080611b72018409a850f1a2a3e6c7e94135805a04b60308dd8825701846dc412984de2cc413a411f8a3a512208acca504023742088c8d712f211fc740410f800649f207ec4cd000d03e62498c0f17e620a409087bb03c61c5a078c6af0a3230a440b865f137d03be246878e80af015c5fb40ed8b86173433a40d99cda137c77a40d189fa0122067c68b1b1501d61208a3a80671f34a2d8b2c800302bc49780af1672000433f8697100e1cf42b88b4d122a0dac00c8b3900662c2428080fc80672ce43ac8571169a016c7a28019037e358c4c4807516ee30fca2e830717b900060578019000237b4512838c801300b4a4e8697101a1f8c40387e71bc606fc5948b27165e22cc9d18e790ace083431b85bd252a00cc07685bb1e720704247848d03da41fc00487410c564a0c30a4001815e000434a8f8706d62ce434e88070e7a47440df8b12800302bc59c88d7005a006406786b10cfe1a5c40787d1100a460440387bb0eb2358c4c082c50a0e35249998001018d033e6ad8b39037e2ca2063c501009103062818048811b13fc024406185d20182000c5191ec6146485483a91fb24c04a1a831306221bcc2368001011a1e5c91b811125ba1394303849507e102ee6c08f63188902be057869510fe180c26b8260815f1cac0ef869510fe4e8a024c0490a1a060a010c50d004101d693388070eda3ce405788c480e315c48fd807106b20fec009893f122901761ba88d680932a5403a8db1162e03bc33f8049032a1a6c02e880e8093012464c4075962e01d428280ff01de38f402480bb162e065464c40bb80ea132450b8687023d01d603a817700921aec64c85bf0a72296a03ac5bf00922c5c6d8805300ea4fdc8b785f31a820e1c46b40b580363482057c63510e1012602480af1b62050c6d040af809236c458b89a700eb01d409540a182121eb4386811c809335b454a91a7000e01242648b0114e608140504049815e01240bb40af9ace2c3453f8fb1032e03bc3af805d8e16047a024c0af000e0124268805d152a03bc58b405d8092235c02e851f058a1d7c3e894350a16299202ec10900ba0b12057cb15151a03bc050cfb1021201763af870b0239012600383bb0996133402e816902ce02bc050848b094a1cf43e687a30f5e4604341851f2622303c95984c30a86150414586f3009205ac05b81bd03fd02be00384cb099a059c0b48b0d14fe3ec43af87ab18ce1292050d1a71519026e003847307920a52029c053028632a2029c0530142127404d40a18136177c11983211155026e9d181df01a2026c285805a8137050c6ec80538466050c05080af01760c24029885f016a181433f85bf13d2087c151809a8177014c60840b382862c8a057c0a1061208cc33f86970652209440288110ec61e04199827f08960c24302885f02de02d431e87770f9207dc1058047059d02862d7867f0d2a22742df8697100a1d8c65d409b8d8234b43fa844b0c7a05bc3e481f0810f374c31b8dd8810b16bc5d2407d80be022408a407b8412216c3528fec80f32b8485840758eb64e8a039c2a71c2e15dc3e5406389a2001a02dc02d00b6018c504898880cf15c434a89890c020882031c01b00b600b432091f325d6018c15387e880c717dc190405b8042012a014c2bd0485008628780210052016c34a81bb0032077c016801b195e15c440a88dd15e22d4469d8775251a426427c86470a1e280202dc02d00421a5404480a30bfa22ac02cc2d91dd1015e02d807300ee0684097812d128100a62818029008b143c0864029809e01840108ca926f200a4027804500a71df43bc9178808b01843b6940503be2a1c62d40298d2a00840dd89a70d3a20443c088070eda00840228c8700524e8a022c69d10221e04403876d0042014c02293a280a7201c39e83a1005a0dac48a801b0ae201ea027c5090291012e0a18cdc803b2724029401b8036141c00e404597ea314c4a18c98803b007400d86770a120954068402d804208ca014cbdd128630fa00dc01d005201846a8801d0cee1a6c403875902da007400d8233005219dc34d88050f5e201c3ac8d490d2214046998d551a821994161851526aa077c47c8bba805300a400e8061005a04342458d7e805b011400e868d00c200a40168da10a06354a022c045003900b633b8669091a00b424686770d36201c39e87bb094636e43598677209a35fc68a841122e500a600e80610d1a00a42878d52805300740308029091a011633b8669005b1a6c016880680531404334802918ce4de4016c7590e7a128c9d482c2805314046d0400b80163f9a00fc00b290d00763468d610d1a03646c6400b8636523c00584fd036206cc00e94790da22f2c016401d80060c6c00e400b80060c6c005801d28f1002e001831b00161054368801d81421062005c31b184210ea001c0070d1a)) (q (ReplayFast.packedGroup 6 0x1aa00ac5070a120054085819b0a0a142407f810501ae10ac7214015826a041402d85670052141428385130a56055c06680d7002a012c317806c8217007c0354105809a11dc04b80b90a0e14240cd85050ae204e408585ab027a0e2c38a855d04ee0cfc0828ff8827314ac22b82da821702e42b881391d76013423b80970a0e1424035810b019104e60538097013a1b2a026c1350c0202bc026410b817214140ef819b02162054017836b2449042e114819b03be228408582c90aae1d5c1a2925505fe0b9c01f412791ce049a080c0b90a12141c03580d525d604e44b440d588563674064406b83360344282801b0d9e1b4c18f813b05ba03fc7e18ffb09be3fdc22c817e809b02e42838509033601ac06885050036013406a86d328f21b3c18f813b036e11641b3896881ab01ac05c850500360344284819b0a9a14b403e890d03423f8203ec5130349013605c8505003635342838509009a3934338857100fa15242a580d5205e04048e685a1006d01f605c85090a0a006c02685710abe03443598d4d0a0e066ca3c803703be0b1c3ab80cd16ea1b92035c0b91a9a141c28481b511ba34d403e80c9267e01aa0dbd00d202e137c7e5406b8a0a14240cd80ff00d506d628385090336035c215850501a2406402d8e4d02be45941f680668173141c00081290b7e04d40cd80b88353073c3ab41a580c200fc4a3808683430c5c31d8ae482f3006c0bc8fe7063601541578fd08337142464e85090335067678f8f111ced066e0c28106833344b426f907a8187030c63481b6832f12cc00341958a1a01820c1d1eb030301448b98086815f05c42df4047889a25a2022c0af008a1454023417f879a25a20bdc3bb08dd05de1dd837a82eb0f0446b41718bd6235a0b7c5f111ad05b61e188d682d70efc46b41698746235a0b3c4db0809057e26d84068277136c09d413389b61da2024c133009105761ff804882af149c0244131826201220a8c683078d053e2b88280803b3d1400e40958a2e190a016c095005905261c08224811f025c04740b3847e0d4475d8619016606647524039930e00e20a1c37311ad04662928a5d018a0464724821d1c9504061ed828311ad03e631a80f881cb039408040018002375a019c001006501060008040827f000455a413580023772097c0010a5104b60008e928257000489a412980023162092c00118c5047e0008ec6822b0004413410d80024b62083c00113f5035e0008dc6819b00045ef40bb80021b12058c00128dd02be0008d768123000450640878002363203ac001196101c60008bce80db000467e40678002348a030c0011659016e0008de080a700045d7405180023722027c0011bcd012e0008d26808f00046c840458002373201fc00118c100e60008b6a806b00045f5402f80023582014c50700430004866401f85ba007a00cc001007d00260008c12800b021c6e74001800201140174001800a0024017800100c21a5444e813f1bb1001612f80490032013c01080050002018434a889d18b632a418193748043001400085bf00c236dc4c68c56803301846ec8009804200ba002c02f004200bc284825f00920004004804b000a527400c88f903be176a002c005000200240259103100e1cf400c88f90ae20eec302806100720e841f3836b006a47ec97583531b5e4a3c3c18437002e0d32002c0e7008e00bc00480290d66012c0448f45003223e43ba850f0a1a22448dc8004808f011c0aa802e808f00bc023850f005e04bc35984db00120064025808900e225dc2ef850d237241fa023c0090032012c47c802f011200a4029403981ce136c01780090096022400c88f905c6050400083a106d645bc64988070f763a1c949812102ea03340928713246e00e42878071008e4a3c0b240478112143c91087fd14261f5a01cc04b00020dac8b78c93100a0004a4e86f7009600241b58815006a12343598051003223e42b881cb005e050434a82dd1d5a3b9402381c907b20f440f6803901620db41a5806c80a748f40b240518012006402588f9005e022495b85710a1e140c0008adf1b5d012e0258051048e0ad2028c00116e61a542fe804b0b7e07e4241404b801208fc01780010b7e1a5444e85031926203439d804b0c320144458883101ad01460ef82a1044d012e34a8001113a01846498805230220442fe81c70b7e0b644228114803302bc017800100121a542b880890032019c30086e1013e2bc414f8b1a805f09ac004802f0ae2000402888f91e66142c0ef85df00b6012a028c0010d2a1804004802f145e016c46e81df0b7e235c2f980010097240c649402f851a012a016c0a900e900060008061020e000403080090a2e024401682b3047e18d4017850b0a02014c2839321101601441668b2480a700bc000850f00a500be004802d0aee08fc0178001078a130428180530a2e15dc1e284c1047e24dc75d80b31d6e13c401440b3856208bc7b6402f801200bc094402d812200b427e8061000204b405980bb061e316a05dc06116fa35fa059c001025500b6000809100c23764000867f009200242bb802d0176148c0598c750d2e1b9c40386350f76047a059c001061e317c05940bb80c235fa016c5090002024400480610092202c05d9179092600b2048c00900b60c84285918f1eca13fc489402d900a460440387bb00c2) (ReplayFast.packedGroup 6 0x142c09a8689009301240464045829e2052018c031003a010401780550856004401a86551056142c28680c904ce0b743a74031808201540178011006a00741c3850b049a160c09a84a1009615c432a81cb013e4bac9478267011e01144f681470a1a3bec0188fbf237625a41a481771e421e1437a806f21c616e48aa404b808201540178011003a142c09a80d7011a008402d801d0d120114024814907ce0132024c021009500d609a8601015e1b64030806c805f0074282802f00aa010400e8035070e177c40a80d70856028c2d6402f803a010401a8055026a01a4017863501ae15c432a814f03960b7432e402f8092007401a850b00aa20ac020842b0caa0204910812b070e0234359805906a61e0c00b802e809300d400e813500aa1a2402080490a0a01c432a928f013d01c600e850b025601c400e850b002614340414049803a00d4285812b00820e1c02a8049148a141411c801d012a04d2024c01d006a015402080490a0a028e09a805524420074285812b012b1a24038c08d0097016c0af804513da458c6a283ed00950126910801d070e142c9758505011a01144f6804722d6452c7d48417009101a600e803500820e1c02a88150856035c03485ad003a142c910807122124adc15d84030826019a038d14d003a142c038840322ca0124209840d129645b2024c049003901c600e850b0152025c053908921fe0f7c4a58faf08263eac128807080d300741c3881501ae10ac8a6850b27c2459403492210772113c8b6840d00cd01a67f7801c806b015402081350c0202bc03488dd0856035c85f80350f96488c2d44035826a02bc30085bf22c205a40f2803480d304d4057860124420ed40348f0680db11f4097915700d305a404340618a16007202ac0530039010600e804100a7142c0054041809e1abc000801d0b7e2be402440398a1a007201bc0a5241500ce9f68032805f00e4038401f8a1e018200ec087005e469c09f40198abe1692005c00b00da00da005c00b00da041c9db400b803200fc033801f00ae002c15a80090b7e01840f2826500d24ffc6ff400b8542002c08f4019803a00fc02d80190d6201b48fc40198032041a00ec01d007e028c09a86b300da014c35c80010ec203aa00ec0d1003a00fc06080a3047e071c44e85fd00aa0b647568041212e1ffc3834055817e015200ec03f1e8a15c400e893701463d2415e815d024d01b6036808f81820234030808f005d01b60368021025204ac04a80b3007e048c0ca40b38ae224dc07583e70a0a060c3ab4095810e124c01081290ae204ac2868095126e276c0754095807e021c2498021025201840d48087004204a416181df0caa1414028812f25dd023e07b9409010d00a600381850052142c65a4029805217e400381970a161a940018111218a0a9c04781850a1a02343a78d1310f500a600384b3000e12d428680070d4a1a3c2fc8185218a0d0c28582a70b82173c04684ab0b96388c09b8f8106ba00a4380818f0e7d023e00386a5030a023c049850d0d31023e04b85f9000e1a940c2868f011e34844748197218a0a9c559808d057a038443d408f8bf21a3c00386a50966025c43090c48093142c033403380d600cc18c804905f608fc05d8019011a031c010808e806703440358019006619c406380b301760084046808f821a47e2019c06b009e1abc047805b00a200cc00080c700421fbc3e987eb10524c7c09a8e6b010e04bc2c64033810e0064357805b0c4e1f4c019813e811f08fc00e910d04de0ac419c809514da17f40a640898f4205ea035c01900d501f60be884a80eb3c2c26f8f1680d301a415a811f1be20992036c02f1c8a04fa035c075009e01849f8813e806f14340178509018200dc03580510d6603ba035c5090182014428a808680af143c2df801902560304359898700ad016622c896880af006400440538ac21acc40b8665010d006628780530032015c06080010d62189c40087ab025a0e8401740578032000402985630c4e023404386b116bd014e029801900b6028c02b889d0bfa4d8c02a805880a71424060804f0d5e0064029850f00d608fc97682fb0ce20bfc91a8051025218d42b5406b80b6143c02780190002158c035405380a2013c00c800100a6016c2b1850f00b601ae03383ed02a2021a029c04f02421abc00c850f025201ac8fe863500a501ae00c850f0252013c09082ff01e1014e35f8816809b48b40274029833244aa00cc0c10112016c01b80190a1200a201bc50f00cd00a61f686b12322060200dd1eb230215dc028808703020f9c30e8db50c6a303c027401580a2028c15980f9009d004605c80d1002a0134283850900d60044137822900360354014891525d60df44b4402981a200a409a805b0ace1acc06b924c8023014c0358a370a0a034400a85090a0e066c7b6803715263f240088066806f02e4035805301a200542b88915020214b412c8dae8023016c0b380d707da403c01b80110046040a029c0b900d628dc28280150a0e142409a838f01a2016c01481670ace01b40bc80d501ae01f4158808f04de0bfc581822900ce1a2430883ed0fd6437c71c882d083a014a03ec06b146e00540368c8d288101b60d981ad191a02ac11b8ae480d7066c0ef82c90ebe1eac28280d1115200ba00dc0b90a0a006c06880150a12141c0cd895700fa))) (q (q (ReplayFast.packedGroup 6 0x2e0058635002200140c880c10d0a2e1a008c0091ac6004455b400b80162adc00580091ac600468d38d8e801716fc000800b004200a40028007003a37bc536802f25ce0f5c1e881b1002a0cbc0088ee71b06147c6de4015800a0584126801b03623b6c06089ed002a3b9a017c005035e06c400481f913860cf415b803700f224f40f5801f1195007600e8020805300042fd801d8a1e006c004800503620644771801d1a920fa467a40218002002c00d8005036200842fd850f001900865a585bf0d5e3444553400b80021aa433481fb0296002c10c8021005200bc30f850f28b100be0178a8b189a03d49db402f8d5e2f0c5444029801234ca010c00103f6002c10c820302961aa43348009004217b4014802f0fa61d94067402f8c3e52ba014c005036200a40174021801600848d38001000a1aa4334814b03f6086401481b1156e0e9c54f40298c3e3ffa010c01f1485002e75680c1000207ec00281b113da00840058009005200c428c8e451a6d00c600480e3129e3522014c0090a2a054a010d139227616cc6ef8aad1b7a31743c58d82803700140aa8001000e004c1ec850f000a06c47ef844d018206ac82b858110f5004e00080050362004a002c00100520004002803101fa143c1a183470522002495592b7056e02f40b280c1278a1cfc4b4887a800b00040a585fb0bbe37bc2878009018200143cf801b0b7e29ec5358b1d10b62a8a00dc001000a45f41a382b1000e052c34f8f61292e002405a8c3107ae17ec287834305fe3e0400d80e70042058c2078bab0002002413a90c90452131c1b7851318563cfc6164005800203041a3814b0bf6001c34f80311bde03f41a1803902ca00d413680051f02062c06f4005885627b42df800b215a44ec0f580048073000407e80c113da001c0a583d907ae0f44126834302824a5c0b1893b000203f44f6800707ae17ec004833100363b9c76e853f016e069c21e8d491ae21cbc1bb8088806b00041a3803122fa37bc1a1829102ca074403b90a124b20392018c00101fa002406d8031016a04c44f681591f02002c773403180020d1c01a80bd012e0d0c018800720ae0f5c8be81870326036c28780c1026605640128ee31f0225a42078a6a806b0004003803120ae0f5c6f78343068e0a443cf917d030e064c06d850f0156525c0ad81591c3e3e045d38a6880630d0c1a3829124c900be0048d490cf229f200dc5df07b2006a014c009000e14242684027801212a41d080c119390086004825c8037000477186a51e31005e0628e408027018c004c001000e12cc004400f97822a7a004c001011a003c01480070d4a14342658185001227b400990c5054e0edc1da80a7004a212c43d40138002001c265818514c1002600080070996003c01486a5030a33442ff90c50a160022007c001000e003c334868f0d46052c2d28a6d03f20532007c0010d52061400384cb0a1a12ac046850b001e0cfc06191bb1cfe4b9c0878003138e004c01a801b0041004e15383b10062009403e400f8002001c28584ab030a132c019847d0002001c26590950002003c00384b50a1602340c284cb0a1a0a9c1d88ab3004e004c80f8b7b03fa00bc39f8189012601fc00b80d31d3e05145c1401786ba046400b8927157d00be000800f000e132c1d880270026407c0fe818515662dec1b18861054e12d4046947900620bd43118099007200bc78f403980161464291811916fd003e0008007096a142c046850d0996061404e8097014e045c84a82a71686116c03980310132212c007802500fe0ed4239899300720d7452e8119002e1b0c017403981a6002c78b401b855a175c01e801b1b060424829903b2062236c82a4035806a05b40ba8ef2806b3bf40d18f06806748748494031833a00bc01880751ce500c60b680d8805f3c5c0b68efa80433bec78b81a31e09007e345810901ea16dc384876502363c4c169401d81ea16dc52c401b95362abc28f8d828017002c68d8aa08017148c005401585fe37544ef86bd13ba44a418a8f9080233b941e8865c8017146454040098002153c23e400180720004004801d011a002c030812a80170184043800b0022148c027401189261acc40b91eb2302002c0218011139a013a008c3e7008218d4975805b1176019a004c05500d60452000c01d00a60074282804f00220004047800900a2314400f801a8023002401f4001803a142c0088001167604a40478009024a00ba000c01d0a16023c004801100b600848f080010ac6049400a401b825e014401f804f0512021a004c01d0a16002200ac7d5009e021c249851a8013006c004801100be0acc31a8577126e007402b84d5009e021c02880150afa05740948f4911cd006e01080bb00b6002435c88170ec247ac027808700361f74033401b812200ca004c011003a013c2df80090d5e261ca2e80b10eae006c046402f8036205a008c01d008201540178011006a142c1c38729008a00c46708783009215c47a2881525d63cdc1ec808f0a1a126451e8046809301540228031005e0074008850b19c21e0c09a868901ae01240228031008200742858149089a059c0474045803a010402a802f002200d41c38135008a035c025901f003a0e1c022805b0ace142c01080bb073e1a242ef85bb0fa61f82025c02f00aa00740208011006a0e1c02280d70856) (ReplayFast.packedGroup 5 0x714063401383be00240078c9d058e1d7c3d588a9262a031c5898d7f0d0233ea008c01b0032003c0048c9d003e00440098f35018d00460008003003e001c3528019003a00240078c9d01fe16fc00881c7002e077c91383711a3202bc03d401f803a007c834837100ba345200fc009001e32744a780c6803b003c2df8a27003a2c8c0f5805d03cd007600085bf0006003c0048c9d01fe001c3528e4102e2026c5934019801e16fc0048c9d0032006c8348ad903ca129c2458b12803700240078c9d161229ec7d8875f0e1604740848d32803300040038009001e000c00d8c9d003a03fc35280191c8248843a1816b076a38da00ec00106d6006c00380030d4a517a00dc5bf0cd607e400cc009001e03fc01d400f8a12143c00d85bf0012007453d800f154e07ac54494ad12dd003e00e800f0eae1d7c3d580010006002453d80070d4a030400880270d661234556836b00325032007c001000600740048a7b0036001c35280c1002212345568689003e1e8c013836b102a16940078ab10abe0fba00fc001091a1acc00380030d4a50342af88f4803b00743d687610012007c9df8d48803f00743d687610f461ebc00493bf2006030200ec01b0012007400f89811aa2352469980210052118c23580c102121a2c2df81eb0ad22d3c2708ced0f621edc1f585650eb21bb416382d523ee03cc074820702e6083a010c0010012006c00e801f1aa235240108d330212001c2c983d3022e394c0008003000e04243528e5f001200b46a840298002002400d801d003e35446a48d33021216fc0f5800700620f141cb802f005100c600085bf000e000c35286a3204e4b9c0c68c0100660fca017c0010012006c00e801f1aa2352469981090006001c3528993253a414c016c58509c20302014d0b7209e264c94e4021800216fc00380030d4a002423e814302de2b0c1c99146803f16fc07a9315128a35fa00ec0c1002216fc0048e451aaa082400e8d330f6e1bb4067401d8012391480180308037002467a8a6b01ea006c98a8cfa803729ac004811319e9005633193728027000400180070d4a322414740118002002414e80010842001a005c0f515ed000e0048003000b03fc64e8e3080070004002800b0a1e000a005c001001200140d88191000e002c6a48a7b1ac6004c6f792e71a66355428f81090a8641143e78979006e4c3c3b3903f209216e4067400b800200140d88009000e1344000800b1bde004400086a90cda00140d78b730b7e052c032802d056e02b2008c0011bde17ec2df80110916007c55b8aad03d22a9a008c0010b7e37bc0428d828017002400281b10016352454f91a71ae9)) (q (ReplayFast.packedGroup 4 0x5c008c03710b50006345848b0212278c2db87a30eca000416a82090021009e006819f1dca000c010802b004e00ec49186ff08ca3542015cee5000600840158d83234e3562015c6890412216c6968b7306024a9c727400d80562abc006885a805700dc42d8aac803b147c0048d830b7e003e1048309001e3ab2001c007005611f4771801d1d5a00dc14d8b731db6000c01a402b8a1e001200ec01d0b7e082468c401d9586032c2df400d84320a6c10a8edb03aa0bdc0174005800a003425a8ee4801b0014003801d1f02142c772802108fa0032007c29b1db5001e772800f0a1203fc7188ee5001e001a001cac3000600aa000c23b000100ee5ce80008073000c93d40378f3e000201ac00310c900ce7a080008063000c439402f800621b2016c69f000100a63478000804f1a3400040218996000200fc003190d007600181b88037000c52440198006294a00bc003149900562fc800080271aa40004011800632aa007c4c90001002e00182d68013000c64740078a123272001c0030012003c64e801b20d212a458980a1144d000e009801b0012003c64e9409000612249b9800f0015000e000801101fa003c00380030d4600cc73f89c680270dac00d80010006003c00480ff0b7e001c3528c9d002a005c0ef8013102a47e40458b531626) (q (ReplayFast.packedGroup 3 0xc77280011802037401686750072237c07d400380024a7406e80250046045c05380a524b200cc06d80130052084c32b83b905f22b5c0188eda800300040028007050a3b92000c0010052005400940019dca000c010800d001e002400f8f3f0b7e005c000885b04121aec5b9802f0fe9003e2df8007000600340078a5b0031003e77280211a92006c2df800f234e2a7a007cd83001e0042006c0071dca000c0108005003a3524006801b0b7e009c0078d82804f148c060401b8012469c00d400d8b7e0044013800c802335e40088d82804f3b940108152803b00742df80199dca000c01080270012007c000c0010032) (ReplayFast.packedGroup 0 0x2c0008c01022e4a74052802301ba000c00280ed042500160008117253a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30083 : (runProg 6 (evenMask 217) (s30083,get4 s30083 0) p30083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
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
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h27 h28 h30 h44 h56 h64 h68 h76 h84 h90 h91 h107 h110 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s30083 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3840,Z7146,(R u1 Z4 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4712 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1919,Z5296,Z1919,Z1919⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6551 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z296,(R Z4047 u76 76),Z7367,Z296⟩,⟨(R u7 Z1141 7),(R (R Z4869 u76 76) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u120 120),Z5609,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3029 57),(R (R Z6784 u4 4) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4383,(R Z7688 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R u27 Z1554 27),Z5013,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z5726,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3386,(R (R Z6864 u4 4) u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4577 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,(R (R Z5160 u84 84) u107 107),Z1746,Z1746⟩,⟨Z2556,(R Z5806 u107 107),Z2556,Z2556⟩,⟨Z3619,(R Z6988 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,Z7185,(R u65 Z30 65)⟩,⟨Z983,(R Z4745 u76 76),Z983,Z983⟩,⟨(R Z1950 u46 46),Z5516,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R (R Z6727 u4 4) u44 44) u68 68),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4088 u107 107),Z7499,(R u71 Z328 71)⟩,⟨Z1182,(R Z4888 u76 76),Z1182,Z1182⟩,⟨Z2136,(R (R Z5635 u56 56) u120 120),Z2136,Z2136⟩,⟨Z3106,(R (R (R Z6802 u4 4) u44 44) u68 68),Z3106,Z3106⟩⟩,⟨⟨Z599,(R Z4436 u107 107),(R Z7747 u28 28),Z599⟩,⟨Z1594,Z5041,Z1594,Z1594⟩,⟨Z2411,Z5749,Z2411,Z2411⟩,⟨Z3456,(R (R Z6882 u4 4) u68 68),Z3456,Z3456⟩⟩,⟨⟨Z778,(R (R (R Z4610 u56 56) u107 107) u120 120),Z778,Z778⟩,⟨Z1770,(R Z5181 u84 84),Z1770,Z1770⟩,⟨Z2596,(R (R Z5825 u56 56) u120 120),Z2596,Z2596⟩,⟨Z3696,Z7022,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3979 u76 76) u84 84),(R Z7251 u28 28),(R u65 Z71 65)⟩,⟨Z1064,(R Z4822 u76 76),Z1064,Z1064⟩,⟨(R u7 Z1990 7),Z5549,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2862,(R (R Z6746 u4 4) u68 68),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z368 71),(R Z4142 u84 84),(R Z7578 u28 28),(R u71 Z368 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z4911 u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2210 u44 44),(R Z5672 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3233 u64 64),(R (R Z6818 u4 4) u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z652,Z4494,(R Z7791 u44 44),Z652⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5102 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5765 u56 56) u120 120),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3521,Z6912,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z814 1),Z4643,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1824,Z5256,Z1824,Z1824⟩,⟨Z2642,Z5846,Z2642,Z2642⟩,⟨Z3739,Z7056,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4018 u76 76),Z7301,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1098 u30 30),(R Z4848 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2030,(R (R Z5584 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u57 Z2942 57),(R (R Z6763 u4 4) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7623 u44 44),(R u65 Z430 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z4971,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2313,(R (R Z5699 u56 56) u120 120),Z2313,Z2313⟩,⟨Z3325,(R (R (R Z6842 u4 4) u28 28) u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u110 Z693 110),Z4540,Z7832,(R u110 Z693 110)⟩,⟨(R u65 Z1700 65),(R (R Z5139 u84 84) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),(R (R Z5786 u56 56) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,Z6941,Z3570,Z3570⟩⟩,⟨⟨(R u26 Z869 26),Z4671,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1868 u68 68),(R Z5277 u107 107),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2668,(R (R Z5869 u56 56) u120 120),Z2668,Z2668⟩,⟨Z3786,Z7089,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R Z7154 u44 44),(R u1 Z18 1)⟩,⟨(R u27 Z926 27),(R (R Z4722 u56 56) u120 120),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1923,Z5302,Z1923,Z1923⟩,⟨Z2729,(R (R Z6715 u4 4) u68 68),Z2729,Z2729⟩⟩,⟨⟨(R u7 Z305 7),Z4067,Z7438,(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z5616,Z2083,Z2083⟩,⟨(R u57 (R u27 Z3033 27) 57),(R (R Z6788 u4 4) u68 68),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u27 Z503 27),Z4391,Z7732,(R u27 Z503 27)⟩,⟨(R u27 Z1560 27),(R (R Z5018 u56 56) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5731,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3433,(R (R Z6868 u4 4) u68 68),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z746 71),Z4586,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1753,(R Z5165 u84 84),Z1753,Z1753⟩,⟨Z2570,(R (R (R Z5811 u56 56) u107 107) u120 120),Z2570,Z2570⟩,⟨Z3645,(R Z6995 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R Z7211 u44 44),(R u65 Z34 65)⟩,⟨Z1023,(R Z4750 u76 76),Z1023,Z1023⟩,⟨(R u110 Z1955 110),Z5531,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u62 Z2780 62),(R (R Z6733 u4 4) u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4096,(R Z7518 u44 44),(R u71 Z332 71)⟩,⟨(R Z1205 u56 56),(R Z4893 u76 76),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5640 u56 56) u120 120),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3119 u122 122) u128 128),(R (R Z6806 u4 4) u68 68),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z623,(R (R Z4459 u56 56) u120 120),(R Z7753 u28 28),Z623⟩,⟨(R Z1602 u91 91),(R (R Z5051 u56 56) u120 120),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2430,(R Z5753 u107 107),Z2430,Z2430⟩,⟨Z3471,Z6888,Z3471,Z3471⟩⟩,⟨⟨Z783,(R Z4618 u107 107),Z783,Z783⟩,⟨Z1791,(R Z5188 u84 84),Z1791,Z1791⟩,⟨(R Z2610 u122 122),Z5831,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3712,Z7035,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3996 u76 76),(R Z7256 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1074,(R Z4831 u76 76),Z1074,Z1074⟩,⟨(R u7 Z1996 7),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2866,(R (R Z6750 u4 4) u68 68),Z2866,Z2866⟩⟩,⟨⟨Z387,(R Z4152 u84 84),(R Z7589 u28 28),Z387⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z4918 u56 56) u84 84) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2280,Z5680,Z2280,Z2280⟩,⟨Z3255,(R (R Z6823 u4 4) u68 68),Z3255,Z3255⟩⟩,⟨⟨Z663,Z4507,(R Z7813 u44 44),Z663⟩,⟨Z1659,(R Z5111 u84 84),Z1659,Z1659⟩,⟨(R u110 Z2481 110),(R (R Z5771 u56 56) u120 120),(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3528,(R Z6922 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z827 1),Z4650,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1846,Z5262,Z1846,Z1846⟩,⟨Z2646,(R (R Z5850 u56 56) u120 120),Z2646,Z2646⟩,⟨Z3756,(R Z7064 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z267,(R Z4023 u76 76),(R Z7322 u28 28),Z267⟩,⟨Z1105,(R Z4854 u76 76),Z1105,Z1105⟩,⟨Z2043,(R (R Z5595 u56 56) u120 120),Z2043,Z2043⟩,⟨(R u121 Z2955 121),(R (R (R Z6769 u4 4) u28 28) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u26 Z443 26),(R Z4220 u107 107),(R Z7627 u44 44),(R u26 Z443 26)⟩,⟨(R (R Z1470 u25 25) u30 30),Z4978,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨(R Z2320 u46 46),(R (R Z5705 u56 56) u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3333,(R (R (R Z6846 u4 4) u28 28) u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z707 7),(R Z4554 u107 107),(R Z7844 u44 44),(R u7 Z707 7)⟩,⟨Z1706,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1706,Z1706⟩,⟨(R u57 Z2524 57),(R Z5790 u107 107),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3579,Z6965,Z3579,Z3579⟩⟩,⟨⟨(R u26 Z878 26),(R (R Z4681 u56 56) u120 120),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1874,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1874,Z1874⟩,⟨Z2675,(R (R Z5959 u4 4) u68 68),Z2675,Z2675⟩,⟨Z3805,Z7101,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R Z7163 u44 44),(R u65 Z22 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4727 u56 56) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1930,Z5309,Z1930,Z1930⟩,⟨Z2741,(R (R Z6719 u4 4) u68 68),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z319 71),Z4076,(R Z7448 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z4878 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2093 57),(R Z5624 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3055 121),(R (R Z6793 u4 4) u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4411 u56 56) u120 120),(R (R Z7737 u28 28) u44 44),(R (R Z540 u76 76) u91 91)⟩,⟨(R u27 Z1571 27),(R Z5024 u107 107),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u110 Z2396 110),Z5737,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3443,(R (R Z6872 u4 4) u68 68),Z3443,Z3443⟩⟩,⟨⟨Z758,(R Z4592 u107 107),Z758,Z758⟩,⟨Z1758,(R Z5170 u84 84),Z1758,Z1758⟩,⟨Z2579,(R Z5816 u107 107),Z2579,Z2579⟩,⟨Z3663,(R Z7000 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,Z7222,(R u1 Z42 1)⟩,⟨Z1044,(R (R Z4767 u76 76) u84 84),Z1044,Z1044⟩,⟨(R u110 Z1965 110),Z5535,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u62 Z2792 62),(R (R (R Z6738 u4 4) u28 28) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4108,(R Z7530 u28 28),(R u7 Z337 7)⟩,⟨Z1222,(R (R (R Z4898 u56 56) u76 76) u120 120),Z1222,Z1222⟩,⟨Z2171,(R (R Z5650 u56 56) u120 120),Z2171,Z2171⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6810 u4 4) u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z635,Z4467,(R Z7762 u28 28),Z635⟩,⟨Z1606,(R Z5060 u84 84),Z1606,Z1606⟩,⟨(R Z2448 u107 107),(R Z5757 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3491,Z6893,Z3491,Z3491⟩⟩,⟨⟨Z800,Z4624,Z800,Z800⟩,⟨(R Z1813 u107 107),Z5224,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2619,(R (R Z5835 u56 56) u120 120),Z2619,Z2619⟩,⟨Z3718,Z7039,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z194,(R Z4007 u76 76),(R Z7268 u44 44),Z194⟩,⟨Z1079,(R (R (R Z4835 u56 56) u76 76) u120 120),Z1079,Z1079⟩,⟨(R u71 Z2012 71),Z5562,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2873 u120 120),(R (R Z6755 u4 4) u68 68),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4162 u84 84),(R (R Z7593 u28 28) u44 44),(R u1 Z405 1)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R Z4928 u107 107),(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5685,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z6833 u4 4) u68 68),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4519 u107 107),Z7822,(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1674 1),(R Z5121 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2487,(R (R Z5776 u56 56) u120 120),Z2487,Z2487⟩,⟨Z3546,(R Z6928 u44 44),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z847 65),Z4659,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1852,Z5267,Z1852,Z1852⟩,⟨Z2658,Z5856,Z2658,Z2658⟩,⟨Z3762,(R Z7072 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z271,(R Z4030 u76 76),Z7336,Z271⟩,⟨(R Z1125 u118 118),(R (R Z4859 u76 76) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2053 u56 56),Z5600,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2962 121),(R (R Z6773 u4 4) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z453,Z4236,Z7637,Z453⟩,⟨Z1485,Z4990,Z1485,Z1485⟩,⟨(R u110 Z2330 110),Z5710,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3372,(R (R (R Z6852 u4 4) u44 44) u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),Z4559,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R Z5150 u84 84),Z1723,Z1723⟩,⟨(R u121 Z2538 121),(R Z5796 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3595,Z6975,Z3595,Z3595⟩⟩,⟨⟨Z887,Z4696,Z887,Z887⟩,⟨Z1894,Z5287,Z1894,Z1894⟩,⟨Z2682,Z6059,Z2682,Z2682⟩,⟨Z3820,Z7122,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,Z7172,(R u65 Z26 65)⟩,⟨(R Z969 u91 91),(R Z4739 u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1940,Z5510,Z1940,Z1940⟩,⟨Z2761,(R (R Z6723 u4 4) u68 68),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z324 71),Z4083,Z7455,(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R Z4883 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R (R Z5629 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6798 u4 4) u68 68),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z547,Z4431,(R Z7742 u28 28),Z547⟩,⟨Z1582,Z5035,Z1582,Z1582⟩,⟨Z2404,(R (R Z5744 u56 56) u120 120),Z2404,Z2404⟩,⟨Z3449,(R (R Z6876 u4 4) u68 68),Z3449,Z3449⟩⟩,⟨⟨Z772,(R Z4600 u107 107),Z772,Z772⟩,⟨Z1762,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1762,Z1762⟩,⟨(R Z2585 u58 58),(R (R Z5820 u56 56) u120 120),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3672,Z7011,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3974 u76 76),Z7235,(R u65 Z67 65)⟩,⟨Z1053,(R Z4780 u76 76),Z1053,Z1053⟩,⟨(R u7 Z1981 7),Z5543,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2838,(R (R Z6742 u4 4) u68 68),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4112 u56 56) u120 120),(R Z7542 u44 44),(R u7 Z344 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4903 u76 76),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u110 Z2180 110),Z5664,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R (R Z6814 u4 4) u44 44) u68 68),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z647,(R Z4480 u107 107),(R Z7766 u28 28),Z647⟩,⟨Z1637,(R Z5067 u84 84),Z1637,Z1637⟩,⟨(R Z2452 u107 107),Z5761,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3509,Z6901,Z3509,Z3509⟩⟩,⟨⟨(R Z807 u76 76),Z4636,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1817 u107 107),Z5243,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2632,(R (R Z5840 u56 56) u120 120),Z2632,Z2632⟩,⟨Z3733,Z7045,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4012 u76 76),Z7294,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R (R Z4840 u76 76) u107 107),Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z5571,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2877,(R (R Z6759 u4 4) u68 68),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z422 65),(R Z4172 u84 84),Z7613,(R u65 Z422 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z4934 u56 56) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2294 u76 76),Z5692,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3318,(R (R Z6838 u4 4) u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u110 Z685 110),Z4526,Z7826,(R u110 Z685 110)⟩,⟨(R u65 Z1692 65),(R Z5126 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u110 Z2495 110),Z5782,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3564,Z6934,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z854 65),Z4665,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1861,Z5272,Z1861,Z1861⟩,⟨Z2663,(R (R Z5861 u56 56) u120 120),Z2663,Z2663⟩,⟨Z3778,(R Z7078 u44 44),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z292,(R (R (R Z4040 u56 56) u76 76) u120 120),(R Z7353 u28 28),Z292⟩,⟨(R u7 Z1132 7),(R Z4864 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2069,Z5604,Z2069,Z2069⟩,⟨(R u57 Z3019 57),(R (R Z6779 u4 4) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4244 u56 56) u120 120),(R Z7646 u28 28),(R u26 Z460 26)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5002,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2339,Z5716,Z2339,Z2339⟩,⟨Z3378,(R (R (R Z6859 u4 4) u44 44) u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),Z4566,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,(R Z5155 u84 84),Z1735,Z1735⟩,⟨(R u121 Z2547 121),(R Z5801 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,Z6979,Z3614,Z3614⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4701,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1905,Z5291,Z1905,Z1905⟩,⟨Z2700,(R Z6131 u28 28),Z2700,Z2700⟩,⟨Z3830,(R (R Z7133 u28 28) u44 44),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,Z7147,(R u1 Z5 1)⟩,⟨Z917,Z4716,Z917,Z917⟩,⟨Z1920,Z5299,Z1920,Z1920⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6563 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z298,(R Z4048 u76 76),(R Z7407 u44 44),Z298⟩,⟨(R u7 Z1143 7),(R (R Z4870 u76 76) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2080 u120 120),Z5611,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3030 57),(R (R Z6785 u4 4) u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4384,(R Z7692 u28 28),(R Z491 u90 90)⟩,⟨Z1557,Z5015,Z1557,Z1557⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5728,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3388,(R (R (R Z6865 u4 4) u44 44) u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4578 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1750,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1750,Z1750⟩,⟨Z2560,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2560,Z2560⟩,⟨Z3620,(R Z6992 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R Z7192 u28 28),(R u65 Z31 65)⟩,⟨(R Z992 u28 28),(R Z4746 u76 76),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1951,(R (R Z5518 u56 56) u120 120),Z1951,Z1951⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z6729 u4 4) u68 68),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4091,(R Z7502 u28 28),(R u71 Z329 71)⟩,⟨Z1187,(R Z4889 u76 76),Z1187,Z1187⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5637,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3107,(R (R Z6803 u4 4) u68 68),Z3107,Z3107⟩⟩,⟨⟨Z609,Z4440,(R (R Z7750 u28 28) u44 44),Z609⟩,⟨Z1595,(R (R Z5044 u56 56) u120 120),Z1595,Z1595⟩,⟨Z2413,(R (R Z5750 u56 56) u120 120),Z2413,Z2413⟩,⟨Z3458,(R (R Z6883 u4 4) u68 68),Z3458,Z3458⟩⟩,⟨⟨Z779,(R (R (R Z4611 u56 56) u107 107) u120 120),Z779,Z779⟩,⟨Z1773,(R Z5182 u84 84),Z1773,Z1773⟩,⟨Z2602,Z5827,Z2602,Z2602⟩,⟨Z3707,Z7024,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3980 u76 76) u84 84),(R (R Z7253 u28 28) u44 44),Z88⟩,⟨Z1067,(R (R (R Z4823 u56 56) u76 76) u120 120),Z1067,Z1067⟩,⟨(R u7 Z1992 7),Z5550,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,(R (R Z6747 u4 4) u68 68),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z369 71),(R Z4147 u84 84),Z7582,(R u71 Z369 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z4913 u84 84),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2212 u44 44),(R Z5673 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3234 u64 64),(R (R (R Z6819 u4 4) u28 28) u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z653,(R (R Z4502 u56 56) u120 120),(R Z7799 u44 44),Z653⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5104 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5766,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3522,Z6916,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z817 1),Z4646,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,Z5258,Z1830,Z1830⟩,⟨Z2643,(R (R Z5847 u56 56) u120 120),Z2643,Z2643⟩,⟨Z3741,(R Z7058 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z247,(R Z4019 u76 76),Z7302,Z247⟩,⟨(R Z1101 u30 30),(R Z4849 u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2032,Z5586,Z2032,Z2032⟩,⟨(R u57 Z2943 57),(R (R Z6764 u4 4) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4186 u84 84),Z7624,(R u65 Z431 65)⟩,⟨Z1447,Z4975,Z1447,Z1447⟩,⟨(R Z2316 u46 46),(R (R Z5702 u56 56) u120 120),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3326,(R (R (R Z6843 u4 4) u28 28) u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u110 Z696 110),(R (R Z4542 u56 56) u120 120),Z7841,(R u110 Z696 110)⟩,⟨(R u65 Z1701 65),(R Z5141 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),(R (R Z5787 u56 56) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,(R Z6942 u44 44),Z3572,Z3572⟩⟩,⟨⟨(R u26 Z873 26),Z4672,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1869 u68 68),(R Z5279 u107 107),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2669,(R (R Z5870 u56 56) u120 120),Z2669,Z2669⟩,⟨Z3789,Z7090,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,Z7158,(R u65 Z19 65)⟩,⟨(R u27 Z932 27),(R (R Z4723 u56 56) u120 120),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z1924,(R (R Z5304 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2731,(R (R Z6716 u4 4) u68 68),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z309 7),Z4068,(R Z7445 u28 28),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R (R Z4875 u76 76) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R Z5617 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u27 Z3034 27) 57),(R (R (R Z6789 u4 4) u44 44) u68 68),(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u27 Z509 27),Z4399,(R Z7733 u28 28),(R u27 Z509 27)⟩,⟨(R u27 Z1564 27),Z5020,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z5734,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3437,(R (R Z6869 u4 4) u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z748 71),Z4587,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1754,(R Z5167 u84 84),Z1754,Z1754⟩,⟨Z2572,(R Z5813 u107 107),Z2572,Z2572⟩,⟨Z3649,(R Z6996 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,Z3883,Z7213,Z35⟩,⟨Z1032,(R (R Z4751 u76 76) u84 84),Z1032,Z1032⟩,⟨Z1957,Z5532,Z1957,Z1957⟩,⟨(R u62 Z2781 62),(R (R Z6734 u4 4) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4100,(R Z7522 u28 28),(R u71 Z333 71)⟩,⟨(R Z1206 u56 56),(R Z4894 u76 76),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u110 Z2163 110),Z5646,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z6807 u4 4) u68 68),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z625,Z4462,(R Z7754 u28 28),Z625⟩,⟨Z1603,Z5052,Z1603,Z1603⟩,⟨Z2435,(R Z5754 u107 107),Z2435,Z2435⟩,⟨Z3472,Z6889,Z3472,Z3472⟩⟩,⟨⟨Z787,(R Z4619 u107 107),Z787,Z787⟩,⟨Z1792,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1792,Z1792⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z5832 u56 56) u120 120),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3713,Z7036,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3998 u76 76),(R Z7261 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1075,(R Z4832 u76 76),Z1075,Z1075⟩,⟨(R u7 Z1997 7),(R Z5557 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2868,(R (R Z6751 u4 4) u68 68),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4154 u84 84) u107 107),(R Z7590 u28 28),(R u1 Z389 1)⟩,⟨(R u27 Z1358 27),(R Z4919 u84 84),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2282,Z5681,Z2282,Z2282⟩,⟨Z3256,(R (R (R Z6829 u4 4) u28 28) u68 68),Z3256,Z3256⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4510,Z7816,(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u110 Z2482 110),Z5772,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3530,Z6923,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z840 65),Z4651,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1847,Z5264,Z1847,Z1847⟩,⟨Z2647,(R (R Z5851 u56 56) u120 120),Z2647,Z2647⟩,⟨Z3758,Z7066,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z268,(R Z4024 u76 76),Z7326,Z268⟩,⟨Z1108,(R (R (R Z4856 u56 56) u76 76) u120 120),Z1108,Z1108⟩,⟨Z2045,Z5597,Z2045,Z2045⟩,⟨(R u121 Z2956 121),(R (R Z6770 u4 4) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u26 Z446 26),Z4223,Z7630,(R u26 Z446 26)⟩,⟨(R Z1471 u30 30),Z4985,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u110 Z2323 110),(R (R Z5706 u56 56) u120 120),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3337,(R (R (R Z6847 u4 4) u28 28) u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z710 7),(R Z4555 u107 107),Z7847,(R u7 Z710 7)⟩,⟨Z1712,(R Z5146 u84 84),Z1712,Z1712⟩,⟨(R u57 Z2525 57),(R Z5791 u107 107),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3589,Z6968,Z3589,Z3589⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z4683 u56 56) u120 120),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1876,(R Z5283 u107 107),Z1876,Z1876⟩,⟨Z2676,(R (R Z5963 u4 4) u68 68),Z2676,Z2676⟩,⟨Z3806,(R Z7103 u44 44),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R Z7167 u44 44),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R Z4728 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,(R (R Z5310 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2744,(R (R Z6720 u4 4) u68 68),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z320 71),Z4079,(R (R Z7449 u28 28) u44 44),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R Z4879 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),Z5626,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3069 u91 91) u107 107),(R (R Z6794 u4 4) u68 68),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4412 u56 56) u120 120),(R Z7738 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨(R u27 Z1572 27),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2401,Z5739,Z2401,Z2401⟩,⟨Z3445,(R (R Z6873 u4 4) u68 68),Z3445,Z3445⟩⟩,⟨⟨Z761,(R Z4594 u107 107),Z761,Z761⟩,⟨Z1759,(R Z5171 u84 84),Z1759,Z1759⟩,⟨(R Z2581 u58 58),Z5817,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3665,Z7002,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3895 u76 76),(R Z7223 u44 44),(R u1 Z43 1)⟩,⟨Z1046,(R Z4773 u76 76),Z1046,Z1046⟩,⟨(R u110 Z1968 110),(R (R Z5539 u56 56) u120 120),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R Z2795 u56 56),(R (R Z6739 u4 4) u68 68),(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4109 u56 56) u120 120),(R Z7535 u44 44),(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),(R Z4900 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u110 Z2173 110),(R (R Z5651 u56 56) u120 120),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6811 u4 4) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z641,Z4470,(R (R Z7763 u28 28) u44 44),Z641⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5062 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2449 u107 107),(R (R (R Z5758 u56 56) u107 107) u120 120),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3498,Z6895,Z3498,Z3498⟩⟩,⟨⟨Z804,Z4627,Z804,Z804⟩,⟨Z1814,Z5231,Z1814,Z1814⟩,⟨Z2620,(R (R Z5836 u56 56) u120 120),Z2620,Z2620⟩,⟨Z3719,Z7040,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4008 u76 76),Z7285,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z4837 u76 76),Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R (R Z5563 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2874 u120 120),(R (R Z6756 u4 4) u68 68),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4167 u84 84),(R Z7594 u28 28),(R u65 Z415 65)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),Z4931,(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5686,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R (R Z6835 u4 4) u44 44) u68 68),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z680,(R Z4520 u107 107),(R Z7823 u44 44),Z680⟩,⟨(R u1 Z1675 1),(R Z5122 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2489,Z5778,Z2489,Z2489⟩,⟨Z3547,Z6929,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4662 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1855,(R Z5268 u107 107),Z1855,Z1855⟩,⟨Z2660,(R (R Z5857 u56 56) u120 120),Z2660,Z2660⟩,⟨Z3763,Z7073,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z287,(R Z4032 u76 76),Z7337,Z287⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4860 u76 76),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2054 u56 56),Z5601,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2963 121),(R (R Z6774 u4 4) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u26 Z454 26),Z4240,(R Z7639 u44 44),(R u26 Z454 26)⟩,⟨Z1487,Z4991,Z1487,Z1487⟩,⟨Z2332,Z5713,Z2332,Z2332⟩,⟨Z3373,(R (R Z6856 u4 4) u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),Z4560,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,(R Z5151 u84 84),Z1724,Z1724⟩,⟨(R u121 Z2541 121),(R Z5797 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,Z6976,Z3596,Z3596⟩⟩,⟨⟨Z897,(R (R Z4698 u56 56) u120 120),Z897,Z897⟩,⟨Z1897,Z5288,Z1897,Z1897⟩,⟨Z2686,Z6103,Z2686,Z2686⟩,⟨Z3823,(R Z7124 u44 44),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,Z7173,(R u65 Z27 65)⟩,⟨Z971,(R (R Z4742 u76 76) u107 107),Z971,Z971⟩,⟨(R Z1945 u46 46),Z5511,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2764,(R (R Z6724 u4 4) u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z325 71),Z4084,Z7456,(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R Z4884 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z5631,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z6799 u4 4) u68 68),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4432,(R Z7743 u28 28),(R (R Z569 u28 28) u44 44)⟩,⟨Z1583,Z5036,Z1583,Z1583⟩,⟨Z2405,Z5745,Z2405,Z2405⟩,⟨Z3451,(R (R (R Z6878 u4 4) u44 44) u68 68),Z3451,Z3451⟩⟩,⟨⟨Z774,(R Z4602 u107 107),Z774,Z774⟩,⟨Z1763,(R Z5176 u84 84),Z1763,Z1763⟩,⟨(R Z2586 u58 58),Z5821,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3675,Z7016,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3975 u76 76),Z7243,(R u65 Z68 65)⟩,⟨Z1054,(R (R (R Z4781 u56 56) u76 76) u120 120),Z1054,Z1054⟩,⟨(R u7 Z1984 7),Z5545,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2840,(R (R Z6743 u4 4) u68 68),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z362 71),Z4114,(R Z7557 u44 44),(R u71 Z362 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4904 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2186 u122 122),Z5668,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3211,(R (R Z6815 u4 4) u68 68),Z3211,Z3211⟩⟩,⟨⟨Z649,Z4482,(R Z7767 u28 28),Z649⟩,⟨Z1638,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1638,Z1638⟩,⟨(R Z2453 u107 107),Z5762,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3512,Z6905,Z3512,Z3512⟩⟩,⟨⟨Z808,(R (R Z4639 u56 56) u120 120),Z808,Z808⟩,⟨Z1818,Z5247,Z1818,Z1818⟩,⟨Z2634,Z5842,Z2634,Z2634⟩,⟨Z3735,Z7046,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4014 u76 76) u107 107),Z7295,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1089,(R Z4841 u76 76),Z1089,Z1089⟩,⟨(R u71 Z2021 71),(R (R Z5574 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2938 57),(R (R (R Z6760 u4 4) u44 44) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z7614 u44 44),(R u65 Z424 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z4935,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2295,Z5693,Z2295,Z2295⟩,⟨Z3319,(R (R (R Z6839 u4 4) u28 28) u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u110 Z687 110),Z4527,(R Z7828 u44 44),(R u110 Z687 110)⟩,⟨(R u65 Z1694 65),(R Z5132 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,(R (R Z5783 u56 56) u120 120),Z2498,Z2498⟩,⟨Z3566,(R Z6936 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z856 65),Z4666,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1865,Z5273,Z1865,Z1865⟩,⟨Z2664,(R (R Z5863 u56 56) u120 120),Z2664,Z2664⟩,⟨Z3780,Z7082,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z293,(R Z4042 u76 76),(R Z7357 u28 28),Z293⟩,⟨(R u7 Z1135 7),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2074,(R (R Z5605 u56 56) u120 120),Z2074,Z2074⟩,⟨(R u57 Z3020 57),(R (R Z6780 u4 4) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4248,(R Z7647 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5009 u56 56) u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),(R (R (R Z5722 u56 56) u107 107) u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3382,(R (R Z6860 u4 4) u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),Z4567,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1736,(R Z5156 u84 84),Z1736,Z1736⟩,⟨(R u121 Z2548 121),(R Z5802 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,Z6981,Z3615,Z3615⟩⟩,⟨⟨(R Z913 u84 84),Z4704,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1909,Z5292,Z1909,Z1909⟩,⟨Z2706,Z6271,Z2706,Z2706⟩,⟨Z3833,(R Z7134 u28 28),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R Z7148 u44 44),(R u1 Z13 1)⟩,⟨(R u27 Z919 27),Z4719,(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z1921,(R (R Z5300 u56 56) u120 120),Z1921,Z1921⟩,⟨Z2719,Z6683,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z302 7),Z4055,(R Z7413 u28 28),(R u7 Z302 7)⟩,⟨(R u7 Z1145 7),(R (R Z4871 u76 76) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u120 120),Z5613,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 (R u27 Z3031 27) 57),(R (R Z6786 u4 4) u68 68),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4387 u107 107),(R (R Z7693 u28 28) u44 44),(R (R Z492 u76 76) u90 90)⟩,⟨(R u27 Z1558 27),Z5016,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R (R Z5729 u56 56) u120 120),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3390,(R (R Z6866 u4 4) u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4579 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1751,(R (R Z5163 u84 84) u107 107),Z1751,Z1751⟩,⟨Z2563,(R Z5809 u107 107),Z2563,Z2563⟩,⟨Z3635,(R Z6993 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,Z7199,(R u65 Z32 65)⟩,⟨(R (R Z994 u4 4) u28 28),(R Z4747 u76 76),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R u110 Z1952 110),Z5519,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R Z2771 u125 125),(R (R Z6731 u4 4) u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4092,(R Z7508 u44 44),(R u71 Z330 71)⟩,⟨Z1193,(R Z4890 u76 76),Z1193,Z1193⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5638,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3117,(R (R Z6804 u4 4) u68 68),Z3117,Z3117⟩⟩,⟨⟨Z620,Z4443,(R Z7751 u28 28),Z620⟩,⟨(R Z1600 u91 91),Z5046,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2427,(R (R Z5751 u56 56) u120 120),Z2427,Z2427⟩,⟨Z3469,Z6884,Z3469,Z3469⟩⟩,⟨⟨Z780,(R (R (R Z4612 u56 56) u107 107) u120 120),Z780,Z780⟩,⟨Z1787,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1787,Z1787⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z5829 u56 56) u120 120),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3708,Z7026,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3984 u76 76),(R Z7254 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,(R Z4825 u76 76),Z1070,Z1070⟩,⟨(R u7 Z1993 7),(R Z5553 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,(R (R Z6748 u4 4) u68 68),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z370 71),(R Z4150 u84 84),Z7587,(R u71 Z370 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z4915 u84 84),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2213 u44 44),(R (R (R Z5677 u56 56) u107 107) u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3235 u64 64),(R (R Z6820 u4 4) u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z654,(R (R Z4504 u56 56) u120 120),(R Z7808 u44 44),Z654⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5105 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5767,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3524,Z6919,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z821 1),Z4647,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5259 u107 107),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2644,Z5848,Z2644,Z2644⟩,⟨Z3752,Z7059,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z263,(R Z4020 u76 76),(R Z7303 u44 44),Z263⟩,⟨(R Z1102 u30 30),(R Z4851 u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2035,Z5588,Z2035,Z2035⟩,⟨(R u57 Z2945 57),(R (R Z6766 u4 4) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z436,Z4215,Z7625,Z436⟩,⟨Z1461,(R (R Z4976 u56 56) u120 120),Z1461,Z1461⟩,⟨(R Z2318 u46 46),Z5703,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3327,(R (R (R (R Z6844 u4 4) u28 28) u44 44) u68 68),Z3327,Z3327⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4543 u56 56) u120 120),Z7842,(R Z699 u94 94)⟩,⟨(R u65 Z1703 65),(R Z5142 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2516 57),Z5788,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3574,(R Z6949 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u26 Z875 26),Z4676,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1870 u68 68),(R Z5280 u107 107),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2670,Z5871,Z2670,Z2670⟩,⟨Z3801,(R Z7091 u44 44),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,Z7161,(R u65 Z20 65)⟩,⟨(R u27 Z935 27),(R (R Z4724 u56 56) u120 120),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1925,(R (R Z5307 u56 56) u120 120),Z1925,Z1925⟩,⟨Z2735,(R (R Z6717 u4 4) u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z317 7),Z4071,(R Z7446 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R Z4876 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R Z5619 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3045 121),(R (R Z6790 u4 4) u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u27 Z512 27),Z4402,(R Z7735 u28 28),(R u27 Z512 27)⟩,⟨(R u27 Z1565 27),(R Z5021 u107 107),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R (R Z5735 u56 56) u120 120),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3439,(R (R (R Z6870 u4 4) u44 44) u68 68),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z749 71),(R Z4590 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1755,(R Z5168 u84 84),Z1755,Z1755⟩,⟨Z2573,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2573,Z2573⟩,⟨Z3656,(R (R Z6997 u28 28) u44 44),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R Z7217 u28 28),(R u1 Z40 1)⟩,⟨Z1038,(R (R Z4764 u76 76) u84 84),Z1038,Z1038⟩,⟨(R u110 Z1961 110),(R Z5533 u107 107),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u62 Z2789 62),(R (R Z6735 u4 4) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z334,Z4104,(R Z7528 u28 28),Z334⟩,⟨(R Z1207 u56 56),(R (R (R Z4895 u56 56) u76 76) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2164,(R (R Z5647 u56 56) u120 120),Z2164,Z2164⟩,⟨(R (R Z3123 u122 122) u128 128),(R (R (R Z6808 u4 4) u28 28) u68 68),(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨Z628,Z4464,(R Z7760 u28 28),Z628⟩,⟨(R Z1604 u91 91),(R (R Z5054 u56 56) u120 120),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2437,(R Z5755 u107 107),Z2437,Z2437⟩,⟨Z3473,(R Z6891 u28 28),Z3473,Z3473⟩⟩,⟨⟨Z794,(R Z4620 u107 107),Z794,Z794⟩,⟨Z1794,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1794,Z1794⟩,⟨(R (R Z2612 u118 118) u122 122),Z5833,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3715,Z7037,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4000 u76 76),Z7262,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R Z4833 u76 76),Z1076,Z1076⟩,⟨(R u71 Z2007 71),(R Z5558 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2869,(R (R Z6752 u4 4) u68 68),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z392 1),(R Z4158 u84 84),(R Z7591 u28 28),(R u1 Z392 1)⟩,⟨(R u27 Z1361 27),(R Z4920 u84 84),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2285,Z5683,Z2285,Z2285⟩,⟨Z3257,(R (R Z6830 u4 4) u68 68),Z3257,Z3257⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4515,Z7817,(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z5114 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u110 Z2484 110),Z5774,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3531,Z6926,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z843 65),Z4654,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1849,(R (R Z5265 u56 56) u120 120),Z1849,Z1849⟩,⟨Z2648,Z5852,Z2648,Z2648⟩,⟨Z3759,Z7069,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z269,(R Z4026 u76 76),(R Z7333 u28 28),Z269⟩,⟨Z1114,(R Z4857 u76 76),Z1114,Z1114⟩,⟨Z2048,Z5598,Z2048,Z2048⟩,⟨(R u121 Z2957 121),(R (R Z6771 u4 4) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u26 Z450 26),Z4224,Z7631,(R u26 Z450 26)⟩,⟨(R (R Z1472 u25 25) u30 30),Z4987,(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,⟨(R u110 Z2325 110),Z5707,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3339,(R (R Z6849 u4 4) u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z713 7),(R Z4556 u107 107),Z7848,(R u7 Z713 7)⟩,⟨Z1717,(R (R Z5148 u84 84) u107 107),Z1717,Z1717⟩,⟨Z2530,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2530,Z2530⟩,⟨Z3591,(R Z6972 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z4684 u56 56) u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1879,(R Z5284 u107 107),Z1879,Z1879⟩,⟨Z2680,(R (R Z6007 u4 4) u68 68),Z2680,Z2680⟩,⟨Z3808,Z7105,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R Z7168 u44 44),(R u65 Z24 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4730,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1936,(R (R Z5311 u56 56) u120 120),Z1936,Z1936⟩,⟨Z2745,(R (R (R Z6721 u4 4) u28 28) u68 68),Z2745,Z2745⟩⟩,⟨⟨(R u71 Z321 71),Z4080,(R Z7450 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2100 57),Z5627,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3071,(R (R Z6795 u4 4) u68 68),Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4416,(R Z7739 u28 28),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1577,Z5029,Z1577,Z1577⟩,⟨Z2402,(R (R Z5740 u56 56) u120 120),Z2402,Z2402⟩,⟨Z3446,(R (R (R Z6874 u4 4) u44 44) u68 68),Z3446,Z3446⟩⟩,⟨⟨Z770,(R Z4595 u107 107),Z770,Z770⟩,⟨Z1760,(R Z5172 u84 84),Z1760,Z1760⟩,⟨(R Z2582 u58 58),Z5818,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3668,Z7003,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3939 u107 107),Z7224,(R u1 Z44 1)⟩,⟨Z1049,(R Z4774 u76 76),Z1049,Z1049⟩,⟨(R Z1973 u118 118),Z5540,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2825,(R (R Z6740 u4 4) u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4110 u56 56) u120 120),Z7537,(R u7 Z342 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z4901 u56 56) u76 76) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u110 Z2175 110),Z5652,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6812 u4 4) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z644,Z4474,(R (R Z7764 u28 28) u44 44),Z644⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5064 u84 84) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2450 u107 107),(R Z5759 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3500,Z6896,Z3500,Z3500⟩⟩,⟨⟨(R Z805 u76 76),Z4630,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1815 u107 107),Z5236,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2623,Z5837,Z2623,Z2623⟩,⟨Z3722,Z7041,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4010 u76 76),Z7286,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1083,(R Z4838 u76 76),Z1083,Z1083⟩,⟨(R u71 Z2016 71),Z5565,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2875 u120 120),(R (R Z6757 u4 4) u68 68),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4168 u84 84),(R Z7595 u28 28),(R u65 Z418 65)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),Z4932,(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z5690 u56 56) u120 120),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z6836 u4 4) u68 68),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u110 Z682 110),Z4523,Z7824,(R u110 Z682 110)⟩,⟨(R u1 Z1678 1),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u110 Z2491 110),(R (R Z5780 u56 56) u120 120),(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3550,Z6931,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4663 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1856,Z5269,Z1856,Z1856⟩,⟨Z2661,Z5859,Z2661,Z2661⟩,⟨Z3767,Z7076,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z289,(R (R (R Z4038 u56 56) u76 76) u120 120),Z7338,Z289⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4862 u76 76),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2057,Z5602,Z2057,Z2057⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z6775 u4 4) u44 44) u68 68),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4241 u56 56) u120 120),(R Z7643 u28 28),(R u26 Z456 26)⟩,⟨Z1490,Z4992,Z1490,Z1490⟩,⟨Z2334,(R (R Z5714 u56 56) u120 120),Z2334,Z2334⟩,⟨Z3375,(R (R Z6857 u4 4) u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),Z4562,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,(R Z5153 u84 84),Z1726,Z1726⟩,⟨(R u121 Z2542 121),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3610,Z6977,Z3610,Z3610⟩⟩,⟨⟨Z909,(R (R Z4699 u56 56) u120 120),Z909,Z909⟩,⟨Z1900,(R (R Z5289 u56 56) u120 120),Z1900,Z1900⟩,⟨Z2694,Z6107,Z2694,Z2694⟩,⟨Z3824,(R Z7128 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R Z7178 u28 28),(R u65 Z28 65)⟩,⟨Z974,(R Z4743 u76 76),Z974,Z974⟩,⟨(R Z1948 u46 46),(R Z5512 u107 107),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z6725 u4 4) u68 68),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4086 u107 107),(R Z7491 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R Z4885 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z5632,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z6800 u4 4) u68 68),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R Z4434 u107 107),(R (R Z7744 u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨Z1588,Z5038,Z1588,Z1588⟩,⟨Z2406,(R (R Z5747 u56 56) u120 120),Z2406,Z2406⟩,⟨Z3452,(R (R (R Z6879 u4 4) u44 44) u68 68),Z3452,Z3452⟩⟩,⟨⟨Z775,(R Z4604 u107 107),Z775,Z775⟩,⟨Z1764,(R Z5179 u84 84),Z1764,Z1764⟩,⟨Z2589,Z5822,Z2589,Z2589⟩,⟨Z3677,Z7019,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3976 u76 76),(R Z7249 u28 28),(R u65 Z69 65)⟩,⟨Z1056,(R Z4813 u76 76),Z1056,Z1056⟩,⟨(R u7 Z1986 7),Z5547,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2848 u56 56),(R (R (R Z6744 u4 4) u44 44) u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4119,(R Z7561 u44 44),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R Z4908 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2200,(R (R Z5669 u56 56) u120 120),Z2200,Z2200⟩,⟨Z3231,(R (R Z6816 u4 4) u68 68),Z3231,Z3231⟩⟩,⟨⟨Z650,Z4486,(R Z7768 u28 28),Z650⟩,⟨Z1640,(R Z5071 u84 84),Z1640,Z1640⟩,⟨Z2454,Z5763,Z2454,Z2454⟩,⟨Z3517,Z6908,Z3517,Z3517⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4640 u56 56) u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1819,Z5252,Z1819,Z1819⟩,⟨Z2635,(R (R Z5844 u56 56) u120 120),Z2635,Z2635⟩,⟨Z3737,(R Z7049 u44 44),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4015 u76 76) u107 107),(R Z7297 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1095,(R Z4843 u76 76),Z1095,Z1095⟩,⟨(R u71 Z2022 71),(R (R Z5578 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),(R (R Z6761 u4 4) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7615,(R u65 Z427 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z4966,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2306,(R (R Z5695 u56 56) u120 120),Z2306,Z2306⟩,⟨Z3321,(R (R (R Z6840 u4 4) u28 28) u68 68),Z3321,Z3321⟩⟩,⟨⟨Z689,Z4528,Z7830,Z689⟩,⟨(R u65 Z1695 65),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2505 u128 128),Z5784,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3568,Z6937,Z3568,Z3568⟩⟩,⟨⟨Z859,Z4667,Z859,Z859⟩,⟨(R Z1866 u68 68),(R (R Z5274 u56 56) u120 120),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2665,(R (R Z5866 u56 56) u120 120),Z2665,Z2665⟩,⟨Z3782,(R Z7085 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z294,(R Z4045 u76 76),(R (R Z7358 u28 28) u44 44),Z294⟩,⟨(R u7 Z1137 7),(R Z4867 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2077 u120 120),Z5607,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3021 57),(R (R Z6782 u4 4) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4252,(R (R Z7648 u28 28) u44 44),(R Z488 u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5010,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z5723 u107 107),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3384,(R (R Z6861 u4 4) u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z733 71),Z4570,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1741,(R (R Z5157 u84 84) u107 107),Z1741,Z1741⟩,⟨(R u121 Z2550 121),(R Z5803 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3616,(R Z6982 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4706,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1911,Z5294,Z1911,Z1911⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6311 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3835,(R Z7136 u28 28),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3859,Z7149,(R u1 Z15 1)⟩,⟨(R u27 Z922 27),Z4720,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1922,Z5301,Z1922,Z1922⟩,⟨Z2722,(R (R Z6713 u4 4) u68 68),Z2722,Z2722⟩⟩,⟨⟨(R u7 Z304 7),Z4056,Z7428,(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R (R Z4872 u76 76) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2082 u120 120),(R (R Z5614 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3032 57),(R (R Z6787 u4 4) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,(R Z4388 u107 107),(R Z7695 u28 28),Z493⟩,⟨(R u27 Z1559 27),Z5017,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5730,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3425,(R (R Z6867 u4 4) u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4580 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1752,(R (R Z5164 u84 84) u107 107),Z1752,Z1752⟩,⟨Z2566,(R Z5810 u107 107),Z2566,Z2566⟩,⟨Z3644,(R Z6994 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,Z7210,(R u65 Z33 65)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R (R Z4748 u56 56) u76 76) u120 120),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1954,(R (R Z5529 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u62 Z2777 62),(R (R Z6732 u4 4) u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4095,(R Z7512 u28 28),(R u71 Z331 71)⟩,⟨Z1203,(R (R (R Z4891 u56 56) u76 76) u120 120),Z1203,Z1203⟩,⟨(R (R Z2161 u46 46) u58 58),Z5639,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3118 u122 122) u128 128),(R (R Z6805 u4 4) u68 68),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z621,Z4450,(R Z7752 u28 28),Z621⟩,⟨(R Z1601 u91 91),(R (R Z5048 u56 56) u120 120),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2429,Z5752,Z2429,Z2429⟩,⟨Z3470,Z6887,Z3470,Z3470⟩⟩,⟨⟨Z782,(R Z4614 u107 107),Z782,Z782⟩,⟨Z1788,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1788,Z1788⟩,⟨(R (R Z2608 u118 118) u122 122),Z5830,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3710,(R Z7027 u44 44),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3994 u76 76),(R Z7255 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1072,(R Z4830 u76 76),Z1072,Z1072⟩,⟨(R u7 Z1995 7),(R Z5555 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2865,(R (R Z6749 u4 4) u68 68),Z2865,Z2865⟩⟩,⟨⟨(R Z386 u68 68),(R Z4151 u84 84),(R Z7588 u28 28),(R Z386 u68 68)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z4917 u84 84),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2279,(R Z5679 u107 107),Z2279,Z2279⟩,⟨Z3254,(R (R Z6822 u4 4) u68 68),Z3254,Z3254⟩⟩,⟨⟨Z657,Z4505,Z7810,Z657⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5109 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5770,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3525,Z6920,Z3525,Z3525⟩⟩,⟨⟨(R u1 Z823 1),Z4648,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1845,Z5261,Z1845,Z1845⟩,⟨Z2645,Z5849,Z2645,Z2645⟩,⟨Z3753,Z7063,Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z265,(R Z4022 u76 76),Z7314,Z265⟩,⟨Z1103,(R Z4853 u76 76),Z1103,Z1103⟩,⟨Z2041,Z5592,Z2041,Z2041⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R Z6768 u4 4) u68 68),(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩⟩,⟨⟨Z440,Z4216,Z7626,Z440⟩,⟨(R (R Z1469 u25 25) u30 30),Z4977,(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨(R Z2319 u46 46),Z5704,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3328,(R (R (R Z6845 u4 4) u28 28) u68 68),Z3328,Z3328⟩⟩,⟨⟨Z705,Z4551,(R Z7843 u44 44),Z705⟩,⟨(R u65 Z1704 65),(R Z5144 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),(R Z5789 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,(R Z6955 u44 44),Z3575,Z3575⟩⟩,⟨⟨Z877,Z4679,Z877,Z877⟩,⟨Z1871,(R Z5281 u107 107),Z1871,Z1871⟩,⟨Z2674,(R (R Z5872 u56 56) u120 120),Z2674,Z2674⟩,⟨Z3803,Z7096,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,Z7162,(R u65 Z21 65)⟩,⟨Z940,(R (R Z4726 u56 56) u120 120),Z940,Z940⟩,⟨Z1928,Z5308,Z1928,Z1928⟩,⟨Z2740,(R (R Z6718 u4 4) u68 68),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z318 71),Z4074,(R Z7447 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R Z4877 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2091 57),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),(R (R Z6791 u4 4) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z515,Z4408,(R Z7736 u28 28),Z515⟩,⟨(R u27 Z1566 27),(R Z5022 u107 107),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z5736,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3441,(R (R Z6871 u4 4) u68 68),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),(R Z4591 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1757,Z1757⟩,⟨Z2576,(R (R (R Z5815 u56 56) u107 107) u120 120),Z2576,Z2576⟩,⟨Z3658,(R Z6999 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,Z7220,(R u1 Z41 1)⟩,⟨Z1041,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z1041,Z1041⟩,⟨Z1963,Z5534,Z1963,Z1963⟩,⟨(R u62 Z2790 62),(R (R Z6737 u4 4) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4107,(R Z7529 u28 28),(R u7 Z336 7)⟩,⟨Z1210,(R Z4897 u76 76),Z1210,Z1210⟩,⟨(R u110 Z2167 110),Z5649,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6809 u4 4) u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z631,Z4466,(R Z7761 u28 28),Z631⟩,⟨(R Z1605 u91 91),(R (R Z5055 u56 56) u120 120),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2441,(R Z5756 u107 107),Z2441,Z2441⟩,⟨Z3475,Z6892,Z3475,Z3475⟩⟩,⟨⟨Z798,Z4623,Z798,Z798⟩,⟨Z1797,(R Z5192 u84 84),Z1797,Z1797⟩,⟨Z2613,Z5834,Z2613,Z2613⟩,⟨Z3716,Z7038,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4002 u76 76),Z7267,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z4834 u76 76),Z1077,Z1077⟩,⟨(R u71 Z2010 71),Z5560,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2872 u120 120),(R (R (R Z6754 u4 4) u28 28) u68 68),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4160 u84 84),(R Z7592 u28 28),(R u1 Z398 1)⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),Z4927,(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩,⟨(R Z2289 u107 107),(R (R Z5684 u56 56) u120 120),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z6832 u4 4) u68 68),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4516,Z7820,(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R Z5117 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2485,Z5775,Z2485,Z2485⟩,⟨Z3545,Z6927,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z845 65),Z4658,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1850,Z5266,Z1850,Z1850⟩,⟨Z2649,(R (R Z5854 u56 56) u120 120),Z2649,Z2649⟩,⟨Z3760,Z7070,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z270,(R Z4027 u76 76),Z7335,Z270⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z4858 u76 76),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2052,(R Z5599 u107 107),Z2052,Z2052⟩,⟨(R u121 Z2961 121),(R (R Z6772 u4 4) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u26 Z452 26),Z4232,(R Z7633 u28 28),(R u26 Z452 26)⟩,⟨Z1484,(R (R Z4988 u56 56) u120 120),Z1484,Z1484⟩,⟨(R u110 Z2326 110),(R Z5708 u107 107),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3341,(R (R Z6850 u4 4) u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),Z4558,Z7852,(R u7 Z714 7)⟩,⟨Z1718,(R Z5149 u84 84),Z1718,Z1718⟩,⟨(R u121 Z2535 121),(R Z5795 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,Z6973,Z3593,Z3593⟩⟩,⟨⟨(R u26 Z884 26),Z4691,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1893,Z5286,Z1893,Z1893⟩,⟨Z2681,Z6031,Z2681,Z2681⟩,⟨Z3810,Z7113,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,Z7170,(R u65 Z25 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4734 u76 76),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1937,Z5509,Z1937,Z1937⟩,⟨Z2757,(R (R Z6722 u4 4) u68 68),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z322 71),Z4082,(R Z7451 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R Z4882 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z5628,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z6796 u4 4) u28 28) u68 68),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4422,(R Z7740 u28 28),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1581,(R (R Z5033 u56 56) u120 120),Z1581,Z1581⟩,⟨Z2403,Z5742,Z2403,Z2403⟩,⟨Z3447,(R (R Z6875 u4 4) u68 68),Z3447,Z3447⟩⟩,⟨⟨Z771,(R Z4596 u107 107),Z771,Z771⟩,⟨Z1761,(R Z5173 u84 84),Z1761,Z1761⟩,⟨(R Z2584 u58 58),Z5819,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3670,Z7006,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3966,(R Z7228 u28 28),(R u65 Z66 65)⟩,⟨Z1051,(R Z4776 u76 76),Z1051,Z1051⟩,⟨Z1977,Z5541,Z1977,Z1977⟩,⟨Z2836,(R (R Z6741 u4 4) u68 68),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4111 u56 56) u120 120),Z7541,(R u7 Z343 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z4902 u56 56) u76 76) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2177,(R (R Z5660 u56 56) u120 120),Z2177,Z2177⟩,⟨(R u62 Z3181 62),(R (R Z6813 u4 4) u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z646,(R Z4478 u107 107),(R (R Z7765 u28 28) u44 44),Z646⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5066 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2451,(R Z5760 u107 107),Z2451,Z2451⟩,⟨Z3505,(R Z6897 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R Z806 u76 76),Z4635,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1816 u107 107),Z5237,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2629,Z5838,Z2629,Z2629⟩,⟨Z3724,(R Z7043 u28 28),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4011 u76 76),(R Z7287 u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1086,(R Z4839 u76 76),Z1086,Z1086⟩,⟨(R u71 Z2018 71),(R (R Z5569 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2876 u120 120),(R (R Z6758 u4 4) u68 68),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4170 u84 84),(R Z7596 u28 28),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z4933,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5691,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R Z3263 u125 125),(R (R Z6837 u4 4) u68 68),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z683,Z4524,Z7825,Z683⟩,⟨(R u65 Z1689 65),(R Z5125 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u110 Z2493 110),Z5781,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3563,Z6933,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4664 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1858,Z5271,Z1858,Z1858⟩,⟨Z2662,(R (R Z5860 u56 56) u120 120),Z2662,Z2662⟩,⟨Z3776,Z7077,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z290,(R (R (R Z4039 u56 56) u76 76) u120 120),Z7347,Z290⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z4863 u76 76),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2061,Z5603,Z2061,Z2061⟩,⟨Z3018,(R (R Z6777 u4 4) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4243 u56 56) u120 120),(R Z7644 u28 28),(R u26 Z459 26)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z4999 u56 56) u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2336,Z5715,Z2336,Z2336⟩,⟨Z3376,(R (R Z6858 u4 4) u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z722 7),Z4564,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1729,Z1729⟩,⟨(R u121 Z2544 121),(R Z5800 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3613,(R Z6978 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4700 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1903,Z5290,Z1903,Z1903⟩,⟨Z2695,Z6111,Z2695,Z2695⟩,⟨Z3825,(R Z7131 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3877,Z7179,(R u65 Z29 65)⟩,⟨Z977,(R Z4744 u76 76),Z977,Z977⟩,⟨(R Z1949 u46 46),Z5514,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z6726 u4 4) u68 68),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4087 u107 107),(R Z7497 u44 44),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u107 107),Z5634,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3105,(R (R Z6801 u4 4) u68 68),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z4435 u107 107),(R Z7745 u28 28),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1589,(R (R Z5039 u56 56) u120 120),Z1589,Z1589⟩,⟨Z2407,Z5748,Z2407,Z2407⟩,⟨Z3454,(R (R Z6881 u4 4) u68 68),Z3454,Z3454⟩⟩,⟨⟨Z777,(R Z4608 u107 107),Z777,Z777⟩,⟨Z1765,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1765,Z1765⟩,⟨Z2590,Z5824,Z2590,Z2590⟩,⟨Z3689,Z7021,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3978 u76 76) u84 84),(R Z7250 u28 28),(R u65 Z70 65)⟩,⟨Z1058,(R Z4820 u76 76),Z1058,Z1058⟩,⟨(R u7 Z1987 7),(R (R Z5548 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2851,(R (R Z6745 u4 4) u68 68),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z364 71),(R Z4138 u84 84),Z7566,(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),(R Z4910 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z5670,Z2207,Z2207⟩,⟨(R Z3232 u64 64),(R (R Z6817 u4 4) u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z651,Z4490,(R Z7778 u44 44),Z651⟩,⟨Z1649,(R Z5072 u84 84),Z1649,Z1649⟩,⟨Z2463,Z5764,Z2463,Z2463⟩,⟨Z3519,Z6909,Z3519,Z3519⟩⟩,⟨⟨(R Z810 u76 76),Z4641,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1821,(R (R Z5255 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2640,Z5845,Z2640,Z2640⟩,⟨Z3738,Z7055,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4016 u76 76) u107 107),Z7298,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1097 u30 30),(R (R (R Z4846 u56 56) u76 76) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2023 71),Z5580,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),(R (R Z6762 u4 4) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7622,(R u65 Z428 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z4970 u107 107),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2310,Z5696,Z2310,Z2310⟩,⟨Z3323,(R (R (R Z6841 u4 4) u28 28) u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u110 Z691 110),Z4532,Z7831,(R u110 Z691 110)⟩,⟨(R u65 Z1698 65),(R Z5138 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z5785,Z2507,Z2507⟩,⟨Z3569,Z6940,Z3569,Z3569⟩⟩,⟨⟨Z864,Z4670,Z864,Z864⟩,⟨(R Z1867 u68 68),Z5275,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2666,(R (R Z5867 u56 56) u120 120),Z2666,Z2666⟩,⟨Z3783,Z7086,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z295,(R Z4046 u76 76),(R Z7359 u28 28),Z295⟩,⟨(R u7 Z1139 7),(R (R Z4868 u76 76) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2078,(R Z5608 u107 107),Z2078,Z2078⟩,⟨(R u57 (R u27 Z3022 27) 57),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4379,Z7687,(R (R Z489 u76 76) u90 90)⟩,⟨Z1553,(R Z5012 u107 107),Z1553,Z1553⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z5724 u107 107),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3385,(R (R Z6863 u4 4) u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z736 71),Z4575,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,(R (R Z5158 u84 84) u107 107),Z1744,Z1744⟩,⟨(R u121 Z2551 121),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3618,Z6986,Z3618,Z3618⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4711 u56 56) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1914,(R (R Z5295 u56 56) u120 120),Z1914,Z1914⟩,⟨(R (R Z2715 u84 84) u120 120),Z6359,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3837,Z7145,Z3837,Z3837⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30083 ok30083)
