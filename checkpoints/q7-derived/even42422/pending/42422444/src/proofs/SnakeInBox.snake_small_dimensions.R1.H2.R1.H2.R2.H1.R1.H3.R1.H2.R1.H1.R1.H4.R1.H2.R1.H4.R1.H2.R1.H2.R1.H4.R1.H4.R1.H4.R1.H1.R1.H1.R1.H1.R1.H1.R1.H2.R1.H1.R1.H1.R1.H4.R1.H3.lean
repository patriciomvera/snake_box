import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s34690 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060401163) (lf 7453250294686092181516) (lf 90117)) (node (lf 14966579351) (lf 136349643374616) (lf 14966579351) (lf 14966579351)) (node (lf 13356277897) (lf 125357211877440) (lf 13356277897) (lf 13356277897)) (node (lf 909361) (lf 1103463281693196296) (lf 909361) (lf 909361))) (node (node (lf 684626317392527492) (lf 12885426187) (lf 972878684648833046) (lf 684626317392527492)) (node (lf 1342104577880973322) (lf 105563585773596) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 6375989319) (lf 1116994970222805046) (lf 6375989319) (lf 6375989319)) (node (lf 2056381) (lf 1130512368188047382) (lf 2056381) (lf 2056381))) (node (node (lf 1712273) (lf 105562176487478) (lf 999903583229689918) (lf 1712273)) (node (lf 102266595197074) (lf 128658162548764) (lf 102266595197074) (lf 102266595197074)) (node (lf 136354476007576) (lf 981886979388637242) (lf 136354476007576) (lf 136354476007576)) (node (lf 3227927) (lf 138000118693930) (lf 3227927) (lf 3227927))) (node (node (lf 101715094462601) (lf 119855827861588) (lf 101715094462601) (lf 101715094462601)) (node (lf 1144019871287689374) (lf 1671254) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15101321433) (lf 15705342156) (lf 15101321433) (lf 15101321433)) (node (lf 3260743) (lf 1130525566220091472) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204359) (lf 112160387719192) (lf 7453376395475658784780) (lf 1204359)) (node (lf 15101075609) (lf 1143997876691959832) (lf 15101075609) (lf 15101075609)) (node (lf 15638143113) (lf 15302230102) (lf 15638143113) (lf 15638143113)) (node (lf 2007219) (lf 1103489669972656136) (lf 2007219) (lf 2007219))) (node (node (lf 112710479126669) (lf 15436177510) (lf 8560262112390119358490) (lf 112710479126669)) (node (lf 97318390292621) (lf 981879287236476956) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206733) (lf 15302492214) (lf 15101206733) (lf 15101206733)) (node (lf 1153061709118619870) (lf 1103473179177041956) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1220629) (lf 126452897726518) (lf 972891881070067792) (lf 1220629)) (node (lf 136352328261784) (lf 16644407416) (lf 136352328261784) (lf 136352328261784)) (node (lf 9224371956933029675162) (lf 1117021362931564602) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522845) (lf 134702926594110) (lf 3522845) (lf 3522845))) (node (node (lf 87421711769747) (lf 123154631229526) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953559225) (lf 15033172054) (lf 12953559225) (lf 12953559225)) (node (lf 15772475619) (lf 125359358738516) (lf 15772475619) (lf 15772475619)) (node (lf 3359063) (lf 8191029983444245594120) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483134469) (lf 10470121500) (lf 7969669061156398088212) (lf 2483134469)) (node (lf 11476967587) (lf 125358017019928) (lf 11476967587) (lf 11476967587)) (node (lf 129207314784459) (lf 125356808290356) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121147479) (lf 1130494775330652172) (lf 8121147479) (lf 8121147479))) (node (node (lf 647215) (lf 11543412747) (lf 1044936279760633894) (lf 647215)) (node (lf 7449485359) (lf 125354794991644) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522515988) (lf 125358956036150) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3252619) (lf 1103509463061299236) (lf 3252619) (lf 3252619))) (node (node (lf 702645114753925252) (lf 125356808290315) (lf 909835983762571334) (lf 702645114753925252)) (node (lf 9224227824150619963546) (lf 12885426230) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690001999) (lf 1053962172457762880) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309873) (lf 1130512370872401982) (lf 3309873) (lf 3309873))) (node (node (lf 15944730714125) (lf 1117015860944044043) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 139653010145376) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 1035951066443415638) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375457) (lf 6124985642184786214924) (lf 3375457) (lf 3375457)))) (node (node (node (lf 73735) (lf 981870486713761803) (lf 101165002768404) (lf 73735)) (node (lf 125355869642884) (lf 128653061701656) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912724033677) (lf 15301525556) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303956300009) (lf 134702523645972) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7600842271574581133446) (lf 9060384820) (lf 936849889374634032) (lf 7600842271574581133446)) (node (lf 4362477585) (lf 125358017052700) (lf 4362477585) (lf 4362477585)) (node (lf 66526426882133) (lf 918839889582620730) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 1103509463195516966) (lf 3195149) (lf 3195149))) (node (node (lf 83573018345606) (lf 125357210992651) (lf 83573018345606) (lf 83573018345606)) (node (lf 69823350956087) (lf 123157785346106) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699612319) (lf 15302492244) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244351) (lf 1130517868967493702) (lf 3244351) (lf 3244351))) (node (node (lf 8117414155484147122316) (lf 8043483061248158040088) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026932878448541828) (lf 102266124582966) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 197920146923622) (lf 1053968771272458330) (lf 197920146923622) (lf 197920146923622)) (node (lf 3449251) (lf 675616917301673996) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 702645114081869848) (lf 792710507613519884) (lf 155659)) (node (lf 15100797085) (lf 94568201224216) (lf 15100797085) (lf 15100797085)) (node (lf 15638143175) (lf 123158993928288) (lf 15638143175) (lf 15638143175)) (node (lf 860241) (lf 1103466580228128776) (lf 860241) (lf 860241))) (node (node (lf 352267) (lf 1138772) (lf 7305766419586253045782) (lf 352267)) (node (lf 102815948431523) (lf 119857237147676) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 105558888153142) (lf 14027448519) (lf 14027448519)) (node (lf 2007261) (lf 1103509462121775126) (lf 2007261) (lf 2007261))) (node (node (lf 1812111379) (lf 9060384822) (lf 909834889216999492) (lf 1812111379)) (node (lf 169328347742228) (lf 1409076) (lf 169328347742228) (lf 169328347742228)) (node (lf 1558297154224275482) (lf 125356808519738) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408153) (lf 1103489672657010736) (lf 3408153) (lf 3408153))) (node (node (lf 101715094446217) (lf 15301509131) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581121) (lf 1917132) (lf 1581121) (lf 1581121)) (node (lf 15101305041) (lf 136355146989688) (lf 15101305041) (lf 15101305041)) (node (lf 3195211) (lf 1130525566756962392) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335435) (lf 83571944112152) (lf 8191264172823892541452) (lf 1335435)) (node (lf 1008911880251736216) (lf 125354526556184) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1044953874094915720) (lf 136354744074360) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 2023603) (lf 1130514566271811592) (lf 2023603) (lf 2023603))) (node (node (lf 112711552835717) (lf 16643981323) (lf 972878685588357156) (lf 112711552835717)) (node (lf 97318390243469) (lf 112160655441948) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322190992) (lf 139651667968054) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1148555360443547838) (lf 1103478676735262756) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 46731190542357) (lf 139647037456438) (lf 999917876880851032) (lf 46731190542357)) (node (lf 1414164371814629418) (lf 12885426228) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305051) (lf 125358017347648) (lf 15101305051) (lf 15101305051)) (node (lf 3162407) (lf 138001998348358) (lf 3162407) (lf 3162407))) (node (node (lf 120407060603027) (lf 136348502523990) (lf 120407060603027) (lf 120407060603027)) (node (lf 17248559281) (lf 16643981398) (lf 17248559281) (lf 17248559281)) (node (lf 15772442787) (lf 15705342036) (lf 15772442787) (lf 15772442787)) (node (lf 3277145) (lf 936849886690279432) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630814725) (lf 85765396856843) (lf 7969741118750436147220) (lf 4630814725)) (node (lf 12013854883) (lf 1144026465739718680) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 1144019866924613684) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523800631) (lf 134702523580428) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302673) (lf 119858310889483) (lf 8560262118987189125158) (lf 1302673)) (node (lf 4228243495) (lf 918836589034422300) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 1035951066443415606) (lf 52232775721031) (lf 52232775721031)) (node (lf 3350935) (lf 1130496976098770982) (lf 3350935) (lf 3350935))) (node (node (lf 85772108734596) (lf 128655343837242) (lf 8560289163674697580624) (lf 85772108734596)) (node (lf 12685107373) (lf 14630469686) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701855) (lf 9371954901322555981888) (lf 69825498701855) (lf 69825498701855)) (node (lf 3506485) (lf 1130525565012131902) (lf 3506485) (lf 3506485))) (node (node (lf 156132597465100) (lf 15705341963) (lf 156132597465100) (lf 156132597465100)) (node (lf 15235375299) (lf 17047519358) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 15705342038) (lf 128108608643239) (lf 128108608643239)) (node (lf 3514795) (lf 7010429357724455305228) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122439) (lf 1144000076319801372) (lf 8560226080294565445652) (lf 1122439)) (node (lf 10847144907794593103878) (lf 9371927857734559154200) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 936861435992506508) (lf 1117015860944044084) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136904835801273) (lf 1130522263658627092) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5435957261) (lf 5771788299) (lf 7969849220534656024624) (lf 5435957261)) (node (lf 864788446912544912) (lf 125354795237404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882073) (lf 8265006138411358617658) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162383) (lf 1103478677137915946) (lf 3162383) (lf 3162383))) (node (node (lf 13745439023113) (lf 13690896395) (lf 13745439023113) (lf 13745439023113)) (node (lf 96111964126363120197550110) (lf 136351925076026) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9371954918371161129118) (lf 139651667968084) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3408193) (lf 1103509465343000646) (lf 3408193) (lf 3408193))) (node (node (lf 6375596059) (lf 9150287705672744402968) (lf 6375596059) (lf 6375596059)) (node (lf 12027664488512300269574) (lf 11543429174) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016101) (lf 9372063002007264231514) (lf 16712016101) (lf 16712016101)) (node (lf 3219847) (lf 7453178237092054122508) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548883) (lf 83571943833624) (lf 936849886958714892) (lf 548883)) (node (lf 10537345169) (lf 1144008873553674264) (lf 10537345169) (lf 10537345169)) (node (lf 15638077637) (lf 11543429204) (lf 15638077637) (lf 15638077637)) (node (lf 974931) (lf 1130494775062216712) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 15033491552) (lf 8191327228716233981974) (lf 1400971)) (node (lf 129205167055019) (lf 15704752156) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972615) (lf 1035933474257109046) (lf 14966972615) (lf 14966972615)) (node (lf 2089087) (lf 134702523695130) (lf 2089087) (lf 2089087))) (node (node (lf 12013707411) (lf 5771804683) (lf 936857586492899398) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 1671340) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610379350219) (lf 1026940574290886714) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195163) (lf 1130514568956166192) (lf 3195163) (lf 3195163))) (node (node (lf 7969822186296669536392) (lf 136348770959444) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 175926223028272) (lf 14630469716) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397716005191888) (lf 15704178772) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211601) (lf 138003608354910) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597603) (lf 981868290979348504) (lf 999876090472939532) (lf 1597603)) (node (lf 1335331) (lf 8043618169236979400728) (lf 1335331) (lf 1335331)) (node (lf 12175256455500754599946) (lf 13690650676) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859763) (lf 1130522262853320712) (lf 1859763) (lf 1859763))) (node (node (lf 7527046280383705464964) (lf 17046790270) (lf 828759099599880230) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 1035913683047710748) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 15704162358) (lf 6107619411) (lf 6107619411)) (node (lf 17249018081) (lf 1130507971080994852) (lf 17249018081) (lf 17249018081))) (node (node (lf 46732801187861) (lf 102260219002891) (lf 122058139615326) (lf 46732801187861)) (node (lf 11584834533905444192282) (lf 14630469684) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101304989) (lf 125357211156544) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 134704671424600) (lf 3309863) (lf 3309863))) (node (node (lf 120409073901723) (lf 139647305891926) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033730115) (lf 126458467762266) (lf 5033730115) (lf 5033730115)) (node (lf 1099005867797004452) (lf 139653681234004) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3490139) (lf 7969849198544423469064) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221568645) (lf 837755296490422283) (lf 8560081965106489327636) (lf 13221568645)) (node (lf 8338730055520019054755) (lf 125354526801944) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058123378647646346) (lf 5772050484) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 17114800375) (lf 1130517865075179532) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433739) (lf 9060139060) (lf 999900283755282474) (lf 1433739)) (node (lf 11879702695) (lf 9371783744745506291740) (lf 11879702695) (lf 11879702695)) (node (lf 47834326425623) (lf 15705342006) (lf 47834326425623) (lf 47834326425623)) (node (lf 3383707) (lf 138001058676774) (lf 3383707) (lf 3383707))) (node (node (lf 47832446984211) (lf 112163071459339) (lf 47832446984211) (lf 47832446984211)) (node (lf 12684992669) (lf 1916982) (lf 12684992669) (lf 12684992669)) (node (lf 105784551419033653416149022) (lf 1053968769527627840) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424567) (lf 1103496271069052996) (lf 3424567) (lf 3424567))) (node (node (lf 14832345243) (lf 139653278580747) (lf 14832345243) (lf 14832345243)) (node (lf 1459212463387459588) (lf 16644915320) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1108013067185963206) (lf 1144050653250650198) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3309935) (lf 7674512144379207122956) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1122313) (lf 425995) (lf 828753600967917590) (lf 1122313)) (node (lf 95668720124038) (lf 128658162515992) (lf 95668720124038) (lf 95668720124038)) (node (lf 1695823) (lf 112162668757046) (lf 1695823) (lf 1695823)) (node (lf 9187586568371679461560) (lf 1130488178931875862) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 9731940489) (lf 15301246987) (lf 909823889134665776) (lf 9731940489)) (node (lf 105564995944592) (lf 1144000075715477532) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526963769369) (lf 9150449853951027707962) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293455) (lf 1130511270018580522) (lf 3293455) (lf 3293455))) (node (node (lf 1261056275853262868) (lf 123158993305611) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115691405471) (lf 12885606464) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690018385) (lf 15705145430) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 1103496271471706186) (lf 3547567) (lf 3547567))) (node (node (lf 1302683) (lf 102264782405656) (lf 1302683) (lf 1302683)) (node (lf 98531217821735768159698950) (lf 139649520484406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 137454725906602) (lf 1053968771675111520) (lf 137454725906602) (lf 137454725906602)) (node (lf 3408255) (lf 828753600296828940) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1138821) (lf 837753102634795032) (lf 101164465897484) (lf 1138821)) (node (lf 15100780689) (lf 125354526539800) (lf 15100780689) (lf 15100780689)) (node (lf 15637979273) (lf 15704883284) (lf 15637979273) (lf 15637979273)) (node (lf 2023669) (lf 134702523547656) (lf 2023669) (lf 2023669))) (node (node (lf 9887580933094851559428) (lf 1867787) (lf 882806692369694746) (lf 9887580933094851559428)) (node (lf 8633913991695816810634) (lf 94568469413916) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1513262256791076880) (lf 13690896438) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1720444884563509310) (lf 1130525562596212762) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161207443) (lf 119856096297014) (lf 108864000081990) (lf 14161207443)) (node (lf 12886417560) (lf 15033794656) (lf 12886417560) (lf 12886417560)) (node (lf 122610245066907) (lf 9371954898024021098554) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375389) (lf 1130525564072607792) (lf 3375389) (lf 3375389))) (node (node (lf 85231410240267290920763402) (lf 119852807929867) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389105) (lf 1917012) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 125358956036180) (lf 15504023779) (lf 15504023779)) (node (lf 3391829) (lf 7010429355525432049672) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409359877) (lf 1116976279532273688) (lf 6272568606372032331796) (lf 1409359877)) (node (lf 3422871587) (lf 1026926278357811224) (lf 3422871587) (lf 3422871587)) (node (lf 120410416455883) (lf 15301263412) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007269) (lf 1130531058946473992) (lf 2007269) (lf 2007269))) (node (node (lf 253969) (lf 11543863350) (lf 909828290939273254) (lf 253969)) (node (lf 1433647) (lf 837755296490635292) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 15301525558) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 1130514568150859812) (lf 3162371) (lf 3162371))) (node (node (lf 83418980840614172431630340) (lf 981886982408585274) (lf 8560226103384309628990) (lf 83418980840614172431630340)) (node (lf 105015911211163) (lf 1916980) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 125357211172928) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244331) (lf 16845832302) (lf 3244331) (lf 3244331))) (node (node (lf 8043618172539944263818) (lf 1144034161180262490) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5570650179) (lf 15302656096) (lf 5570650179) (lf 5570650179)) (node (lf 1892455) (lf 128657490919510) (lf 1892455) (lf 1892455)) (node (lf 3244383) (lf 8560262102494514708488) (lf 3244383) (lf 3244383)))) (node (node (node (lf 11074183301) (lf 85767544340491) (lf 936849887495585812) (lf 11074183301)) (node (lf 125905692565637) (lf 1143997876692221976) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082829) (lf 15704162356) (lf 114912724082829) (lf 114912724082829)) (node (lf 1693419988264484952) (lf 1130485979774369812) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1695879) (lf 102258474123275) (lf 855785096081817648) (lf 1695879)) (node (lf 12819226791) (lf 112160655704092) (lf 12819226791) (lf 12819226791)) (node (lf 103367511405016791359471638) (lf 1144040757645852726) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260681) (lf 1130514568285077542) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279781031942) (lf 105558888153099) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244527) (lf 13691732026) (lf 35738356244527) (lf 35738356244527)) (node (lf 140202833862875) (lf 9372062987713613070400) (lf 140202833862875) (lf 140202833862875)) (node (lf 3440955) (lf 134703328641092) (lf 3440955) (lf 3440955))) (node (node (lf 12684861589) (lf 85772107743256) (lf 12684861589) (lf 12684861589)) (node (lf 15369609413) (lf 11543429172) (lf 15369609413) (lf 15369609413)) (node (lf 1108013067185733798) (lf 1035953273251348570) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3252619) (lf 666609718046916620) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188963496369373188) (lf 1138742) (lf 792716005171658774) (lf 1188963496369373188)) (node (lf 1035923583015338118) (lf 11544002588) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449747535) (lf 1008908577555300406) (lf 7449747535) (lf 7449747535)) (node (lf 2056411) (lf 134702523662358) (lf 2056411) (lf 2056411))) (node (node (lf 1187977) (lf 139646432870411) (lf 882809992917844030) (lf 1187977)) (node (lf 3557187619) (lf 1116978477548617756) (lf 3557187619) (lf 3557187619)) (node (lf 16711950553) (lf 125358017298490) (lf 16711950553) (lf 16711950553)) (node (lf 3227925) (lf 1130517867088445482) (lf 3227925) (lf 3227925))) (node (node (lf 101715094462613) (lf 139651667968011) (lf 101715094462613) (lf 101715094462613)) (node (lf 140200551866543) (lf 126456722931776) (lf 140200551866543) (lf 140200551866543)) (node (lf 1585320401457315920) (lf 125359359623264) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3342661) (lf 1103509465611436106) (lf 3342661) (lf 3342661))) (node (node (lf 10671579287) (lf 119856968712216) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 125356809224250) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523735087) (lf 1117021365884354662) (lf 8523735087) (lf 8523735087)) (node (lf 83571943604235) (lf 8560036924712169029644) (lf 83571943604235) (lf 83571943604235)))))) (node (node (node (node (node (lf 155653) (lf 136348502523915) (lf 8191120057635816423436) (lf 155653)) (node (lf 14966841503) (lf 94568200962072) (lf 14966841503) (lf 14966841503)) (node (lf 14564335815) (lf 13691617364) (lf 14564335815) (lf 14564335815)) (node (lf 7449944145) (lf 1130484879457419272) (lf 7449944145) (lf 7449944145))) (node (node (lf 1138699) (lf 12886040640) (lf 999900282413105174) (lf 1138699)) (node (lf 10994520702000933650442) (lf 13691486236) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731143) (lf 1144016568389681206) (lf 7449731143) (lf 7449731143)) (node (lf 2105589) (lf 1130514567211335702) (lf 2105589) (lf 2105589))) (node (node (lf 14027202705) (lf 105557411676171) (lf 1044939579503476798) (lf 14027202705)) (node (lf 169328347856932) (lf 1144039660147687452) (lf 169328347856932) (lf 169328347856932)) (node (lf 1794139) (lf 125356808503354) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 134702523875376) (lf 3277079) (lf 3277079))) (node (node (lf 10268876937) (lf 119852807913483) (lf 10268876937) (lf 10268876937)) (node (lf 9371810785588751483038) (lf 14631403610) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101321425) (lf 136354744336504) (lf 15101321425) (lf 15101321425)) (node (lf 3293511) (lf 1103509466014089296) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335431) (lf 83571944095768) (lf 8191246158425383026700) (lf 1335431)) (node (lf 15101075601) (lf 864774695634255896) (lf 15101075601) (lf 15101075601)) (node (lf 1044953874766020804) (lf 139649520484438) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 2056439) (lf 1130511267736879112) (lf 2056439) (lf 2056439))) (node (node (lf 112711552868493) (lf 1916939) (lf 828753601907441700) (lf 112711552868493)) (node (lf 103915460059301) (lf 128654404452380) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027432081) (lf 126457528238134) (lf 14027432081) (lf 14027432081)) (node (lf 1153061709118619838) (lf 1130494776941264932) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 46730922074131) (lf 15704580150) (lf 999913478834339920) (lf 46730922074131)) (node (lf 136352328261784) (lf 17047060606) (lf 136352328261784) (lf 136352328261784)) (node (lf 9224371956933029609626) (lf 1144042960695836730) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178789) (lf 138001461477438) (lf 3178789) (lf 3178789))) (node (node (lf 102815008792731) (lf 126452897726550) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953559217) (lf 1867862) (lf 12953559217) (lf 12953559217)) (node (lf 15504007363) (lf 128657893621844) (lf 15504007363) (lf 15504007363)) (node (lf 3424599) (lf 828753600028393480) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630618117) (lf 94568469200907) (lf 8191029990041315360788) (lf 4630618117)) (node (lf 12013838499) (lf 1035940074682630168) (lf 12013838499) (lf 12013838499)) (node (lf 120410416439491) (lf 105558888153140) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121147447) (lf 1130496974353940492) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 11543863380) (lf 101166210727974) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 1116978477548355612) (lf 3154468903) (lf 3154468903)) (node (lf 1531270608053633044) (lf 1035947767908483126) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260675) (lf 134701181157412) (lf 3260675) (lf 3260675))) (node (node (lf 85772108734610) (lf 1035930177937129530) (lf 8191327255104513048646) (lf 85772108734610)) (node (lf 9224218816401005428890) (lf 1671222) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701911) (lf 9371927879724791709760) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375413) (lf 1130514569895690302) (lf 3375413) (lf 3375413))) (node (node (lf 156132597514260) (lf 1117015862219309152) (lf 156132597514260) (lf 156132597514260)) (node (lf 15235326147) (lf 15436906598) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 128657893621846) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408225) (lf 6272559594774731063308) (lf 3408225) (lf 3408225)))) (node (node (node (lf 188423) (lf 1008892084880637963) (lf 7969849205141493235732) (lf 188423)) (node (lf 1368103) (lf 1116976278525362200) (lf 1368103) (lf 1368103)) (node (lf 121510062301325) (lf 126450683002932) (lf 121510062301325) (lf 121510062301325)) (node (lf 136905775456441) (lf 138001058529300) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187857) (lf 5637570571) (lf 972878686393663536) (lf 1187857)) (node (lf 1369129474381430800) (lf 85767679016988) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 48934106603545) (lf 864793388674187322) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244301) (lf 1130531060959739942) (lf 3244301) (lf 3244301))) (node (node (lf 86871620378758) (lf 128655745875979) (lf 86871620378758) (lf 86871620378758)) (node (lf 69823350956063) (lf 15302344762) (lf 69823350956063) (lf 69823350956063)) (node (lf 1144037465621479630) (lf 126457528238164) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3277119) (lf 1103500669249847366) (lf 3277119) (lf 3277119))) (node (node (lf 1302559) (lf 1026906487148216344) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 105564659515446) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 9371981937213971415130) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506553) (lf 6272586616372495335436) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286731) (lf 10201653272) (lf 855785093665898508) (lf 286731)) (node (lf 12953313433) (lf 94568201240600) (lf 12953313433) (lf 12953313433)) (node (lf 14564253833) (lf 15302492332) (lf 14564253833) (lf 14564253833)) (node (lf 860209) (lf 1130488177992351752) (lf 860209) (lf 860209))) (node (node (lf 614411) (lf 1106006) (lf 7969849206241004863510) (lf 614411)) (node (lf 129204227498147) (lf 123155772080156) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966989007) (lf 981890277923356726) (lf 14966989007) (lf 14966989007)) (node (lf 2007229) (lf 137998776516630) (lf 2007229) (lf 2007229))) (node (node (lf 1812127763) (lf 5637586955) (lf 936856486981271620) (lf 1812127763)) (node (lf 30239992635415) (lf 1409078) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224209946) (lf 128655343403066) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3490073) (lf 1103490772168654896) (lf 3490073) (lf 3490073))) (node (node (lf 12416393353) (lf 126452897726548) (lf 12416393353) (lf 12416393353)) (node (lf 175926223028272) (lf 16644669560) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101272273) (lf 119852807929940) (lf 15101272273) (lf 15101272273)) (node (lf 3244363) (lf 1103509466550960216) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597579) (lf 83572212547608) (lf 8560199054298754662412) (lf 1597579)) (node (lf 1008911880251736208) (lf 128653061439512) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1044953874766020744) (lf 128658296897638) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 2056419) (lf 1103496267042521096) (lf 2056419) (lf 2056419))) (node (node (lf 112711552966797) (lf 16644137080) (lf 999900283352629284) (lf 112711552966797)) (node (lf 103915728511117) (lf 85767678754844) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 5772050486) (lf 1728595) (lf 1728595)) (node (lf 17249067257) (lf 1130500274499485732) (lf 17249067257) (lf 17249067257))) (node (node (lf 29138736029701) (lf 864793387331960843) (lf 1044953873154637912) (lf 29138736029701)) (node (lf 1414164371814629402) (lf 1671220) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853197) (lf 1035940077366984768) (lf 14832853197) (lf 14832853197)) (node (lf 3211559) (lf 138002266783818) (lf 3211559) (lf 3211559))) (node (node (lf 120409073885339) (lf 136348770959446) (lf 120409073885339) (lf 120409073885339)) (node (lf 9445602264933595545776) (lf 17046683734) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 125909316706469) (lf 136354743648340) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359067) (lf 972878683709308936) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9463472261) (lf 85771235524636) (lf 828755799856988180) (lf 9463472261)) (node (lf 15235080355) (lf 83568655761432) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 13690896436) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986798679) (lf 1130507969470382092) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433745) (lf 123156845821963) (lf 828759099868315690) (lf 1433745)) (node (lf 7449468967) (lf 837755298235498524) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 1117015860944044086) (lf 52232775720983) (lf 52232775720983)) (node (lf 3449251) (lf 1103478676869480486) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 1144016568994218042) (lf 1044949470142070864) (lf 1237015)) (node (lf 12685107357) (lf 15033172022) (lf 12685107357) (lf 12685107357)) (node (lf 69825364451415) (lf 1035953271506518080) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522869) (lf 1103509464806129726) (lf 3522869) (lf 3522869))) (node (node (lf 10537361557) (lf 136354743771256) (lf 10537361557) (lf 10537361557)) (node (lf 1613893) (lf 15705358438) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 136354743648342) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539297) (lf 7231790286609372577804) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1237127) (lf 1144000075715018763) (lf 8191327227616722354196) (lf 1237127)) (node (lf 10847144912192639614982) (lf 9150593950447406153752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 990906280989769868) (lf 15705342004) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9445854497302812360920) (lf 1103509461987557396) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3288473609) (lf 9328836660) (lf 8560145030894435418160) (lf 3288473609)) (node (lf 105564995961004) (lf 1035913683047972892) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526963769429) (lf 1026926280639512634) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 1130500274902138922) (lf 3211535) (lf 3211535))) (node (node (lf 48929945346069) (lf 13691347028) (lf 48929945346069) (lf 48929945346069)) (node (lf 96114251527134608856825886) (lf 139650460008506) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1144037465621381278) (lf 123158993305686) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3440961) (lf 1130531063107223622) (lf 3440961) (lf 3440961))) (node (node (lf 4228112407) (lf 9371648634557661675544) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106338197510) (lf 119858310889526) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136355080093924) (lf 1035953273654001760) (lf 136355080093924) (lf 136355080093924)) (node (lf 3416479) (lf 8191048000041778364428) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548899) (lf 83572212269080) (lf 972878683977744396) (lf 548899)) (node (lf 12953297049) (lf 83566508015640) (lf 12953297049) (lf 12953297049)) (node (lf 14027366537) (lf 119858310889556) (lf 14027366537) (lf 14027366537)) (node (lf 974899) (lf 1130496974085505032) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 15033171979) (lf 972859990266806294) (lf 1663115)) (node (lf 129205167022243) (lf 136349911810076) (lf 129205167022243) (lf 129205167022243)) (node (lf 999913480378728646) (lf 128655745876022) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 69826438225983) (lf 1130507970409906202) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161191059) (lf 9328836662) (lf 972886383511928902) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 1409108) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610379350171) (lf 1053962172055109690) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244315) (lf 1103496269726875696) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 139647037456468) (lf 1269787) (lf 1269787)) (node (lf 21475369008) (lf 15033172052) (lf 21475369008) (lf 21475369008)) (node (lf 1859683) (lf 136347495612500) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 134705744560232) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7158066364012550996100) (lf 1008889885857349643) (lf 1044912086746726412) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 1026922979822878744) (lf 2617548835) (lf 2617548835)) (node (lf 1486230763019452426) (lf 5637586996) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1728691) (lf 1103503963624030216) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980976582794) (lf 11543150603) (lf 855785095410728998) (lf 7527046286980976582794)) (node (lf 846773498580123788) (lf 128653329858588) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6107586627) (lf 136347495596086) (lf 6107586627) (lf 6107586627)) (node (lf 17249018049) (lf 1103489671851704356) (lf 17249018049) (lf 17249018049))) (node (node (lf 46732801122309) (lf 102263910203450) (lf 127555697754216) (lf 46732801122309)) (node (lf 105016045559979) (lf 15033172020) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832738461) (lf 128655746039872) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 138003608961118) (lf 3326247) (lf 3326247))) (node (node (lf 120409073868947) (lf 1008926169741606923) (lf 120409073868947) (lf 120409073868947)) (node (lf 6644342851) (lf 15705260122) (lf 6644342851) (lf 6644342851)) (node (lf 9003056068993060733092) (lf 1008926169741606998) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3539291) (lf 7674737322161552801800) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000375941) (lf 864776894657298443) (lf 855785094202769428) (lf 10000375941)) (node (lf 1351717) (lf 1035911484024717336) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 119852807913524) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130791) (lf 1130525561656688652) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 3624304651) (lf 1044936280029069354) (lf 1695883)) (node (lf 12819243183) (lf 8043645193033766928412) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 136354743648310) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 1130507971215212582) (lf 3178761) (lf 3178761))) (node (node (lf 47832447049751) (lf 105562176651328) (lf 47832447049751) (lf 47832447049751)) (node (lf 864795044787617948) (lf 16643981366) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 105785658228184424664121374) (lf 9371981922920320254016) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522871) (lf 1103500669115629636) (lf 3522871) (lf 3522871))) (node (node (lf 86322065875085) (lf 1144040758250029158) (lf 86322065875085) (lf 86322065875085)) (node (lf 178126521409540) (lf 17047568510) (lf 178126521409540) (lf 178126521409540)) (node (lf 1108013067185963174) (lf 1026943874973302874) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3359091) (lf 7969660049559096819724) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9739988966106397196292) (lf 1138740) (lf 7969741119849947774998) (lf 9739988966106397196292)) (node (lf 1035923583015338118) (lf 1117018062114979864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 102260219002934) (lf 5436465227) (lf 5436465227)) (node (lf 9445854496202495295672) (lf 1130494776001740822) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1187981) (lf 15301959732) (lf 8191327243009885143088) (lf 1187981)) (node (lf 1466419) (lf 981870486714236956) (lf 1466419) (lf 1466419)) (node (lf 12691792317210438565912) (lf 9371810782835944980538) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3326223) (lf 1103490771766001706) (lf 3326223) (lf 3326223))) (node (node (lf 1261056275853246472) (lf 15302492167) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 140200686117051) (lf 119859653066816) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457315920) (lf 139651667968086) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178821) (lf 1130517869235929162) (lf 3178821) (lf 3178821))) (node (node (lf 1302679) (lf 13691453464) (lf 1302679) (lf 1302679)) (node (lf 13893165251) (lf 112162669690938) (lf 13893165251) (lf 13893165251)) (node (lf 137454725709994) (lf 9371981940512506298464) (lf 137454725709994) (lf 137454725709994)) (node (lf 3441023) (lf 7305658327697637818380) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204357) (lf 837753097467133963) (lf 7305766414088694906892) (lf 1204357)) (node (lf 15101075613) (lf 1035911484024455192) (lf 15101075613) (lf 15101075613)) (node (lf 15638143185) (lf 139649520484436) (lf 15638143185) (lf 15638143185)) (node (lf 2056437) (lf 138001058430984) (lf 2056437) (lf 2056437))) (node (node (lf 1206973497100812292) (lf 1867915) (lf 936849887898239002) (lf 1206973497100812292)) (node (lf 8633913990596238000266) (lf 864785696924631068) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448525) (lf 13690912822) (lf 14027448525) (lf 14027448525)) (node (lf 141304358953151) (lf 1103509462390210586) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12013756563) (lf 123151745204235) (lf 972888582535184458) (lf 12013756563)) (node (lf 16644571321) (lf 1867948) (lf 16644571321) (lf 16644571321)) (node (lf 122610245001371) (lf 1144039662160953402) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 1103509463866605616) (lf 3391773) (lf 3391773))) (node (node (lf 85232590831888008332066826) (lf 119856096297046) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575609) (lf 16643981396) (lf 12953575609) (lf 12953575609)) (node (lf 15772459235) (lf 1035947767908483156) (lf 15772459235) (lf 15772459235)) (node (lf 3424597) (lf 828744803935240200) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483101701) (lf 1143997877296545816) (lf 828744804740546580) (lf 2483101701)) (node (lf 6644097059) (lf 9371810764144247308312) (lf 6644097059) (lf 6644097059)) (node (lf 129206509478091) (lf 136347495350324) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023543) (lf 134699302109192) (lf 2023543) (lf 2023543))) (node (node (lf 385041) (lf 102266124582923) (lf 936849888703545382) (lf 385041)) (node (lf 3288719403) (lf 864776894657511452) (lf 3288719403) (lf 3288719403)) (node (lf 119860928987282) (lf 136347495612470) (lf 119860928987282) (lf 119860928987282)) (node (lf 3187075) (lf 1103496268921569316) (lf 3187075) (lf 3187075))) (node (node (lf 86321931657363) (lf 981886979388424203) (lf 8191327250706466537534) (lf 86321931657363)) (node (lf 102816351084699) (lf 16643981364) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034767) (lf 128655746056256) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309867) (lf 1103489673596534846) (lf 3309867) (lf 3309867))) (node (node (lf 8043618171440365453450) (lf 1144034160575987723) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6644392003) (lf 126458870415456) (lf 6644392003) (lf 6644392003)) (node (lf 57731273482311) (lf 1117012562409111638) (lf 57731273482311) (lf 57731273482311)) (node (lf 3277151) (lf 5534689831825006821388) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221666949) (lf 85771235786780) (lf 972878684514615316) (lf 13221666949)) (node (lf 94569074278532) (lf 1008889885857857560) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793849541) (lf 136347495596084) (lf 121509793849541) (lf 121509793849541)) (node (lf 206716307161192) (lf 1130494775867523092) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1433759) (lf 105562176487476) (lf 882806693846089776) (lf 1433759)) (node (lf 855780697969082534) (lf 112160655720476) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 103367511432038389123694614) (lf 136355146301494) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293449) (lf 1103496269055787046) (lf 3293449) (lf 3293449))) (node (node (lf 87421443301523) (lf 981890277923356683) (lf 87421443301523) (lf 87421443301523)) (node (lf 69823350956091) (lf 12482936890) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862863) (lf 13690912852) (lf 140202833862863) (lf 140202833862863)) (node (lf 3506491) (lf 138001863524420) (lf 3506491) (lf 3506491))) (node (node (lf 14832345237) (lf 774704908015468568) (lf 14832345237) (lf 14832345237)) (node (lf 13758931077) (lf 119858310889524) (lf 13758931077) (lf 13758931077)) (node (lf 1108012517094375590) (lf 128658163056730) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375481) (lf 5682272791614206427148) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1188963496839159814) (lf 12482723851) (lf 855785094336987158) (lf 1188963496839159814)) (node (lf 1400875) (lf 10469408796) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 125356808290358) (lf 5302214727) (lf 5302214727)) (node (lf 2056379) (lf 138001058545686) (lf 2056379) (lf 2056379))) (node (node (lf 11879456905) (lf 102263641554998) (lf 891817192172601406) (lf 11879456905)) (node (lf 3959873587) (lf 1026940572277620764) (lf 3959873587) (lf 3959873587)) (node (lf 15101272217) (lf 128656552181818) (lf 15101272217) (lf 15101272217)) (node (lf 3326229) (lf 1130522265135022122) (lf 3326229) (lf 3326229))) (node (node (lf 10268893321) (lf 9060401236) (lf 10268893321) (lf 10268893321)) (node (lf 140200551866527) (lf 15705047104) (lf 140200551866527) (lf 140200551866527)) (node (lf 193520556769360) (lf 128657894506592) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162439) (lf 1130531063375659082) (lf 3162439) (lf 3162439))) (node (node (lf 12819095707) (lf 123155503644696) (lf 12819095707) (lf 12819095707)) (node (lf 14027382981) (lf 128655344107578) (lf 14027382981) (lf 14027382981)) (node (lf 13503584176538181550126) (lf 1144042963648626790) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 1105931) (lf 747674511339733004) (lf 1105931) (lf 1105931)))))) (node (node (node (node (node (lf 286725) (lf 702645113813434392) (lf 765688909849247756) (lf 286725)) (node (lf 10671595673) (lf 94568200978456) (lf 10671595673) (lf 10671595673)) (node (lf 15638077639) (lf 13691617366) (lf 15638077639) (lf 15638077639)) (node (lf 7449944113) (lf 1103464381204840456) (lf 7449944113) (lf 7449944113))) (node (node (lf 106507) (lf 1106004) (lf 1044936278686892054) (lf 106507)) (node (lf 102816082665643) (lf 10469670940) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 112163071459382) (lf 7449862223) (lf 7449862223)) (node (lf 2105565) (lf 1130517865746268182) (lf 2105565) (lf 2105565))) (node (node (lf 1204243) (lf 105562444922934) (lf 104465953570878) (lf 1204243)) (node (lf 169328347856916) (lf 1053968767111708700) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909840411) (lf 1144016568389894202) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 138001058758704) (lf 3293463) (lf 3293463))) (node (node (lf 12416393365) (lf 123154362794068) (lf 12416393365) (lf 12416393365)) (node (lf 1144019871287591070) (lf 15034056800) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 17248821471) (lf 128658297159782) (lf 17248821471) (lf 17248821471)) (node (lf 3342663) (lf 134704133947472) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597575) (lf 83568521052171) (lf 8560181039900245147660) (lf 1597575)) (node (lf 864778000343957648) (lf 83568521297944) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 972891882010476680) (lf 125359359361120) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2023651) (lf 1103490769484300296) (lf 2023651) (lf 2023651))) (node (node (lf 95118293049477) (lf 1917067) (lf 855785095276511268) (lf 95118293049477)) (node (lf 95119232770189) (lf 85765531271196) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556881) (lf 15705145398) (lf 123709085556881) (lf 123709085556881)) (node (lf 9445881521099733975230) (lf 1103475378200330276) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 46732801122323) (lf 15703916555) (lf 1044949475108126800) (lf 46732801122323)) (node (lf 1531963) (lf 442420) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 9372062984415078187066) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195173) (lf 134703329247300) (lf 3195173) (lf 3195173))) (node (node (lf 120407194837147) (lf 15704178699) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526449) (lf 15435874390) (lf 12953526449) (lf 12953526449)) (node (lf 15504007331) (lf 1117015860944044116) (lf 15504007331) (lf 15504007331)) (node (lf 3490135) (lf 855785093397463048) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483200005) (lf 94568470110236) (lf 6125012668180596998164) (lf 2483200005)) (node (lf 15235063971) (lf 128656551903256) (lf 15235063971) (lf 15235063971)) (node (lf 129206509461699) (lf 981890277923356724) (lf 129206509461699) (lf 129206509461699)) (node (lf 8523800679) (lf 1103478675124649996) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187979) (lf 11543429131) (lf 7969849215037097885734) (lf 1187979)) (node (lf 4228243499) (lf 1144000075715231772) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522401300) (lf 1144034160575987766) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293443) (lf 137999716040740) (lf 3293443) (lf 3293443))) (node (node (lf 83572884127876) (lf 128655343173639) (lf 8191327260602071187536) (lf 83572884127876)) (node (lf 9224227823600260169882) (lf 688182) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690001951) (lf 1026943873228472384) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391797) (lf 1130517868430622782) (lf 3391797) (lf 3391797))) (node (node (lf 156132597514252) (lf 1144037459715145824) (lf 156132597514252) (lf 156132597514252)) (node (lf 13624729795) (lf 1917156) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 1117015860944044118) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440993) (lf 6493920523659648335884) (lf 3440993) (lf 3440993)))) (node (node (node (lf 319495) (lf 125354794778635) (lf 8560145015501272629268) (lf 319495)) (node (lf 56628540137507) (lf 1143997876692238360) (lf 56628540137507) (lf 56628540137507)) (node (lf 121509793800333) (lf 136347495612468) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303956185305) (lf 1130507970007253012) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1140957193) (lf 9328820276) (lf 999900284157935664) (lf 1140957193)) (node (lf 106114751783085) (lf 981870486714220572) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769431) (lf 864793388808405050) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293453) (lf 134701315375142) (lf 3293453) (lf 3293453))) (node (node (lf 86871553228934) (lf 1116998269764829248) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823216705591) (lf 126456320278586) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926708908190) (lf 15705145428) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3350935) (lf 1103503967784779846) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 8486204919017992585240) (lf 2080595991) (lf 2080595991)) (node (lf 56630687883331) (lf 13691617334) (lf 56630687883331) (lf 56630687883331)) (node (lf 15638257893) (lf 1117021365079048282) (lf 15638257893) (lf 15638257893)) (node (lf 3539321) (lf 7010456379322219577356) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548875) (lf 10201686040) (lf 891813890684928012) (lf 548875)) (node (lf 15100797081) (lf 125355869536280) (lf 15100797081) (lf 15100797081)) (node (lf 15637995657) (lf 15705145516) (lf 15637995657) (lf 15637995657)) (node (lf 663601) (lf 1103472077786349576) (lf 663601) (lf 663601))) (node (node (lf 1155211) (lf 14630469643) (lf 8191210135125922136086) (lf 1155211)) (node (lf 129205167038635) (lf 15302098972) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 1008911876090232886) (lf 13893198023) (lf 13893198023)) (node (lf 1810621) (lf 1130494776270176282) (lf 1810621) (lf 1810621))) (node (node (lf 10134659219) (lf 9328820278) (lf 999906881764573252) (lf 10134659219)) (node (lf 34638307581975) (lf 12483657786) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 1144016568389910586) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522841) (lf 1130512369932877872) (lf 3522841) (lf 3522841))) (node (node (lf 14563877001) (lf 15704162315) (lf 14563877001) (lf 14563877001)) (node (lf 175926223028272) (lf 17047322750) (lf 175926223028272) (lf 175926223028272)) (node (lf 17248821465) (lf 123151745466452) (lf 17248821465) (lf 17248821465)) (node (lf 3293515) (lf 134704670818392) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335443) (lf 981868290710913048) (lf 909804097925365772) (lf 1335443)) (node (lf 1008911880251703440) (lf 1116976278525100056) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1044953874766004360) (lf 102258474139700) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 2056403) (lf 1130517864806744072) (lf 2056403) (lf 2056403))) (node (node (lf 6346382602072256233604) (lf 17046757502) (lf 101166076510244) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 981870486713958428) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 15301509174) (lf 5839167571) (lf 5839167571)) (node (lf 17249067233) (lf 134702523777060) (lf 17249067233) (lf 17249067233))) (node (node (lf 46730922074117) (lf 112162668757003) (lf 118759604731992) (lf 46730922074117)) (node (lf 1414164371814563866) (lf 688180) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853149) (lf 128656552230976) (lf 14832853149) (lf 14832853149)) (node (lf 3227943) (lf 134704134553680) (lf 3227943) (lf 3227943))) (node (node (lf 102815008776339) (lf 139647037456470) (lf 102815008776339) (lf 102815008776339)) (node (lf 1597507) (lf 123159932829786) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 139653278580820) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391835) (lf 1044936277747367944) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000343173) (lf 85770967105564) (lf 8560054943508725055508) (lf 10000343173)) (node (lf 12013887651) (lf 981868287690965016) (lf 12013887651) (lf 12013887651)) (node (lf 8634004080183119200394) (lf 13690912820) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986798647) (lf 1130512367516958732) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 15302230027) (lf 855785095679164458) (lf 1695889)) (node (lf 7449600047) (lf 8043618171436002656284) (lf 7449600047) (lf 7449600047)) (node (lf 65426915254343) (lf 1144037459110920246) (lf 65426915254343) (lf 65426915254343)) (node (lf 3514795) (lf 1130500274633703462) (lf 3514795) (lf 3514795))) (node (node (lf 30238650343447) (lf 1144016568389681163) (lf 8560289168072744091736) (lf 30238650343447)) (node (lf 12953559213) (lf 1867830) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451359) (lf 128658162843712) (lf 69825364451359) (lf 69825364451359)) (node (lf 3359031) (lf 1130531062570352702) (lf 3359031) (lf 3359031))) (node (node (lf 10537361549) (lf 136354743804024) (lf 10537361549) (lf 10537361549)) (node (lf 1459212463387459588) (lf 136354877866086) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 128108608413863) (lf 139653278580822) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309929) (lf 7305577262904345001996) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1368199) (lf 1409035) (lf 8560262109091584475156) (lf 1368199)) (node (lf 10847144912193109417990) (lf 9371954879332323426328) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 990904631520952460) (lf 139653278580788) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9445854497302812360888) (lf 1130531059751780372) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5435957257) (lf 119852807651339) (lf 855780693606121520) (lf 5435957257)) (node (lf 97318457409680) (lf 128653330120732) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287332377) (lf 8486367067296275890234) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244303) (lf 138001058709546) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346057) (lf 13690912779) (lf 48929945346057) (lf 48929945346057)) (node (lf 96114251527134608588390430) (lf 13691781184) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1144036915530023070) (lf 15302492246) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3506497) (lf 134703462858822) (lf 3506497) (lf 3506497))) (node (node (lf 6375596055) (lf 11543969816) (lf 6375596055) (lf 6375596055)) (node (lf 12027736550504384708614) (lf 15302230070) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 129207851638955) (lf 1117018066946818144) (lf 129207851638955) (lf 129207851638955)) (node (lf 3359103) (lf 693631315811188748) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571943850008) (lf 999900281742016524) (lf 77978150488493595035746308)) (node (lf 15100780697) (lf 837753097467363352) (lf 15100780697) (lf 15100780697)) (node (lf 15638143173) (lf 123156845822036) (lf 15638143173) (lf 15638143173)) (node (lf 679987) (lf 1103478674856214536) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 15033524320) (lf 828753601236353050) (lf 1155085)) (node (lf 6862972516324592599178) (lf 139648446742556) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 1116998268757737526) (lf 1712209) (lf 1712209)) (node (lf 1720444884563640414) (lf 1130512368456482842) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403111059) (lf 119855827861558) (lf 999907981276201030) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 1409110) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510733373595) (lf 9150566947541339553850) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277083) (lf 1130517867491098672) (lf 3277083) (lf 3277083))) (node (node (lf 50031738724379) (lf 139646433132555) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691421873) (lf 1867860) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913024067) (lf 139646433149012) (lf 6913024067) (lf 6913024067)) (node (lf 3342673) (lf 5460866824533992112136) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1089541) (lf 1008889888743620632) (lf 5682272796012252938260) (lf 1089541)) (node (lf 2885984291) (lf 1053944577587101720) (lf 2885984291) (lf 2885984291)) (node (lf 1486237360290619402) (lf 5771804724) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 9224480056518695862450) (lf 1130525561388253192) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 139275) (lf 11543863348) (lf 882806693175001126) (lf 139275)) (node (lf 846771849111306380) (lf 1116978477548339228) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107586579) (lf 139646433132598) (lf 6107586579) (lf 6107586579)) (node (lf 17248821441) (lf 1103490771363348516) (lf 17248821441) (lf 17248821441))) (node (node (lf 83417800140907063963435012) (lf 102263641784378) (lf 7969885257028256448574) (lf 83417800140907063963435012)) (node (lf 105016045559963) (lf 1867828) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008927827197264028) (lf 1144019866924777536) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3162411) (lf 134705745166440) (lf 3162411) (lf 3162411))) (node (node (lf 6862900449933387776138) (lf 125358956036107) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 136354072559706) (lf 5033746499) (lf 5033746499)) (node (lf 1099004218327990436) (lf 125358956036182) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162463) (lf 8191246156226359771144) (lf 3162463) (lf 3162463)))) (node (node (node (lf 11074117765) (lf 112160655245323) (lf 882806691967041556) (lf 11074117765)) (node (lf 160531180961796) (lf 128653061685272) (lf 160531180961796) (lf 160531180961796)) (node (lf 114912724082885) (lf 15301509172) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114783975) (lf 1103509461450686476) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302663) (lf 9328574516) (lf 101166479163434) (lf 1302663)) (node (lf 11745452199) (lf 1026926278626246684) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151174) (lf 139653278580790) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 1103490771497566246) (lf 3211529) (lf 3211529))) (node (node (lf 84022336846697872777953286) (lf 105558753935371) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 17046683702) (lf 1564735) (lf 1564735)) (node (lf 105785658223678075989245982) (lf 1117021363334217792) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3359035) (lf 1103503967650562116) (lf 3359035) (lf 3359035))) (node (node (lf 121506572230797) (lf 136355146457208) (lf 121506572230797) (lf 121506572230797)) (node (lf 15369543875) (lf 11543167028) (lf 15369543875) (lf 15369543875)) (node (lf 1044962122311188646) (lf 1053965472737525850) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3391859) (lf 8191020978444014092300) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9739988966106397196292) (lf 1105974) (lf 8560036930209727168534) (lf 9739988966106397196292)) (node (lf 126455045701766) (lf 1144039659879251992) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465223) (lf 102260353220662) (lf 5436465223) (lf 5436465223)) (node (lf 2089211) (lf 1130496975025029142) (lf 2089211) (lf 2089211))) (node (node (lf 11879456909) (lf 136348502523956) (lf 8560262124484747264048) (lf 11879456909)) (node (lf 3691421747) (lf 1008892084881113116) (lf 3691421747) (lf 3691421747)) (node (lf 12691900403601495457816) (lf 112162668970042) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3178773) (lf 1130512369530224682) (lf 3178773) (lf 3178773))) (node (node (lf 10268893333) (lf 15302492171) (lf 10268893333) (lf 10268893333)) (node (lf 140200686117039) (lf 123158187999296) (lf 140200686117039) (lf 140200686117039)) (node (lf 193520556818520) (lf 125358956970074) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195205) (lf 1130522267282505802) (lf 3195205) (lf 3195205))) (node (node (lf 1564831) (lf 10201235480) (lf 1564831) (lf 1564831)) (node (lf 15503777987) (lf 102266124795962) (lf 15503777987) (lf 15503777987)) (node (lf 1126029114627145898) (lf 9372063005305799114848) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3506559) (lf 7453232280287582666764) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335429) (lf 837753102903230488) (lf 7453340366678639755276) (lf 1335429)) (node (lf 12953264273) (lf 128653061423128) (lf 12953264273) (lf 12953264273)) (node (lf 14564335753) (lf 119858310889558) (lf 14564335753) (lf 14564335753)) (node (lf 2007267) (lf 1103486371437723656) (lf 2007267) (lf 2007267))) (node (node (lf 1206980094371930122) (lf 15436144742) (lf 972878684917268506) (lf 1206980094371930122)) (node (lf 8633913991695749628042) (lf 112161730035740) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123709085573325) (lf 119860458373174) (lf 123709085573325) (lf 123709085573325)) (node (lf 141304358756543) (lf 1130531060154433562) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14161240211) (lf 123154631229494) (lf 999910180299456586) (lf 14161240211)) (node (lf 136352328261784) (lf 15436447846) (lf 136352328261784) (lf 136352328261784)) (node (lf 120410684874907) (lf 1053968769124974650) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440925) (lf 134701986463792) (lf 3440925) (lf 3440925))) (node (node (lf 85232590957988797898440714) (lf 123154362794070) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953575601) (lf 17046683732) (lf 12953575601) (lf 12953575601)) (node (lf 15369789635) (lf 128657490919508) (lf 15369789635) (lf 15369789635)) (node (lf 3490133) (lf 7010438362724686807048) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630585349) (lf 10470088732) (lf 7010438369321756573716) (lf 4630585349)) (node (lf 6644129827) (lf 112160387268632) (lf 6644129827) (lf 6644129827)) (node (lf 120410282221763) (lf 102260219002932) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523817079) (lf 137997836992520) (lf 8523817079) (lf 8523817079))) (node (node (lf 647185) (lf 105564659515403) (lf 972878685722574886) (lf 647185)) (node (lf 3288719399) (lf 112160655458332) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 139646433148982) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 1103500666968145956) (lf 3195139) (lf 3195139))) (node (node (lf 86321931657349) (lf 1008908580172857402) (lf 8560262132181328658494) (lf 86321931657349)) (node (lf 9224227824150620029098) (lf 17046683700) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701915) (lf 1144019866924793920) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178801) (lf 1130511271360757822) (lf 3178801) (lf 3178801))) (node (node (lf 8043618172539877081226) (lf 128657893621771) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13356277955) (lf 15705309280) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 1144034160575987798) (lf 61029942616135) (lf 61029942616135)) (node (lf 3318163) (lf 5682263784414951669772) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 85770967367708) (lf 999900282278887444) (lf 13221798021)) (node (lf 125355869642914) (lf 125354526818328) (lf 125355869642914) (lf 125355869642914)) (node (lf 112713566560397) (lf 139646433132596) (lf 112713566560397) (lf 112713566560397)) (node (lf 206716307161176) (lf 1130496974890811412) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695903) (lf 105557411659787) (lf 891813893100847152) (lf 1695903)) (node (lf 1450033) (lf 981896879422521372) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 139653681233974) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 1130517866820010022) (lf 3326217) (lf 3326217))) (node (node (lf 711652314142883974) (lf 1008911876090232843) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35738356211759) (lf 12482953274) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202833862815) (lf 119860458373204) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522875) (lf 1130514570432561222) (lf 3522875) (lf 3522875))) (node (node (lf 12684861581) (lf 702645108377616408) (lf 12684861581) (lf 12684861581)) (node (lf 15369543813) (lf 15302230068) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 1117018066544164954) (lf 1908841) (lf 1908841)) (node (lf 3408249) (lf 828744804203675660) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10268778629) (lf 12483387450) (lf 891813891356016662) (lf 10268778629)) (node (lf 10994520702000933650442) (lf 10469425180) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989323) (lf 1035930175722176566) (lf 6375989323) (lf 6375989323)) (node (lf 2105595) (lf 1130507970141470742) (lf 2105595) (lf 2105595))) (node (node (lf 14026940553) (lf 102258474139659) (lf 936853188446388286) (lf 14026940553)) (node (lf 12550824099) (lf 1053962170041843740) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930329) (lf 1144026468021420090) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162391) (lf 1130525563669954602) (lf 3162391) (lf 3162391))) (node (node (lf 12416393367) (lf 5772050443) (lf 12416393367) (lf 12416393367)) (node (lf 864796144299262110) (lf 139650862661696) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101321437) (lf 1117015866581385312) (lf 15101321437) (lf 15101321437)) (node (lf 3211591) (lf 134703731294282) (lf 3211591) (lf 3211591))) (node (node (lf 14966579355) (lf 15302066200) (lf 14966579355) (lf 14966579355)) (node (lf 14564253893) (lf 1144016571477246010) (lf 14564253893) (lf 14564253893)) (node (lf 909417) (lf 1144050660498456696) (lf 909417) (lf 909417)) (node (lf 9060122635) (lf 7010528436916257636364) (lf 9060122635) (lf 9060122635)))))) (node (node (node (node (node (lf 548869) (lf 702645106632753163) (lf 828759097855049740) (lf 548869)) (node (lf 12953313437) (lf 864785696656195608) (lf 12953313437) (lf 12953313437)) (node (lf 14027382921) (lf 119860459044954) (lf 14027382921) (lf 14027382921)) (node (lf 7449747505) (lf 1130485978969063432) (lf 7449747505) (lf 7449747505))) (node (node (lf 221195) (lf 688139) (lf 101165136986134) (lf 221195)) (node (lf 129204361732267) (lf 10469687324) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448523) (lf 105558753935414) (lf 14027448523) (lf 14027448523)) (node (lf 2105533) (lf 1130525562327777302) (lf 2105533) (lf 2105533))) (node (node (lf 1543675923) (lf 13691314230) (lf 891820490707484740) (lf 1543675923)) (node (lf 1387137825643986964) (lf 1144042958682570780) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224275530) (lf 981886979388653626) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326231) (lf 1130507971886301232) (lf 3326231) (lf 3326231))) (node (node (lf 14563877013) (lf 123154631229524) (lf 14563877013) (lf 14563877013)) (node (lf 1144019321196232862) (lf 1867980) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15101305049) (lf 1144040762880540774) (lf 15101305049) (lf 15101305049)) (node (lf 3162443) (lf 138002668830800) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204363) (lf 83572212531224) (lf 891789699415851020) (lf 1204363)) (node (lf 1008893188419813520) (lf 83568655515672) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 1044949476048404616) (lf 15705342124) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 2023635) (lf 1130512367248523272) (lf 2023635) (lf 2023635))) (node (node (lf 112710479093893) (lf 16644104312) (lf 936849888569327652) (lf 112710479093893)) (node (lf 103915460059277) (lf 837755296490618908) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101206673) (lf 136353133035574) (lf 15101206673) (lf 15101206673)) (node (lf 1153061709118423230) (lf 1130496975964553252) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 29139004497941) (lf 136348502523958) (lf 114361558220880) (lf 29139004497941)) (node (lf 34638576050203) (lf 12482723892) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956382669815962) (lf 112163071623232) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227941) (lf 134703463465030) (lf 3227941) (lf 3227941))) (node (node (lf 102814874558611) (lf 15704612950) (lf 102814874558611) (lf 102814874558611)) (node (lf 17248559289) (lf 1917014) (lf 17248559289) (lf 17248559289)) (node (lf 15772442819) (lf 126459138850900) (lf 15772442819) (lf 15772442819)) (node (lf 3178841) (lf 891813890416492552) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630683653) (lf 85770967089180) (lf 828753600833699860) (lf 4630683653)) (node (lf 11476983971) (lf 1117004867975446552) (lf 11476983971) (lf 11476983971)) (node (lf 129207314800843) (lf 125357210992692) (lf 129207314800843) (lf 129207314800843)) (node (lf 8523800663) (lf 1130500272888872972) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187975) (lf 11543863382) (lf 8191327237512327004198) (lf 1187975)) (node (lf 7449468971) (lf 7084387479601361141788) (lf 7449468971) (lf 7449468971)) (node (lf 48934106587207) (lf 125359358738486) (lf 48934106587207) (lf 48934106587207)) (node (lf 3318163) (lf 1103475378334548006) (lf 3318163) (lf 3318163))) (node (node (lf 85771907383428) (lf 128655343173643) (lf 8560262142076933308496) (lf 85771907383428)) (node (lf 12953559227) (lf 704566) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701903) (lf 1053965470992695360) (lf 69825498701903) (lf 69825498701903)) (node (lf 3424565) (lf 1130522266477199422) (lf 3424565) (lf 3424565))) (node (node (lf 1279038238836817932) (lf 1144037459110920203) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161633475) (lf 16644866168) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 126459138850902) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490145) (lf 828743704692031500) (lf 3490145) (lf 3490145)))) (node (node (node (lf 581639) (lf 128653329661963) (lf 8191246162823429537812) (lf 581639)) (node (lf 10846928735012479320070) (lf 1026940572009185304) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 990906280989769924) (lf 125358956036148) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 141303956185273) (lf 1103496267847827476) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3288473613) (lf 9060401204) (lf 1044936280431722544) (lf 3288473613)) (node (lf 106114751766673) (lf 1008892084881096732) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348761) (lf 8043645209526441345082) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326221) (lf 137999850258470) (lf 3326221) (lf 3326221))) (node (node (lf 1253401) (lf 1144019867529101376) (lf 1253401) (lf 1253401)) (node (lf 69823216672799) (lf 15704997946) (lf 69823216672799) (lf 69823216672799)) (node (lf 1144037465621479582) (lf 136353133035604) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3375425) (lf 1130525565549002822) (lf 3375425) (lf 3375425))) (node (node (lf 4228112411) (lf 1053928084912439320) (lf 4228112411) (lf 4228112411)) (node (lf 56630687948871) (lf 11543412790) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016103) (lf 1144042962843320410) (lf 16712016103) (lf 16712016103)) (node (lf 3187075) (lf 7305604284502109274124) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286739) (lf 94568200732683) (lf 909828289194442764) (lf 286739)) (node (lf 15101075615) (lf 1116987275789402136) (lf 15101075615) (lf 15101075615)) (node (lf 14564335813) (lf 136353133461624) (lf 14564335813) (lf 14564335813)) (node (lf 7047094321) (lf 1130493675550572552) (lf 7047094321) (lf 7047094321))) (node (node (lf 1269899) (lf 14630871130) (lf 8560226081394077073430) (lf 1269899)) (node (lf 129204361715875) (lf 126454307012636) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966972619) (lf 125357210992694) (lf 14966972619) (lf 14966972619)) (node (lf 1153058959936684220) (lf 1130496975293464602) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10403094675) (lf 9060401206) (lf 107764488454212) (lf 10403094675)) (node (lf 65424633159703) (lf 12886310976) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765570287405265141786) (lf 8265123232001670463546) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162395) (lf 1103492971191943216) (lf 3162395) (lf 3162395))) (node (node (lf 14564139161) (lf 136348502523988) (lf 14564139161) (lf 14564139161)) (node (lf 21475369022) (lf 704596) (lf 21475369022) (lf 21475369022)) (node (lf 17248821457) (lf 15301525588) (lf 17248821457) (lf 17248821457)) (node (lf 3178833) (lf 1103509466953613406) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597587) (lf 981868287690473483) (lf 8560262104693537964044) (lf 1597587)) (node (lf 1008911880117485712) (lf 837753099212242968) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 1663051) (lf 105557411676212) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 1103500665089097736) (lf 1859795) (lf 1859795))) (node (node (lf 7526974222789667537028) (lf 17046683659) (lf 828755801064947750) (lf 7526974222789667537028)) (node (lf 846773498580123812) (lf 125354794975260) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6107603027) (lf 126450682986550) (lf 6107603027) (lf 6107603027)) (node (lf 17249067201) (lf 138001058660388) (lf 17249067201) (lf 17249067201))) (node (node (lf 46732801155093) (lf 102263641767994) (lf 1044957171689521246) (lf 46732801155093)) (node (lf 1414162721943142426) (lf 704564) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305037) (lf 1144026468424073280) (lf 15101305037) (lf 15101305037)) (node (lf 3260711) (lf 138002669437008) (lf 3260711) (lf 3260711))) (node (node (lf 120407194820755) (lf 139646433148939) (lf 120407194820755) (lf 120407194820755)) (node (lf 4765294659) (lf 15302606938) (lf 4765294659) (lf 4765294659)) (node (lf 1099005867797004484) (lf 128658296324180) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3440987) (lf 101164197462024) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074084997) (lf 85765531074571) (lf 828759098391920660) (lf 11074084997)) (node (lf 15235113123) (lf 1008889885857841176) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478226456714) (lf 15302492212) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7986667575) (lf 1130514566540247052) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302667) (lf 139649520484363) (lf 936849888971980842) (lf 1302667)) (node (lf 11879702699) (lf 1026922980091314204) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 126459138850870) (lf 48934106488855) (lf 48934106488855)) (node (lf 3547567) (lf 134702523793446) (lf 3547567) (lf 3547567))) (node (node (lf 47832447000599) (lf 1144016569262653498) (lf 1044953868188581976) (lf 47832447000599)) (node (lf 12953559197) (lf 15435874358) (lf 12953559197) (lf 12953559197)) (node (lf 69825364418639) (lf 1144039662563606592) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408183) (lf 138001460871230) (lf 3408183) (lf 3408183))) (node (node (lf 12684861595) (lf 139653278654590) (lf 12684861595) (lf 12684861595)) (node (lf 178125514752004) (lf 139653412798566) (lf 178125514752004) (lf 178125514752004)) (node (lf 135805189808295) (lf 1144040757645852758) (lf 135805189808295) (lf 135805189808295)) (node (lf 3285391) (lf 7453151215494289850380) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1630343) (lf 1105972) (lf 828747003898052630) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 1035953268822163480) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990906280989720716) (lf 864793387331960886) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9445854497302812229816) (lf 134700107415572) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5436219409) (lf 119856096297012) (lf 891809490625151024) (lf 5436219409)) (node (lf 105564995960976) (lf 1116978477548601372) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526426865689) (lf 1053947878403735610) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260687) (lf 1130507971483648042) (lf 3260687) (lf 3260687))) (node (node (lf 48929945329673) (lf 119860458373131) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691405487) (lf 12885590080) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843297) (lf 126457528238166) (lf 1843297) (lf 1843297)) (node (lf 3522881) (lf 138001997742150) (lf 3522881) (lf 3522881))) (node (node (lf 6375858207) (lf 10200973336) (lf 6375858207) (lf 6375858207)) (node (lf 12027736550504854511622) (lf 15704883254) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 137454725906634) (lf 1144039664711090272) (lf 137454725906634) (lf 137454725906634)) (node (lf 3383707) (lf 6272640659568023879692) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 83572212285464) (lf 1044936278015803404) (lf 1106053)) (node (lf 12953297041) (lf 981868287690702872) (lf 12953297041) (lf 12953297041)) (node (lf 14564237449) (lf 15302230100) (lf 14564237449) (lf 14564237449)) (node (lf 1666396739890462770) (lf 1130500272620437512) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9887580933094851559428) (lf 1867911) (lf 855785094605422618) (lf 9887580933094851559428)) (node (lf 8633859947400709554314) (lf 94568469397532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510223439) (lf 1144019866924613686) (lf 6510223439) (lf 6510223439)) (node (lf 1720444884563640382) (lf 1130514567479771162) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013723795) (lf 119852807667723) (lf 1044943977549987910) (lf 12013723795)) (node (lf 136902151184537) (lf 14631141466) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245066955) (lf 9371927876426256826426) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 1103500667773452336) (lf 3293467) (lf 3293467))) (node (node (lf 50031738740763) (lf 119855827861590) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575613) (lf 15435874388) (lf 12953575613) (lf 12953575613)) (node (lf 6913024035) (lf 1008926169741606996) (lf 6913024035) (lf 6913024035)) (node (lf 3375445) (lf 828743704423596040) (lf 3375445) (lf 3375445)))) (node (node (node (lf 872488965) (lf 125354527219736) (lf 6124994653782087483412) (lf 872488965)) (node (lf 2886000675) (lf 9371783742546483036184) (lf 2886000675) (lf 2886000675)) (node (lf 12175256455500754599946) (lf 119852807667764) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2040053) (lf 1103509461182251016) (lf 2040053) (lf 2040053))) (node (node (lf 139271) (lf 11543166987) (lf 891813892429758502) (lf 139271)) (node (lf 846773498580074636) (lf 1144000075715215388) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569923) (lf 119852807929910) (lf 14698569923) (lf 14698569923)) (node (lf 1157564758855778496) (lf 1130512369127571492) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 83418980732527781374738436) (lf 102260353220619) (lf 8191246185913173721150) (lf 83418980732527781374738436)) (node (lf 105015911276699) (lf 15435874356) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 981890277923536960) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 16443179118) (lf 3195179) (lf 3195179))) (node (node (lf 8043492070650799079562) (lf 128657490919435) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6644359235) (lf 139652607492186) (lf 6644359235) (lf 6644359235)) (node (lf 1099005867796758692) (lf 1035947767908483158) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3211615) (lf 8191327221019652587528) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13221601413) (lf 85770967351324) (lf 891813891221798932) (lf 13221601413)) (node (lf 125905692565667) (lf 1116976278525345816) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510062301387) (lf 126450682986548) (lf 121510062301387) (lf 121510062301387)) (node (lf 2039929) (lf 137998105427980) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 102263641554996) (lf 8560262121186212380714) (lf 1433735)) (node (lf 12819226795) (lf 9371810766343270563868) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151126) (lf 128658296324150) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 1130512369261789222) (lf 3227913) (lf 3227913))) (node (node (lf 84023517438318590189256710) (lf 105562176667712) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244535) (lf 105565599039546) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195727) (lf 1144042961098489920) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391803) (lf 1103509465208782916) (lf 3391803) (lf 3391803))) (node (node (lf 10537312397) (lf 1144050653854679160) (lf 10537312397) (lf 10537312397)) (node (lf 125907840311491) (lf 11543412788) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076843046387410583718) (lf 9150593986731289870426) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424627) (lf 8559955859918876213260) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1188959098322862084) (lf 442379) (lf 828759098526138390) (lf 1188959098322862084)) (node (lf 126455515504774) (lf 1053968766843273240) (lf 126455515504774) (lf 126455515504774)) (node (lf 6376005711) (lf 981886979388424246) (lf 6376005711) (lf 6376005711)) (node (lf 2056427) (lf 1130500273559961622) (lf 2056427) (lf 2056427))) (node (node (lf 14026940557) (lf 139647037456436) (lf 8560289146082511536176) (lf 14026940557)) (node (lf 3959857203) (lf 125354795253788) (lf 3959857203) (lf 3959857203)) (node (lf 12691900407449987481624) (lf 981896881435787322) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3195157) (lf 1130514568553513002) (lf 3195157) (lf 3195157))) (node (node (lf 84122774184073) (lf 15705145355) (lf 84122774184073) (lf 84122774184073)) (node (lf 140200686117023) (lf 15302393920) (lf 140200686117023) (lf 140200686117023)) (node (lf 193520556818512) (lf 1144034165810774106) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227973) (lf 1130525565817438282) (lf 3227973) (lf 3227973))) (node (node (lf 1826975) (lf 10201251864) (lf 1826975) (lf 1826975)) (node (lf 15503843527) (lf 981886984891613242) (lf 15503843527) (lf 15503843527)) (node (lf 8523735143) (lf 136355147186296) (lf 8523735143) (lf 8523735143)) (node (lf 3539327) (lf 8191102043237306908684) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1597573) (lf 112160386777099) (lf 8191210129628363997196) (lf 1597573)) (node (lf 15100747921) (lf 1116976278525083672) (lf 15100747921) (lf 15100747921)) (node (lf 15638077577) (lf 123156845822038) (lf 15638077577) (lf 15638077577)) (node (lf 2007251) (lf 1130507969201946632) (lf 2007251) (lf 2007251))) (node (node (lf 95118293082253) (lf 15435874315) (lf 999900282681540634) (lf 95118293082253)) (node (lf 97318390292645) (lf 94568469659676) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206735) (lf 123158993305654) (lf 15101206735) (lf 15101206735)) (node (lf 140204310257855) (lf 137999044952090) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7748434236364146507923) (lf 15301263371) (lf 111063023337546) (lf 7748434236364146507923)) (node (lf 16644513944) (lf 1917100) (lf 16644513944) (lf 16644513944)) (node (lf 9224371956933029675210) (lf 9371981919621785370682) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490077) (lf 138000521347120) (lf 3490077) (lf 3490077))) (node (node (lf 85232590957989897410068490) (lf 123151745466379) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17248559295) (lf 14630469718) (lf 17248559295) (lf 17248559295)) (node (lf 15369789603) (lf 1117012562409111636) (lf 15369789603) (lf 15369789603)) (node (lf 3539285) (lf 7305586267904576503816) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409392645) (lf 10469212171) (lf 7305586274501646270484) (lf 1409392645)) (node (lf 11208532131) (lf 1008918476918358040) (lf 11208532131) (lf 11208532131)) (node (lf 129206375243971) (lf 102260353220660) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121147495) (lf 1130485979237498892) (lf 8121147495) (lf 8121147495))) (node (node (lf 647199) (lf 13691617291) (lf 999900283486847014) (lf 647199)) (node (lf 4228259887) (lf 85767544553500) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522516036) (lf 1008926169741606966) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227907) (lf 1130525563267301412) (lf 3227907) (lf 3227907))) (node (node (lf 702645114753925252) (lf 1008908580441292858) (lf 8191327254005001420868) (lf 702645114753925252)) (node (lf 9224227824150620029082) (lf 12482723894) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034719) (lf 1026940574693539904) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244337) (lf 1103490773108179006) (lf 3244337) (lf 3244337))) (node (node (lf 1286173) (lf 1117015861950873696) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 136354475212896) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 125359358738518) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342687) (lf 6051198665889813790732) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1105927) (lf 85767678558219) (lf 1044936278552674324) (lf 1105927)) (node (lf 125355399856260) (lf 1035911484024733720) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793849485) (lf 119852807929908) (lf 121509793849485) (lf 121509793849485)) (node (lf 206716307046488) (lf 1103478675661520916) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1695919) (lf 13690634251) (lf 909828291610361904) (lf 1695919)) (node (lf 4362477615) (lf 1008918477186793500) (lf 4362477615) (lf 4362477615)) (node (lf 53332287348821) (lf 1144050653250650166) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178765) (lf 1130525563401519142) (lf 3178765) (lf 3178765))) (node (node (lf 711652314142883974) (lf 125357211574336) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35738356211743) (lf 119859250413626) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202699612367) (lf 123158993305684) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211583) (lf 1103496271203270726) (lf 3211583) (lf 3211583))) (node (node (lf 14832345229) (lf 6862891440528599253016) (lf 14832345229) (lf 14832345229)) (node (lf 125907840311429) (lf 139649520484404) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121032807) (lf 1144039664308437082) (lf 8121032807) (lf 8121032807)) (node (lf 3424633) (lf 7010438364923710062604) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10268844169) (lf 12886007872) (lf 936849887629803542) (lf 10268844169)) (node (lf 1342097980609806346) (lf 102265050841116) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 7449731147) (lf 128655343173686) (lf 7449731147) (lf 7449731147)) (node (lf 2056413) (lf 1130511268676403222) (lf 2056413) (lf 2056413))) (node (node (lf 1450129) (lf 102263909990454) (lf 972881985465417790) (lf 1450129)) (node (lf 12550824083) (lf 9150593952646429409308) (lf 12550824083) (lf 12550824083)) (node (lf 16711884953) (lf 102260353433658) (lf 16711884953) (lf 16711884953)) (node (lf 3211543) (lf 1103509463463952426) (lf 3211543) (lf 3211543))) (node (node (lf 14563877015) (lf 9328836692) (lf 14563877015) (lf 14563877015)) (node (lf 1144019871287689390) (lf 1671252) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 123710025179345) (lf 126459139686502) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227975) (lf 138002266177610) (lf 3227975) (lf 3227975))) (node (node (lf 12819095703) (lf 15704719384) (lf 12819095703) (lf 12819095703)) (node (lf 15637995717) (lf 981890283426496576) (lf 15637995717) (lf 15637995717)) (node (lf 909393) (lf 1130480481410842632) (lf 909393) (lf 909393)) (node (lf 9060384779) (lf 7305676342096147333132) (lf 9060384779) (lf 9060384779)))))))
set_option maxRecDepth 524288 in
private def p34690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe343688754a5b30d8463f52d78c8e150c34c52d585ee0c0a969cf4308fe3d3a968c08f0cee19ec14d8299005a036c901523183e248c2967c2fb06ca0caa8fbc32b05ee2ce23f6c7ef0fda47da37bc6f70fd21b52966c0f902f602028b6d16d1c1515360cb854d1d314ade240847d256d4b2e0789290a593062c1cd80f904494ace17b92b28e6b1f9c39a52c781e20202962c6071ee54b0e33c86771dee46c477a52c18b8a2f2a95fc2370b8a09ba95ec7d90e591b5e3ec86d6a57719e433b8e292362389a95cc6071db94ade76c91b11dad4ad603180c324d60562959c30323ce0caa958c7ef0ea93dae2df85c51ed54abe080858b04594ab607580e724c21ca46ff52ab8cf219dc04991b1089e393422c8f60a55315b477e52a7899636e2952c6770cea33742fb8cd6a5473b642e28f5c8dc31fa437052a19dba1ca4720529f9ec24a4c7c0529d80aa02b294dc08900ca08dc93e827f25331cac94bc7e90e6d49a6934872ca52b019493e5293892249e2948c08d009602b2932c67b0cee3472911c6810cfe012c02681e08e53121c91146c988fe120c7ae46c78f0a030c36486f28d771ca439886bb0d8e1b4c3c192648d831b04947c6ed01854a3606186e90dda1aec36086d30efe49969328076a517030c1f586ed25131f643bf5287854a0a62942c7310f7a1e0a941c06500ce3b5a940c231053949fe90b8f32a4fb08dc1345223811a19e433b9222a4f70ed426983f0a4f319e433a856ca4ef19e433b847f09063c448d88f0ca4eb0ed42828436a4e701cc00181549e5f181c7975271812649be24380e08e031f64380526d8cee2dea935c70124d31f6437652678c0e38b23a0c6c70e81499600383eaa4c7021c0448e8ea4c303bc0758e2ca4bf015412d46fd8fce1bf292ec1670101496e03992138186484c369525985b2495e03682708e2b1f3c38a525585b2494e33d867503ea0e1a928c2d7070d493e15e80650cf619d439e838906fd489e16c8386a433489c39452118cf219d4908873d1f0e483c90c524d83ca0552918c1cd2461492e2f2825ea4931f9c394524780d20202921d233248549163f48710a4871a0433d867705660adc04882d7247d490615b923f84820a7291ec6790cee19d48d8845d08b23dbc7ad8f87075e48e47c8923b891e15b23bdc7e70ef548e623a806703d2030c37486ed0d761b043c7877f093214e41f452378e2248d63f486eaa46707d433d867505a60e741c152318cf619e40dcc08f037148be33d8675070d48b60fd9202a45704340ae47038e061f3c397522982aa01cc37e92278fce1b4a912c7e90ded486e33d86770122486a911c459089d4676049919ca4431b1c398521f8e62030c36386f0a43b19ec33a837ea4370b5c14c5219a2e23e42130d2171e71097612e801d04c1485e33d867507360dfa0dec08f0379485611b8266837b04540de473d85c6030c39e92138fce1ba2908c6790cee03bc171873d0d761ba4061847308ea4832907c6790cee120423e920d9ede46c47bf520b80da0b64904c23f04e1481e8b08658a40b007c018825aa40719ec33c9201811e06f28b1c4910ad91d4e31e9162870312442c8437f8702036c1bf46cf8d9e1d4a8f3d1e70ea947fe124824b0c6947f626091fb8f3a1974366c6cd0fc50286050846ea3f306540e151f78c7a1a628edd1db0ea947d63ee87458fd61d12365c7df0d961dac1c6476781be15aa368c6d10ecd1f162ba84ad0f8a47ce3cd84c0a3e3192434c51ef871e0c4c3b3874d8fde1d328f6c7990fd61f0a8f5c4e518411d1e3a3838f0d961daa8f4c7ed23cf1fbc3a151e5829e0c4a3ebc7d70c2d478e38e879b8fc21e6a3d5c7ab0fde1c628f0c6750ca21a8a385c6cd0e15477e3d887c90eb547763f787aaa3b71fbc3ed51d98d961d4418951d789aa47563cb87a18fde1e828e9c71d23a31f843a351cf8c9e139c0a784d6a2cf18ac30e9166a39b0d3c34751cb85ae0a5225ac4af096a47261e680150ee61f9c35c51c78a56110423351c58cb2470e2b991c18fbe1f843e251bf8d5619b28dec4ad097d46ee1218241235d46e612082a3052946de2489192a36b0dcc19f51b380d203ec040458f878a163a8d8c093091a0f1422946738d6219ca1a1c67b06920d0a8d7c67b068546b633a86af23570d3434751a9819a037411351a78f0246963e78702a34708040b251a181a60364019519f8486091431a519d891e114a8cdc6510ac54666037866b0ca60fe28cbc0f903e605ec11251958a5e11aa833c48b2325410e8359043099e419a8c9c1f70ac946463598672a31f194c338518d805e051a8c5c0f903e605ec113518981f201a48c3c18b01011ed63f387b4a30b05d40868140845f14bc2374229845e0324114518389f219ca8c0c6370ce545fe31b86510cdd45f6177917b81b608aa8bcc6750cee19ec691517781fe45d61d282eea2e712643bd87e70f1d163e049848d089516262c785890d1d45b671485051c69159e04983bf22d9158e2b380dd0ac545c60fb916f8b06122c2b4516d88aa121c225516b8a660d4434751698c5a187c8b3c34f22cb14cc34744a78a5e1a3a24fc49f094e03828b1c65b0d2e45863ed915f8fde1fb28aec64109d219728adc11d036d4566321865ca2af19743098302a2ab0bec1ab832884f3091c16a8278a2a714e48a8c4b10a0d) (ReplayFast.packedGroup 6 0x19dc33d8e711ce63a1c043830f26660db473a829d00623a2c16583b9071603ac07293351ced0ee606e80d50b7217141fc8e808717487c134436d86163a2c1858e73058607dc743933303e239c406d86790cea19dc1b68e830a0a379c34992531cf90db618781f11ce2021c0f180dd019e018433c86772362114c740802f003e0eb41df85c51cfe00f41f5877d0efe1fa43ec86bd0dda0054061810901ca396471f8e7b030a075c0a0430f81b6033c33b867b046208dc14e8e74861728dc185830f061a0eec36283b901ca07dc18686e502160c3416480db019e018433a86770cf60e2c193836d04ce08c4119829d1d563a9c7808e430d262bb41038c9686db078c33c87310e5a1ef43ec87050ec205641b685430a96322c1078cbe87730c341dd810b010e0b240f1806103ee1b941dc823304ce1cc439687bd0fb21bc43828761018605642a7836c8dcb19ec7998f19074a322c3728c6e8d8b28dc185830f061a0eec03080eb0d8a07dc7c88087059219ec66e8efd064e2cfa66ec1e301ba036c06786790cee19ec14e803108a61cf423f8f768d8b0184164830d01d60eec04381e324221a4c242933a87770b240f881e301b6033c99e8cdd0e5a1f643b0836d0d263a7a1dcc0db0cea0e2c1938eab07720e946458c97032a14f455d820919190ee6776930d1d5d0e2e33c867b256e31da187c1f1061e3a4c51b814b01b607dc9a7830b26a63c8c1c58f4f03e23a4c6ab80610cf219dc16583b904d21cc43de878307763d0c2828d40877319e433b85c51e8246c47a1850516e50e2e0f88e93010e078c03083a5266203ac15e8f4f090a1cf2187c0db24a50c2e0f880db269a07dc18592531d250c2e06d934d269e0e2451b921d26a2355c04381e300c219e433b830b1e8a03b423b80c30dd21bac37687e70fd21f6436987890e5a09a47a785c51e8246c47a185050862001c03b430ba6a60c3c1858d57021601841dc82690e621ef43c183bb1e8611f4282838a8777037406786790cee46c42298f41075a134c24083f087733d3c2df85c51e9a10147a0438b810e078c03086f10d8a1c5c061819b01d606fc79e838b002a1da41dc83bb0fab1fac3ea8616a6a7355c085808703c6018433c86750cee4d4413387310f7a1bc4382930702b205b42698f471e8246c47a1847d0a0a030c66280ed0a863d142c58cbea6a30b2c7a7534fa4a63d229a6ca37061a4d32372c0870592036c06780610cee19ec19381951dfa0a7499182311ca6099c0728037012e1b94398534d8cea19ec5aa934b86b62cfa99ec1f71d314ade33a867b1906152c63a4a3783e2037406d80cf0cf219d433b867b1d1a494c0fb8ed31dbe28dc6a185051db246c42298ed70062134c14e8ec9064e31d41b08d0c9a8719e433a867b267a0d5c1b08d16946f28dc7734c8b8cf219d433d8c8b1a860d946734cf3874a3b4251bc1f71dbe036c9298ed303e23a3433a867b0d264adc7648327190633cc1058a37029e343295bc1f71dbe036c9298ed30d260b3495b81f11d1a021c0f180dd019e018433c86750cee19ec14e803108a63b642828d431da20e9476680eb0e790da619383689e7b03240678035006e00f4725934b1e79355e06d80cf0cee19ec11882371aad4d2e23080ae80f7018403d53499e024c347625347858a0aec783534588fe3e429a1c061007a01d295bc6790cee4ada9a0c2cd1e014cfe2dc8272a4e7078c06480db0d260db41c482eea453018493987bd0e62099c0078005245149ce03086db0e0a49ca907c485241d49a6934826ca67b19e433a867b198a0d6c63b533b81860db437793398f9e1d8a99bc0db05dd4cd69918e3ea66719e433b847d09023a0c8d88e80a6633c1c1868e76a65f1d546775235802a030c91a86bca65b1ef439d4eab8cee19ec7558eeb247f024491f532ba6563a7a986c24126194cae1938f00987b04a40938c3c8eef1f643bb532984820aca0b0c06b02c14c9e0f9815e8f0b1d943c2532587320bba991c08d0cee19ec1508298a643195c18f531f83ae461298ec167063d4c6e02a82a52633090412d53178dd6030a91bc327018648dc0cc5315874a0c8a989ceeb064e3c1a988c09114394c3e5598392a61b19dc33d8091053e0a6a985c06101ca025c03a93098dae1b8a983c10b02a94c16193827ca60712c429c8508a5bf01b496f530185a60e0a97ac0db25e94bfe044827ca5fb0d6c1c652fb8d0219dc33d82b7056a4be6167829c943b19dc33d8a1ca5ef1fc43abc7eb0ead4bd606482eea5e703fc17752f180b20512977c73b0dcb1ef437252ed81ea0aa4174529d81fe316616882ee95db023407a82a925392ace3ef876a943b091c16a829c93cf279c50e8c5902522aca4f3c9e7024e04bc57649e794aa04c44f352eb8ade158a974c73b002a4b9e3de86c4a5cb0b4413852e380d604340b052e1895e13bc8fe46cd8d9a1e7296fc2d124114b768e08574a5b718f432d52d98fe21eb63f587ac8fbf1f843ef51f78de2030a5d3c6770cf62d9c33a8bd3174e0d945a847a58f4a1f243fa4ba78cee19ec5b38679176619d45e98ba70c8e152c34c87f10fd61d5c8fb47998fd61e62940c2f70609355e14e8eee8eab0e2433b867b0eaa4b648bc4cdd80ca19dc33d921504ce4a0474747558cea19dc3aa835706ca355a3aac6750cee33741ad8c928da3)) (q (ReplayFast.packedGroup 6 0x3906049830b0cee19ec07180eb01ca03b466e829d004603842438f15264639421b5c3550a9e19dc33c830f2362024c90781e9010e018433a867b01861ba43f386df06d61a4c3b18299053a00c42288e411d0b06546914e4d806e026a720c06101861ba43f386df0cea19dc04e8dfb01562c1a6fdce411c9a17146a047638d26188c33b8679061e46c431585db0cea32fc76485c51bf50dae0498087061619e433b867b1e020a74018824108a23b1491e803b0136395a187c505241e07a4043836b061e3d0c16c82d31d0a4cd2187c5050ec60c3c77b494f8d26348a3b1c36b0a0a0b3c78886011efd0dae1b585051efe0c2c33a867b0ec63cf44a78f469d0b03ac742494f9dee19d433d83270d26253c4a5810101c13cf628287631dee0dac18586750cf63d1c2448f5d01b20c9c79e8f2b266705f40b14eb9819a0bba3b1c5051efe483c0f480870ec603ac0728f112646393a1b5c505241e07a40438f7301da0dac75c8ef726663d0c16c82d3266b3b649278f10a6671414187c30f1efd3ae67b98f7f059e4cca1b5c5051ee603b47bf920f03d2021c18580610cea19ec1b587631dee0b1c06186eb0fd21cdc75c806d1e8e3dcc7bf86750cf60c9c349894f01c203fc999c6071e213ae618586750cf63d1c76c8237058e28d604393048ec7018433b867b0122287414e8ed904820b2c51a436b8a0a3dcc0768f7f241e07a4043830b00c219d433d80cd09260f8c75c8ef7058e030c37787cf0ec60dac1c38e7e86d714147bf82c71ee607a4193869306d60e2430382ef1e213ae606c80d30a0a3dfc90781e9010e0c2c03086750cee19ec50e829d1db200b4118824105963ae4061803b0dd21bb43f387d90da61cb4039826702ce05741c3920d061a3d0a997c0eb08f63502961c47300c20ed41f552a780c20faa917c3991e653e26185922e8d83018424086c11f114a3607580e51c8d3e26030877f07d53dd628281e9010e018466e92c301ca00dc2408435886a030a7a3c3871e853a169198f109b7b09f40308231002608dc1f5933f1db1355e01280e0946f021c0769238946b3ae4061803b086b1bb436b807686172e9c33c86770cf607d40fb8a35061610d49768f48886b28d433c86770cf6344c1858a3503ea07cc33c8677064e39f421a92a71e8d10d60fa843501da28dc18583271e8a100c7a0430b861610d40768a37146a07dc0fa81f3262219e433a8eef1dea39d477e8f011df21a4c6de84cb08063bea51ac43501ca03b406e8a37255607dc0fa81f306164c4433a867b1cfe32fc74283271d4e28d47bb86931aae3dd42658d0c9aaf28dc06e843501ca03b49558a351ee6100c7ae4a35946e07dc185843501ca03b49888cbf03ea39fc19381f31d0a19dc33d85051ece355c7c4816d146a082c9974d57886a03b40fb84031f0128de0fb81f503e60c2c98886790cee19ec51b8d57251a4bb61938d12a5d33e442698e8aa51b19e433b8f491cfa134c6dc4d578cf219d47778e751dfa3c0426986931b7928de0fb81f303ea10d407680e501d60c2c9888cdd1d0a1b941938d571e7a141451b8f189aaf48446ab92759ca61ca47c04d578cea19ec6ab52119cae1ca47c34f3d9efe3ddc3499210946f0c2c988843501ca03b40fb8cdd03ea1b9419381f31d0a042c05d81f124c6036c1da85051ca628dc75f8aed040e4bb2372cf491e8a392c28286e49d0b483471f87291d09337677e8e431df214143948ef6946f018401d823525d20a0a21acba7146e07c4185931124c6078c030927503e607d40fb8f3d19ba030c37587e90e221cdc3c486770cf24adc8d89333251a042c0cf8327086a3d0a999c6790cea19dc7778efd1e024cc63498de6a56f3a0477a8f4102160c9c0cf528d9cfa3a0c73984368de71bcc0615275946e07c4185931124c6078c03081f503ee39fc79e8cbf19ba030c37587e90e6e487a929c69322f1487e1938280a41b3a1c2828e829d4f3e442828ea69e7b3cf416282c71e9d3cf69888eaf1ddd3aae3ec86be99bb19e433b920f1ece4d1466e4ea78cf219dc9064e7f8cf219dc7a08f49236214147a14cbfa586141477e4a37974e28dc65f86790cee07d473f8eab1cfa134c7a185051b7128de65f8ea703e20c2c988926303c601840a581ff146e3bbc7a782c701861bac3f487891d5649d47a14eab83e20c2c98892631d4e078c0308cbf1e9e3bbc16380c301ba036c06a80cf0cf219dc7558452997f07c4185931124c63a9c0f180611d5e030c37787cf0f7632fc5d3921f1e023cf477b521f974e07c4185931124c63a9c0f180611d5e030c37587e90e6e0c9c13e830b01b603541188270a43b16e413b52118cf219d433d8d171a1a14142698e829e7b078c0f981f71cea3bf426986930a0a1552757c2c5268132fe06e80cf0cf219dc2298031197d3aae37687d90efe0eb40188061267e0faa753c483090207dc7c84e7f83ee07d47a44e778dae1e4a739c2c5064e396600982829aaf134c3498d0c9a8301849464cdda3623dda65fc30b01b6035413846c98d923dbc23d8f7e946f3d241008e7c8ec31ba406146e58e523d0a362d347057e3bba2a7c54f05960b34769454f9dce0b247a743bb8cf219d47778ef70d2614146f143b98b8a49f21b6c5c507d50c3e33a86770cf61a4c1938d22861707cc0fb830b03e2078c06d80cf00c2) (ReplayFast.packedGroup 6 0x21c18580610cf219d406186ed0fb21dfc03993111dee355c9888a1d09160ee47a38ef8943b0c2c93c43b985a24c44036848b1df2487496140739286027450e807307711cb68b18f5c877302740f38087059a0184061830b0cf219d472d8091061619e433a86770cf60a74118824122c61ba43f387231d6e00ec12a407381220b3404381e700c2030c37687d90e5a1ba43f386d3061619dc33d83e31c823b64951826904da08c4002830d053a01cc74180d707713906043806101860c2c33c8675076a390472c8e5b81be15b272cc0910dd61fa435e86e90fce1b4c04380610cee19ec14e801d005a08c41208ea300760054039810902ce051472d4e418122018418586790cea19dc33d85c50ada037c14e823107152876166808703ce018406186ed0fb21dfc18586790cea3bdc7648a1d1aaf458c77a4a1d861619e433a85c5258645bc77c4943813a0c2c4a1894fa5261b224a1cf01012228741aa854f03ce021c03080c30dd21f9c36980910616018433c86750cee19ec03b8037007615b472b8ec501be4a1a1b5c30d24510c3e15f82c91d990a0e085830d2569027604e828306d60c3c93f8f48861f250c04381e7064e0c3a4a1c0e501da49d2187cf91058e19dc33c91b11ece120c03080c30dd21f9c36f89431e32181c7c08729061d250e33b867923623e447b38483058e018406186e90fce1b4c37687d90efe1cb44a1806d0dd61fa439b82d1129e4874953494f858e39624a1cf91058e3d9c241830b00c218ac311867b1dbe176c11b85c504de250c1f5830d000e3a1c03a83b982ce058a1b5c09d1f2219dc33c828323623d9c2418093010e3bf450e8edf059617144a783b91e92079c1b5494f813a3bf414180eb1c820b3c78c436b8cee19e48d88d411ecd0a0e04e808706d603ac0728f191ca648cc7a4854d1dfa0c9c14182d122ee3cca141c6750cee19ec69180eb1e320394729854d1dfa02ec7c88edf046e0a0c39c87d90e5a17dc05d806124f91bc676f8f910c56188c33b867b1ece1b962ed86c18b8a34722a6c2cf26450dae04e8f911eee11fc1b58f490a9a495476f454d813a021c0c986750cee19ec3608f1917a6493c2a68b668d830c2c33a867b05a648bc1c143b9861619d433d925086d702747c8847f010e01840f382cd01861bac3f4873706d64c4490f8efc86d702747c8847f010e079c03082cd01861bac3f487371dbe0dac77e832706db08dc141436b813a3e4423f808703ce018416680c306d6180478c436b8dd21f9c36f809d010e0b3c991830f9c9a394a04ec30f013a0db41b583b901ca03b492a86e487730274187836d06d628dc163920f03d2021c03080c30dd21f9c36f83b924aa3c1c3038e4d0dc90ee604e830f06da0dac51b830b05a2355c2ff92331e890dae0f48087064e0dac07280ed24a648421b5d253241e0b1403080c30dd21f9c3c786df0cea19ec1dc836b16d50ee6726921086db027418783b90de20db407580e501da1b941698eae86db0c3c04e83b90de228dc04986790cee037c22983ad057246c490781e9010e018406186ed0fb21dfc1b682d31d0a1b042e28f4e86db28dc0308e7f06da3b4a378c0930cf219dc06f8453075a0ae431191b10c56176c90781e9010e018433a867b064e1bc406180e501da4aac90886931a3e171495046f18cea19dc33d894f0dda1f643bf920f00c23dbc8bc854b07d10ee61878ef1077203ac07280ed0dca48cc75743b9813a3bc433b8679061e46c490781e9010e1bc4742920f010e07a451b82c700c2030c37687d90e5a0ee47698f4fa42e3b42742cf411dae493c78646f1a41e021c0f4809d1de228dc163806101861ba43f3878f0cee19e418791b10616355c7ad836b010e07a4163806101861bc47424f299e820e0c1cc8f288de31bc47a74e85861619d433d8ed31d0a0e0a378c6f10f7a1f4416385c50bf5355e04986790cee355a7adc30b0cea19ec1c38f449e9f48cc7a04ef18cee0c3c04e81e9010e19d433d8327129e3bc407280ed24213bc67738237058a483c0308dfb81861bac3f4873704f9355e24381031aae114a1b5c53d0931027618586750cf602741b59311244e3bba1b5c09d146e483c0f4808706d637ec15c82d7059e39fc7698f070b8a03ac6a04dfb86d6027451b830f061619d433d8e411bf6153c16082cb07063b34742c3991da137ee33c8677012619ec14e803108a2114c24382990c4646c431585db241e07a4043806101861ba43f386df1c9a37ec22e80ab1d0a337633b85f724ca06545824a3784c23d3a1b5c09d1dde3e247808ec9059632fc18780930cf219dc06f8453075a28dc7ba409d861e024c90781e9010e018433c867706d6037c15c8453075a0efc04e931105a232fc7788eeb146e00f40758cdd0ec7030c37487e70dbe026a04ec30f012619e433b836b01be114c01882b90cf61d8c167829b013a03ac0768eafa51a1ca478a409d8cee19e4187809308a60efc227920f03d2021c03086750cf6030c37487e70da63abc3498e850e5202746914e478a72343204ec08700c2030c37487e70dbe065404e86011c8d3a1633f86750cee19ec23780ab1d0a19d433b8b069d5f01847ad803d00ed1d8e3b18f0086d70c3c720836b2622483c04381e900c23abc06186f10f7a1f4478086930bf616e479e4f478c0e3baa79ec06d04ed))) (q (q (ReplayFast.packedGroup 6 0x153498681e70d920f8c9498e811d0e03ec70780e107ee10347534eab8c063dca753c67f08d633dc75392a5061a3b743018ee29d4f3b9c18686791d4e3272743c073061638a2740c10309120382185c0731c7a11fc708806506151b2633d81970cee0244167829d004618ac31185db1c1e3a1c73d86c91db23a0c7bf92a31c7f0c3466b46c98cfe15342358091261a0b3c33b867b053a008c04381e70d92188c31585db250608c413d872d1a3a0ee47778ed0877319fc2358675061a38fc74083b90b8a0d946c34e8b8cee335a68ec67719491cb60438e8b1f0e1cb49a48f6f02163472743c6231c1e18ac2ed86751d0e3b647418f7f25463d747bb4e878cf6065c33b8091059e0a74011930d0a9a021c0f386c901f60384249841f1c1e19e433a8cc318fe127c74383651bcd330e311862b0bb619e47558ee71dae3b7c77185050b7a330a755c6791d56330c65b8f6b25d23dba755c6770a0a3e447b58cd68d931b24941830b1bc639ee0818e5389160382707c67b032e19dc04882cf0d820a726f1c6230c56176c03986790cea384471e8e2722da378c71a4d779f023d9c75f8e531a3b0ed402080e90136005475586e299ef19fc23586790cea19ec9068b0599ee35dc1b28c9c8d8300b40118164861701cc7088e2d1c1e37fc164804101d21d8a0cbc62b0c4619dc33d830b174e079c7518ed3146e4a4c2ed8f411c8217140cb8d1c861701cc1858ba71cf61b040378b051c3e3c8c777c0fb074a320e0c5822524460202582c6790cea19ec1938b051db23a0c7bf830d19061a4c8b18f76960b0c9c33c86770cf62c147778d13160a19e433a856d18fd3bbe2488ec598fe3b146458d17074a3ce263fc505241a0c3476f4b05864e28c2360cba70c4601cc31586770cf6176c3608e1f1da63d0451b806901f617147208d1d032a3c8c5829223230d1b0673d8ba706161b02563cab906c22b1a360c3271462188c31585db0cee19ec36087551da20e9467746c18cee19ec1868e810d823a2a518c6770cf631fa378c327146214143784e7b974e0c2c33c86751dde3b2473a8f01061a39ec1f19163197f19e433a8efd197e33163498cc49cf718ac31186771dea176c7b08cd6946319e433d8c8b18ee341c74383a5044228c40a78e7a9d0f19e433d8c771a1e3b7c1868e8686170c2c5d38a691df301cc33c862b0c4619dc33d8e111c3e38f41938d1322da4a4c2ed86c11c4d29a60bd806b0aab057c00d92cc861701ac7ad926300e619e433a8e131dee3b240328f0108fe05ec185855301863be40398e131d1e01ac33f867d1dfa0eec9669223080e102c2c8918a8aa719e433a86ef0f9e1eec95480731c2605ec77b8f0108fe3a3c77786790cea1a4c28283bb0aa6155453484e708163bea77cd17122f23be21ddcf010c56188c77a85db1ec20eea185c0731c2605ec185417782ee02028bcc0e91c8645be02592c69eb73d6c16282c31da53d6e7ad8eee9f131414799427d84fa003c11b819f1db2141476f4bcf8d262f3a7bacb0f161a0d6c59146c5a68e1b14775407380e62e9a7b0cf010b8a3b227aec693061a33627adc2c91d913d3e07f80e09e8f1dec36946c780c2022c36392c29c833b4c51b86790c56188c33b85db1c823d026a1d2450ef9322e6a18c8a9e8b49dc78f4f298cf219dc5d94f1583ce287475140738cee19e40398bb29bc71a4c2e28de29de33d142448f409a2f19e433a867b064e1a4c68b4ec58cf219dc33d92ed1df9343e33c86750cf6345c68785431a0d3ade33c86750cee4cc2218c3b508613abe02d81409d47079c0f48f489d0b49a40614e7f85864852739c77d0f131fa43c44e5b81220b3c070444f8126113a374c06101861ba43f386d300ee00141c54e5981fe089a720c5c51bc136f6725854d1ddd0c2e06c8162813b030c935815680e7027433c8675061601cc2b64a1d8cf219d48b88f44928703d46ab477f8cf219dc229c09308a51bb633a86770cf6250a039c073013a124451b877f0dda28743038f0c943b0c2c33a80df0cf601cc04e84911e521dfe039809d146e1244245862b0c4619dc3bf8f4524aa3b742ed92c0928749942fb8d228eff01cc2ff8a36877319fc04a846b0cee19ec67d4073813a0c2c33c867500e603b41dc91710a6e4a7a376c48b09223d821dcc09d00e603940768a1d011a03ac4a1877f064e038c18586ed0772355e03682d101c1287633c867522e239421dcc6790cea45c41dc8f86928719e433a91711e291dfe33c867522e239442a68ef88e5b3c042a68e568ddb01cc07680e501d602742458f151ca2153477c83270cee19ec5b346e58e6e1e244a143b987c618ac31186770cf61b9476e40738cf2027433a830b2476027418586790cea01cc238856c80e701cc16281e7013a021c18580610cf219d406186eb0fd21cdc3c483b912861cb2141c1e7010e0a0a1dcc09d061619e433a856d00e60b1404381e700c2030c37587e90e6e1e244a183b900da1bb43ec877f064e037c6de494f819a037c17643b987720f8c03982c5010e079c03080c30dd61fa43c48737064e18ac31185db12864a8c9324943810e39cc21943b980e60b1404381e700c2030c37487e70f1e02741dc830b0cf219d42b6848b1f0d0ee633c867525d61262039c09d00e619e433a830b247501ce04e830b129e250c16681e7013a) (ReplayFast.packedGroup 6 0x30c988827700da3bb40398e1301f21a0433f818b0d920204157804d0096488c0288e5d1c860ba623681c1153909de174871101864c44185855300da1a0496f82b5009603fc040818b1e56030c036931105d20c2c34092df0aa60ad402592cd01fe0204972823105a209dc046820b1aae11c41fb854c8aa703fc16882ec861703fc168830f05dd0ba607f80c3262201b40398e1305d2012c18542e981864c4496f80ff05a21a0417480c326220e94776454d83160b140f380c32622498c33c86750442158c982873b0f7a1c5c3c68f8908624ada174c2b505d10eee0f980e086d300c41f0430f80e60e9470d430b8102062c776427d847e097a0cbc0c9019a15b2061cba7032e030c7a18f07146e09f43038a1c84fb3d242828f2300e6387c36483690d0219e41578b168187065c33c867504fa45c40618f11258a3dfa061c1970cf219d413e917101860c3c1858f2f032e19e433a827d22e2030c2a9830e86db45c4396430b86163c12187c19704fa07dc1dd86e5061e1c44776430f8cf219d48b881f701861cb407c80691905030e18781e7010e3c7c7738f8700ca11cc07780c30dd61fa439b836d1e7201cc1b48e3c86db021c780932b06d90eee33e86790cea45c418781e7010e1a041d583bb0a9a154e185872d031601a48b786c9031603e403480910d0219dc33d86f08a9b021c0f3830f0cfa1a041d583bb0cf219d48b8854d257219e433a91710e5a062c034847f0712079c043916f00ca181c2a98e508e5b01cc933454d85b607dc039862b0c4619dc33d8e17262601a407c894901c21bb424885da87770e2433c867522e23c7c7c3847301de1d7a13ec19700e609f47148f7f1eee1a4c1dd83691e550eee0398e2907761b24795427d84fa01cc2a68a311c6a3ccc1b4c0f900d2024433b867b03161b241b480808a9b09f42a68efd0e230c9c3aa87108a9b09f451843b980e6384c8b68d171c6909f60cb830f03ce021c03986810cfa0e241d5827d1c523b647888f7700d2019490785530772393a1ddc6810cea19ec77b82af064e2ff213ec67d032e1a041d5827d07761534582807322da3adc71a454d81221a0433b867b0532035c06580db0a9a062c36486f1856e0a6c00e80808aa7039c39e454da6661cb21ddc30b07120c3c0f3808700e638f47c880690316483c1dd916f1cad0eee073875e8617024403986770cf6385c07c818b0d920c2c1b4c01d00964bec14d430b80e6491c70b427d8cfa065c34083ab00e625141b4830b1c223b2476f86f104fa345a1b4c67d032e1a041d580c903e6081c1b4872d0d920abc948430b832e251423f854d06162c1439643b980960ee2185c47f0a9a03cc046819705b619e433b867b00d603841dd8ef9064e0c2c13e8d12877701cc70983bb09120c2a2a6c065032e153418781e7010e01cc1b48bfb1c86384c1dd80e7061612242a980c2928b01cc34086790cf638f49958f910d921414645454d80e6385c7668eeb0a9a0c2a3afcee700ca1cf214cc0910d0219dc33d924105311b9618786750cee19ec7668eeb26263d1478f89451a4633bc34983610dca3c643f4872b25264afc7864369832e2fec34082b30cf23b2477e8e750a0a0c345f5427d864e19e433a9171061e079c340867b0a0a3b7c032827d0fd21cac3af836918fe3ccc90a86c906c20abc5fe4c7f864e1c4633b867b19dd0da603486790cea45c418781e70d0219f41c483ab06d2062c0b18c7e84fb021c388873704f92fee19381970d0219dc33d82b317f5153619386790cea45c403986810cf6385c78c85050a9a1b24645c2af17ed2c1602591888ddf1bbc0614a318a0a322a378cb051dbd0c2e032830f03ce0c2c3788327046e2c147c0847314612c16185804b0a0a46242a64a31810e3c640778dfa8de3012c0348efd0a0a15341dcc18b258d0c2e340867f056611ac185832707711b2602791888a9b1a0433e83ab19150ee633d8bf2861719e433a867b1dfa14145824197974e065c0398e1f1e46062c1d28318832f0ee403981971c523dfc2068f7b080e3aaa0cbc19703ee1b241dc83e3032e078c378930d0a9a0c2c203872d80e619e433a8e111c0e38f48b68e35061a3312185c3e3010e18ac311830b081a174c75346f18de20c9c7628a308de33c047648e75061a32fa1dcc19707723d0c720850503ee3d221dcc623032e18ac2ed86770e5a065c0fb86c90772065c06480db01aa033c33b867b0de2378c1dd841f053a330c00e8c7f1916082c04043b98c46065c31585db0cee0ee4396ced91efe4a8c0f98e3f1d050ee60cb81f70c461b240cb862b0bb64a0c04380db019e19fc33b867b0de20eec986854d053a11ac67b823102161cb46bb8d1d0a0a0ee46798c8a8d9307cc0cb43bb87763bf20cbc0730cfe19d433b867b032e02442a682cf053a008c3648e931c163a3474f80fb01c236f49498e81081a0fdc74c846b1d3a1a4c2df8d869b7b1b2474f8e8d1d2618ac31185db1d2a17147078e71061a3a2a364c67b032e19dc04882cf053a008c03986c91c3e28dc07d80e11b7a0f8c2068ef10c063d326dec19704f61b246de930d1d620104769806525a628dc7a180870a9e19ec33b8091059e0a741188f41076a17147078e7d0216079400a86bd0fd21bac3be80c324f603a450e8f488d93021c33d81970cee0244167829d0046)) (q (ReplayFast.packedGroup 6 0x8aa7b9c1eb061a05527b7c10f03e2072c0da4f6b81d2010c04d4f67836a06e408e851e9ec31b4c03b4f5d83ba1a3a7adc1f504593d3608182ec9e9300ec03b4a1d8b5228727a2c5030ac93d0e245856a9e831a442b64f398d621a3a799d33704493cbe04482c5246d3cae90c82688e770c3439d870304cd3c8e714826888c7118c0ef80ae9e3f0b4c1cc8f1087470ea41d1868e9e3312bc28346c38daa1b0c12a4edd83ea0df2135cedd04d53c4608182ee9d0308dc1618e809e1b00dc03a4f078b0608b2726c0591c9a1f3a782c0371e0301d477ed30901313bee0e080989df3166c2d743bb80d60eea77bc39d1deb0b4c9794ef18b0608aa0ccc327058a1b9439a8199001e4bfa0ccc32703ce0662777c2d305dd0dc61b880e09ddb17d4122859b04bd3bae16982031cf53b9e1d783e89dc712441fc4edf8b3617d276ed28507dd3b66372819a9c8300dc0728e409daf0bdc1944ed3a5aa479c1944ecd819603241be4ec983160c62762c3030e8a1da41c64ebf8e0609ba75bd1a500293ac6156868e9d57134c0ac4ea7897a04da74ed1bb04b53a661018564877b0ef41fc4e93864a0df2745c5b907f13a1e36b80769d0b16343474e838da63a0639a827e9cff013c9234e7d875e0faa73ac48907f139c63c784989cbb015407982ad03ba02b272bc3d922ce16ba728c1ff02c5393601681469c971b5c03d4e4181324bbc13f43c38ede0e3a1e0c3c3078218d271fc667063538f6355917e8c3708d430d827e9c7303e471ac183009a491a718c7bf0ae538b61368e29a50a0faa713c0872471388e00f918c8ec702143b1438b80ca0e2a25ac0651d0912ce25984b49c3f022c99746c788f61b1a35dc0670d75386e07684988863022c218428385920a0a3f7c067257d1fae23e927a8fd3021498547e78c6e46623f0c0ff22f91f660378e808faf021472647d385864a6a3e8c07322d91f3e02c825a8f9b19ec8da47c980d6468a3e3c637230501de030807680f3018403c407580c201d20ccc0870331099e03282668137021404d427f811209fa0cdc0870335067e043819e87db019c1f643eb80ce0faa219c08b08650fa603383e887e3019c1f843ef80ce0fba135c06504d509be032826e84d30194134426d80ca09b20acc06302b1055e031815682ab018c0aa4099810a026221bc08b086d0676043819c82ef01ac0bb43b982fa0ee23d1c7e10fad1e1e3f087a28ea31f843a8471b8fd61c6a35fc7d90d7d1be63ec86f88ec31f9c3b046b98fce1ae23b8c7e70f0d1dbe3b8876e8ebb1dc43ae474b8ee21d2a390c7710e411c363b8870c8f7f1f243e347b18f921ec23cec7c90f391c7e3e4871e8c2f1fbc30b47658eca1efa3cac7650f291de63b287788f7b1ef43e847bb8f7a1f323d4c7cf0f751dd63e787a88d7b1fa435e47258fd21dd2361c7e90e49185e3e98616802b1b0c00a46bf8d7e005235ec6bd00291ae635c80149c2f019473f4e138216018c9264e1181e2012c9234e0f80da4b92705c0692599381e0fa92c89c0702448e54dff8c6e46fa339c6370ce537ee31b918e9bcf02448dc4de38c6e4642225c093089502c604680b08b6318e42d8444d81261132228c09308a117c633b85f084eb01b413a427380da09ca14ec09105390a560488294852f024414b429b81220a6a354c6750d511a9e33a86a68d4719d4351433f8cf60cfa350c6750d411a9633a86a48cd718dc33545218cf21482291c6790a45149633c85248a3f19e428f416580d60592057c08d015d02b604680ac81670234059415f80d6057a2d7c6390b5d16de31c85b68b6718e42d945b58c7216d22f9c6770be517d633b85f48bdf19dc2f7466d8c6e19b2338c6370ce119be31b866e868b19ec1a243418cf60d0219ec67b067936f6047915a836f023c0db41b5811e06d20ddc08f0375149e33c852685d302441744d8780e64aea13cc06d04f135de0398e3c9a4701cc71a4d1d80e638c268bc0731c5933de0398e2899e701cc7134cef80e6388a66ec0731c2d33160398e12998701cc7084cbf80e6381a645c0731c05320e0398dfe98ff01cc7054bfd80e6387a5fdc0731c712e9e356868e960f01ac02592cc82bb01ac0f9817d02b92c160f98a3180d605d49154a1d8b4e00ca4a4c6b70d1d25160f9816380d6058a3afc06b03e605ec0ae461b8c361ce22aac06b03e605ec2aa4755809603c4034925c8e77079c032830d260d1cde2c1906685030224140473183ae014c0a4472783ee160411343f980de0fe238bc5810e2307dc2b5470f83d648a2378d23301011bb65d386790cea19dc37886ed0cea19dc0ca8cdd160d1bc66f385f71bc11bae02791b282ef01340bb46e58fce1c3a04bc08501ce010404b461b8fb21c9c12a4553802a4b9c398427180da00b4138454d856a03d4177436d805e0f82185c08f03fa39ea174c6770cf64be2040c08103262e9a13bc0731c3502060408ba6818701b4904408184ee3c8c13b80c3061601cc70f80f9262201b4340867f03161b2404082af009a012c91180511cca0ba4725430b80e6387c07c931100da1a0496f8553056a012c040818b1e4509de185871106da03e4061827700da1a0433e83ab0316020400e806d0c3618ac311867d063e09d42f3866b081617421dcc06d264d0db613b80c3262201cc70b86790cea38f41b683b88617) (q (ReplayFast.packedGroup 6 0x4dbe15e838a8d771aec134536d86920cfa9b5c23326d30b2c134536787d603041344e8789323a1c3c953658eee1e2a9b1c5cd26614d8622e935f877e112a9acc519240147fe8ff9256a69f0d2c8b251e58a0a067a8d5c1e502160562822c06303da47da1e4c3c90c6940e628d858ea06b0b0c13749e38232059242bc857206a278c0978ae8a06b049c0988a5090af2864557812918a92016402882302622042423d035108e04bc42b50358252049c4704f2b8f560712776c6550d4139d635a91aa936310a473a842c93371844309935892d707d495c493f8c7a1962499c44108d9230e2cc88c2923b166c14385f092331a1421d846a92270d4405582b2921b0f541ee803286db006c1b648ff86c20e3a477c093011a006404882b51dda229244dc0930122226c76f88a491d7194c472c6b30cd923567958076918f04a49ae48c38bca16ba45cc093011e14b429148b58052495a455c3010c692226049808d1111223e04680270032023c0a281e090fb14cc235484b8fba4562422c5650d4d204e294881290132024455887d109622e49a9884491131284235484585f6190c4618845111213844634889916a04c4439c30510b71d2c3f2865c90970e941a68841811a0244159481d85ea0c1240bc7dd0e8a4b52409c093011e15642914809a69e0c5c404834f0436205c4398317069e086c04680270032023c0a281e10a6614b444782f510262074499893f104304bc18293551055204e4108813112920869408889025e2032409c813104204bc4b54813901a1d243ce87430e9a0244047881312fe20ae2768827895e130240bc08d004e006404788ff102e235448e82f7104e0c143a4879d028a24340f084ed0a5a13042578918904f04bc486481385f62102404c317101220ac47f881711aa243417b83050e921e749ae89129013202442588130262209a425c129024e2392404c809109604bc42d482b9056009c18b8019027e4d3c048808f104e24cc47282fb060a1d0c3a6897f1083193c0a788ef062520ae420882b10f920c64cd816d061a4122415c027062e006409f80d10052495c9a7882b11d620c24cdcf9902da418a475c2fb0122023c47583050e8626c4477814f061a266c0ca904491df40e4193903491d7023c47788eb032a053c81a49b185f61d34958832b032a266c41ac64f23c920c617d808f102620c418281950e8640d482292b1061a0caa415c027062e006409f80d1018a491c9a780cf0126023c9af85230a4a14dc255882b0ab20e1c40682fb26b623ac4d8830506ca1d2481e8f990f3a05b4260482b85f620d443983050e921e7494284c109da20aa41ac83526b626829afc0cf018a14a4113535d895a138c260535b8c9e053c271812909ae4754260535989824d5e18293558e961e7a9a9c213063d4d4600c802904b54d3e067802702c94d361a6808d0032024401491ad2693456c15a517988f645e29a3c0190052097a367c6430d9d47668ec87f2a67b1d2c99e46cf8626197436787e4a68b00dc03a93090fad47be32182fb06ae47ba9a0c6cd09814cfe06880c505d94cf63f2865aa6770b44998533780ae02c2126c24d049e18d299ac7ad0f8615d2999c089057647da998c23f04e54cbe2b5932b819212a2993c47b076a0fc47398436a647040c254531380ca08cc35c530d88fe0ed42e283f0a6170b240f7928ea60f03d415080b0a60b191434b52fb81fe07d407052f981fe4bbe0fb80e0a5db0b3c14f92eb84820a52974c1f505a60e741be52e781f239fa3f6c7ed0fb54b9695c80e1011e46ba969c0370fd14b367e9816d1f754b2696c8508a58f0c6433752c5820203cc7e852c1806e026295fc505086d4aee169837c9d4f011c75352b981220b5c07052b7897a13ca37bc4bd0dee01d2955c10702163ef237bc6f7026d4aa62be81df04554a9e08d92008d7b1af436a409d80c60272952c05d00654a8e35686a0a5430aec11a827ea53f120c2de83eaa53707e408a8164a52707ec19c82d706f90bc607a80b085d70bc406582eaa52347443b5528d83b61a3a943c4fd0ce54a1625684df098149fe2a1927da5ae49ee2ba87bf0fe949e6359868e8287052400d8142a4ef03dc25452758d6649ae18b866ea4d319ac933c6250b61498e29e85748a1f152c287525d895a1e6425f525386b60cb2928c1ab03c1493e35a8590a49b1d648e89280a4830a341a151fd89c247f291ec59b0bdd48e629584410a3d48ce2969232a46f1f0c2b9523383561482917c59f0065142e29e850aa3e7021c04591a3095e47cc3d7522b8c7a1972914c2d70705489e3928790a43f1f7432e521d8b3e1674019521989d612fc1e5846f092a15ea90bc3490d1d4856559838ea423086410480e0a41f04c40e3520d86aa0e3a904d2b10e31472e14685f0a37f0a3419e51b985ee0cba8dac241052d46ce34f833ea34f021c04281c486630bec1b28330a34712bc286519980ca1e0c9449221251e002c1345191811a03cc070518f8036096a8c6c52b0a49461e02b80aea307113c22983bf045d45fe02c825e9de30404778517d8dc21df28bcc3b522df0fac8b6cf4700ed394e0fb81011ca5458e03184d30fd6469c0ac515b8c72097a833c03d1f2303ac03b4f898b4217ba7c3c0e700861d8a7c0c03d07d63d1c03a4f7fa05a17148104f7b809602ba7bbcde30ce6) (ReplayFast.packedGroup 6 0xa72a37c02d005e0a7406f8452a8a3036c06e9450a8db07ec1c152378f5a48daa35c193237151a6017801f0289128e25180e0a8cf04bc1824f398c6e3ce2a32c2dd07254c3e987865ca8c713946c75461825e4b826e5c4df1b95517e3a286150605517632483610d2d516e10280e0a43314cc3ee87e30f321efc90c54598d5e1a828f3d1e71dad515e1ad92db23b63b5aa2ad28123ea4b6aa29c6550bb5093e12782410b61514614e803108a5370e2708dc2a89f47a434b544d87b2230aa25c3cb0b5d51260fc8115036d511e32e930b8fba1d143cc930aa88b094c1e585b4a8873ed432f54418e8e2072a12c373284950fe2f1859928794e2e322938aa87b194c2e8543b8bee3542a1cd0610c0e4162a1bc5f71b5d27ae098812f13d517662ec87dca86704c4a19543580ba097aa19c81d25220e4aa18c3931566196a8fec4ad23f950be8ee87c0a85b007c12f542b8c321a3aa14c02301ae0a72a13c2e7056d509635786a6a4f318dc93c542381b608b28e0d1c10cbd50868dc91e725a9507e2bd860d07251fb63f6865ca4fb150c26f835b24f950760989284a837179c2e95419894213e42c851fd826247f2a0bc3d90b6947f632091fca82b0174237423b84764562a09c79f28231d2c40e540fa42a4562a06c3df04b216d2a05d05320c21a4c82e53058bee4c12a04c1f101c1501e8e8881ca80b0f7c23754038b82481aa00c2cf05dd4ffe40b865ca7fb13149aa8308a7f3106c9fc53fb848e0b5414e53f9880617529fbc4050bb617aa9fac6510d494fce0878146a7d31394525535b83e208aa997d2f70d2d4c2e26086150609319627584df18c93a1e0768e869e5f079c797400781da001a97dc0652615458e245932e8fa307b48b1473b85921cea363c0ed0d8d026e08487d08083010404d51e583d24792499c52b12654aa60748098a27f07dc9544f0585a64bea778c4ad26b5143e258850e9d3f03a47824a35858a28d2218c47b08611fbe16387ee8fd7019c3f5443788e610da6f3c1fd1bcd3a5e299913e911314bc4444e9586c247c2747c1f71de1118e07984628faf03943eb47cd868e1f323e3c6b10f8d3a3604386770cf2022c74b91b11d2a022474793111d1a3a7c315862327d14fc633c867b037600bc33b81b901ba114c0fd8080804b0354034806f19e619e406c8675004a15b4691535983fa4d62199c2d706654e8635593a0a3c31aac8f053ef8b8a1aea9f6c1ab0a4218cc8d753eb810e02248dc53e98b8a176c44f53e7a3a60c129f2c1c7026226329f1d1a313194f86314833ca7bf1b348ae53dd8bbe196a9edc7df0cb54f66097935ca7af0b4479e53d5805a006c12f53d3847e09d29e8c59b0b614f3e07b80b28d773e0435d5035846e40d29e6c059028d4f2e07d82eea6b304749ac53c984660b241334f7b81e23dea9e3c5a50065481e31e92070d2910de1d88436a78b0e1c1c28347235d4f0e08e851d24014f062d3843f0bdd4efe14682aea77b015c0565227808603a423a83af244e3b9c3be92890e4a1e4c1e684ed0931489e02180e909c6139c1e692270931369627184e709d236924cec2271cea08924c2c99d130a13944bd499d89d613844ce53698b8a4da29ddc1cd015d4ee625784bea76f1a548b0865ca76b15fc7a24de78a3606da199c3331bcd20f6442883d026221ba9d9c4bb0c694ec6098897aa75f0c3448753ad876a10ca71fc1ed09a6055a3fdc7fb0da50e9e1d38e3e8fa300fc0e08136804b14dc06c80d500d601a401280210cf232fc3bf920309a61f444cb47658aa21d9438353ab8bee0d8498253a98c8219729d3c65b23ea0c129d2c0eb057a1d8404e86d3000601d29d1c23707154a561619294a7431944335539f90b64a029cec021002e059c0a2423b8fba1d1440e4239847608e430b53998f024a248d2928f0012055a9cbc5990b614dd63c4872aa46b0b241b545d98e8a0c222eac5d90c4a17523fdc7fb0ec145be31e8694a28b11042f7513f815611ba879c39b04593ed63ee874506053b1606a80c71d893e06009800522dd3b160b3822c9bff19446ff4579807a01d40a9c3cf0e4a1b520a8c15109fe054a1f3c14f212105460a8849500de01a41f3842a87cb0bd47624265875e3e020a8c15104ca15e41f286ab0cd60f9e2f4889687cb036406a856a84cb036406a939682a7222c9ba889082a34e642bc806b1f6a42440a8831726f105462bc806f1f6a450c03690c700d642448a2888b1f42035c06a805f0ff621d40a98151061a44ec1c286510d5619ac9c185e7082243cc44e913f057a03ac13283e707ca00f491a539b8e4a0f327dac88b1122137c4424fa180de01ac0348fb71f42133c7da53998af24e64894806f222a01ac84184cf11154e6606c80d527321aac2b5539981b2035433793978ca215aa9cac26f0e0605629c9c22d069e089a9c8d1150b8a44c29c7c06f00da194c2ec538d9c621a629c5c5f70d2938c671887f4a7130e349c3c76f0fed4e163a283048af313fc26e880b1116224444285790f861e649b9886ea707035c06382ee900b211c40253818aca1a92497c92f11ae04bc40c537f8a5a1a3a9bed35525014dee1868814a6f3202c445814f10e94dde2cc85d6a6eb21d4405886f110a4756256937323aa473a9b9c12f25094d263459348a6e3007492b40078db21e041f4800700e9))))) (q (q (q (ReplayFast.packedGroup 6 0x5636049958cab33080c19f555f8352557aacbc56b0a45565616785f0a5ef166c2d892f72b2701742d752a980864aa214dc241053554ce31882432a6556460fc811502bd563e0fd9200a31f00b48c7558d877e00caac5c10702ad562616b829ca45b00c40168679240248b406e94d18efe02021e3c3c70895375e2cd85f09b7753446dd85431bad1d1e3a383029a4b0b6413941a1834207cc08f4cdf9a4a0d5c66f558786b60e3aa62c52d2989561687f91290d2644b2a62c4b903525314a878524a98b14b4ab28521089a06a48d054c1a98a53046cf5575834a148264ad5751929560e01c8074ab032d545b5835716f94d2e88d934b16814ede06580c907054bde2cd85f5263216c288dc36106ca2d5a678c63d276d3256678836519294276890911b217a43fc8898fab225a427416585c503ce1b1a6d9c35b0d324bdc19649c5897e4ee42568db2937327144dc8539135955fe4c984df135955f60f08205240155ee055887ca65f0d6c997832caaf30d6c1b08c7494cb14e4532557780b60512671cb2d09c22cba643cce306ca321aabac36106b63202ab9c5311e7155c608881130c69545e33695170cd555be09787c4aadb033406e822ca8b70844a2d556b83ea0e0aab4c53308d9559e7dc92d3205d5596296851ea3cf4b541ad91e6927b24f42a18934aac7205c96d51e9a3d25172ab0c35b2609557e25c85209b2f166c8e5437184060e121b7c36f06e1362e6c58db309c2365a6c8c491085529866c884e109de29826c8cd9109d22952871d0e32242181c896555d819603241c25551aaa216429d2c2d3070943a61b0838c9f6343a48458fb1218a418c03181ed02d24e92aadd3870d2d556632995588f5312c43d455598d6213e4aabc5e70cd54b26323854b09624b2434a526b8d6213f4935555586960dec0d1833ea99312bca64555389fa0c62aa8c55b2421531625794c4a78f0de435144a5894a127407045a38b464f1a3d2c647029e3a543d284d6aa9f185428447ed8c7a1fb26c5c4e509d6362aaa6c4e509d63042aa5c6410c8632da90fc643243d552627784e114b51ea632787a8aa8f4d5426147a9829e1ea2a69c4b10f53534c28446ef8dde1ea42a855458c8e12c42a592c90d31519e17a9466aa870bd432787a2aa8349ec34c51e9a3d25292a11c0cb284554fe355934eaa7b0e3ca9dd291060954e63a28708a9a7534c26b5537891e1592251c49b0945539e32894e6aa6b14e42ba5357825e4d5aa99c5af00ba096aa98c4ff2a5f17a49d0552d81be21163578844aa5704640b055298caa1a8aa93c101045a03742545525a9a6454a91bd2370a0d548e247844eaa43121c227551fa44a1df2a8ec4ff062e378aa8dc543271554662969278aa2f13fc18c51cf896214e48e754f3a9e61492a8ad1af05ae07d41c25513805a00c425d54ab825e52aaa70c03129c15446066856aaa1f123c226482b825e20aaa86c4ef2975542e35c8773079d54262cc85b2aa0f14dc35251fb89c235aa38ac64323f64ee200ac7150029470e8e1865caa0b0f5c2da5157897e1e7c3ce874b0fc6455aa81c6430c7e32baa02c533014e5012a80c6490d2d53fe299801f014e0f7ca3e54e1805a12eca7054fda9da0cf2a7dc54323a953e608080a08e1f420485e8fab21c6416c87f82c9061a05a4075870e9b9f18f46e754f7a60614e491b54f5891e52a2a79c48f0ad553c619f8341012253b2a77c08f01220d02a76c2fd05fe00caa75c08f011a0782a08d41129c953a60f080f3045951f6a3e846ca9cf1aac96354e58d5e0dcc35254e3877e1132a70c6390cf60bf42cf8634a2df178c3384e318a861394718916ea9bf064c19f5389a7121a5aa6ed45d06c24e22903c54309ca481aa6dc1930a19536627f8dfa8f8b137c3e254d78a8615d2a6ac3bf08a1534e3c387aea9531aaca5445d98bb2197aa3bc53d28ed53462a5853d1b89373e31f86411b9d533e318833ca7cf4b7432e41c785ea049c9f381c6a99b048440e54cb89ca3642a64c4b118211b2e365865a927f470c49f54c786c20f92a62c4b11b25530e3468531036e46baa60c4ad1b75028629980a0a907520c32c54bf825e13029a7c67b269d487e17a87d5243d52f62a58dbea97704bca2354b98a723732a5bc01f248d52d607980ac944304a451054b38c3218742e844c5a6ae1312a58c5430d294ff612983cb27f952be17a864d0c2d48be2db85b107be48baa31d4631b4131462728c50a827504c94254ad81b608927dacfb522b152ae9ab93d88e1b053c3cf870d02e152a632886a0a94f138465c54a585ea0c0a9f6c52d06964fb21e4c3c70791528e1a39278a94313842758dbea93f12ac261549d89d6526e0989446a9330154057549789c22b6a571c4e515c5523617a948c9ab713946ad549585ba0abaa49c4eb288d52462438590a88f266ca23544186c251028fac81d23ea1962a47c131133651faa46c2530605522e25c81b30a41504631487cc9bdb04c4a0847c58a861f126e5cdcb1bd952261e2848d08990f0e1e187f6a7c34f84352548789c22bd27dac2f51f69485e33d9216a90b0e949238276a9071f743d69152a90317ac211547f8bb219722b9c6950bfe15caa3ec453090e11baa3dc0dd070951e60178452a8ef150c6da5475869a49e2a07c357281d4fd635593f4a8e706548dc5471859e) (ReplayFast.packedGroup 6 0x22440358069120208e40c884d10a8e1b3c3f6c83910760542367c4e72b69151e0358069032226a4414866f0d663b12268c06b00d20644268882909e256d2268c06b00d2064427295b5107644a211cc90101b203542b5889100de01b403588ad0a8e18f4401922b0fb6457c3f6854325ae3e848a190c72122410c36782c909a2500c08381eb02d2055411c8ebe8fdb151c456880324561f743cc863d1122240406c80d50ad6031c47387ed137225ec4908829025e089c9cf84c1037e12ac491492192f648ac3f2876f0fc61efc3ee879900de01a42bd9447092a4ec4212885d0796084c25f89570956561c49147ed80de01b403580692286431c8488fb720d633c43f6940309060fbc08381eb02d21e048d28156900726142a3c891115a151c445854309be05444c74547915a240406c80d50ad60edc448806b1006239c4d481510a8e25ec49c8829025e248482049399002035c06a80c700da01ac034927505de0e1448a8fb092430354063806d105208b4097839b20c64ebc8244803912201bc036806b00be150c0a88fa12286431c8489043100600e40b48107131e134432385430aea1f0c3e0879922be08e48de92d7075e3adc7b94901920226b447b8121076e224401080172afe264c0a38145250a1e7c3ce874b0fc626b406c80d50ad6035c940894b06964ea44eb815124ea26e41c29233035618cc19f490181b203542b588910042005c0a2888b0a8605444df818522510edeaea83b7130a0edc4df89a891b74e1cac343b78c4a224446d83b702a223d44808927131e15d43e187450f32529449091bc926b18a431381ab24660d2c8d949218796094c2da89ca9203236c1db815113510ede1db88db1202224406b80d500de01b449089a90ca2194c1c28929134626b41b0893521fe44d486286630b8244f249ac3b701aa031c27f822c9243248446d88a69243224432895d2920322444b281510ca2259c2a1895691b70edc49088db0c7618944ab89011f6a094c32e87dd0f32254c8de83cb0b6a257a491c85d246624d2490c63b112219743f2876f07261f8c3df860d0af524564ab8361121d241e2f8827b237123ee88285c521f521ce1a5833e90d3120c1198e28909b031c06a822c8d9f01b403590c7061a42422ddc7570b7515060ca9302876f0edc44895d90c7626149f343b790de2244aec83b70a821b3c445481582622072367c63b09ca19743ee86cf110a1e64942821310791b3e36784e509e220a2367c5370c7619743ee87450f3221a44398907122a205442688fb0d9d2456402881c920f243c414885d05ea1b3a439c63b0c52035401081b70f9a21cc17b890710521b3c42e49078a72241c48a48698d5e0d3c4348921121e14e448a49218d5e18ec1a78869120e20a44cb946112f5241e29c814f105921ce49a8539127121a630c802526fd16ee17b832a8a830edc0f6886f1122576431d89b90a8226b4434893d05ee241c41d84f10b7621ca483c2f70a0618ec0b389850cba21cc3ee81072b164ec43ab86ff248a066c967890e90d322442a089b90a6e21bcaec863b0c4e48cc42e892905ea4ec44c288728d9f13c4adc45419122150caec84e510de18949d487dd0e8a1e642a0894b25aa094c4c991bd079616d44e74541abb2224427293a90fba1e642a189b90a6e21bc313923310d2150494289928a8304c44c943b791220edcae995d910de0edc2a0890e8b7704bc4bd4541935a26e429b863b0c4e0bd44c2865d0d9e1f741b28745127a48cc42e93b110390ede445865510de2244aec863b09ca15042dd892105ea4ea436787db0e9a0c541db84ad13150ede16487a109b208e430b83b71e4516ee44885392bb2139429b886f0c76577432e87db0e9a1e8426c85bb05ea0c542e1921e8b7718ec272865d0fb61e8426c87dd0f3201b4035891511f6241c2dd9072920f18eca0e45bb80da01ac30b85bb20ea248c20d8415238e241aa0ec5c30c2d23ee31382f711f648cc426941d121157762568884abb712b426a54038b8a500aaecd5d5114d575e44895d101b203542b589a9137e263c010801710720514280812f20d5575644895d502a126e644889b90a8614f44cb483b9076150c41455d58ca2222cae9c543115957464eb8543135124a648785431251573e27593e6ab9b01bc03690b709a642fa989cfa30b8a3e9a7b0c03b26263d8235ec6bd00ed4d069a08658ab970bec1ab8310a4bb49743ee51bf869246faae4d1cb051a533a4dfc985131e137c4df45538466154c9e454198a5e5062003c475000d55a60559568a77f0d249df404181ce010289fc0f3227d557e296955ea45b19ec9165273859a49ca418c16910614a361a7928ca733018c9cc55c7808a57161d795c3897a0f42714c5c51c524da2ae0c075000a09a2adfc2e705ca03829abd3d905ee4d5aadec131250147e627e866ea3a747e48e99280ab77088cadb5215a42a196aadcc12710e556de1bb837501c154eea9d9586ab6b416c7d58169210156ce15b82b505ca0a72ad8c53d23e1509e04f9426ab5f565417655ad811a024c23655ab811e024c29255a98c4e18a408f55a781e202c2ad2c1f52451568e2cf82570b61093e127829cab4307c49004d59835204ec0f04cdf99be3562acfc033034e53c2a27c35b289e4b52acec4f11abd566e34990a4a21f43e48868693221d)) (q (ReplayFast.packedGroup 6 0x9f2b06c5011e61580e0eb9602ac1752745dc56099f263da42e28ee0ac0f01741f0534581ca4d12b02c63706463922b01c053028d524602b8639292158063c887898f1210caa48c3bf29210da631c801d06d157fe16586e8abfb18dc1918e60abf727bc4fa813113b157e631b95f9172613845df55f98c6e137c2728b9aab2f2e545e384e11745554eaa985bf0b823db2aa9cee50b7a3b52a99c63706463862575c45929112ade04e9399156300441f44a218cd6554c33649e593ca2bac0978ab093d727ac5108ab69a7b54cc12e4c7986b60d8463c4d358ad2565c0704d05823606d265accb51a0a0d5c69a4d0d9a1a32f41ab8d3c93430fec2d74987a0264b4c7d5497f92fe138427589a092ff25fc2728986abef12b427084c0a3b745648ed9154abeb13bca2355f38a622e9a835d06b1d29565e06980cf0126023cacb55f1a3be1432af7d2570ba557b631486310ba127364e695df13a957ae12982b0aa770bdca9d55e987b256b2945c06701d24a2a6a1c34706811fae3f58d4323c9579e32a85a10ba1579617782b0abc700c40178300a8530ad415b94291cb557861a482a105a646bc0fd80e0974f19d45d355df8122024c76f55dd851a0d249df95ab856a03d4057555b86b6556cac34a138c7256aa4eeca13144a04c44ee55d9887617ba9f3c13114f94e765c7863717524e7427593e6abaf146c8c955d181da03ac78955c59aae174a9ced39d2ba20854ae255d58c864cf4a5255d388ba461aae8c63918c157165c78131150d56ae154825cab4f1dec3d355999e5a489c793557f9e8e1ff2a8cc2332a0f0af413454e99e8e01e2a71c56f095152563bd8772a2e711d48b987fca92311741f0541d88c2461aa08c3fb080a3d5aa01c1eb2b154fbe07f82b6a7cf18e46df53b181da4d0a90ac64324294ebe31b831d1e492ad6577812f15694e7e0a5819094bb13bc52e539d8c6e27dc5c784ef17514e1e02395c48c3f1a2430f80d32b561592842d0c1210a0c348814e5983e239629c2c1f703e250429b9c37323c14d962d085f0a63b0d5c8aa838d04f65252769c2f71da54c0e1448342a59f03e4113527783fa5662937c6550ba53e7e030806300ce3e7a011c0310052008c00e834b29f947163208539238947662948531036d475e34682b2a3670ec42199365079d450e02595a6a1e753441df80808e2b13ac38a50c7a37a12b48eb50c586ca0bec1944e2d8dc201026a9c5c1059238b2676cd5319da0d94648509189064fba0a9c03d0762054c83ac0e500ed1b468aa83570da141ce35795b70d4941ae9c388fea0c704042c850499f963f047e6848304660ebc7145043978e40fe2ef8bc2916b22d407050378216055a7dbc10b03353ec60b3815e9f43123c9af4f5d8a0606da126c24d1c053c8e9f88c7e9d7f0b243b04eb7876a11ec1f54eab890e538a54ec20102c5275e04480871fc5274e3bc86e6939f013c2d7825e93970d44ab949b981f207cc11649ad8b32178c2d849a3848e0b5492b49978186013c0659246932707cca74498b81f208b24c2c48d078a0fe24c0c00d00260e2a4b3c3bf2a1d2596220918c92bf14a42ac852092af04bc9c249538aae524428f494b902a2a72366c6cd275124f6247844a8f6f15440cd92450f6d24e633b92789253112428f492380ba5632490c45924ed2456270925d245524062e285bf222d23de1488285163d235e0f8808f020249ba42ec1f1036921360ef8f5c908f4cb43c6483b83a606da21ac061086920de0f684cb2b1520b62408ee6903311d42678ee68ffb11ec1da83e88fdb04546f346f7890e11649e780af003e01549df844c8b7700e437b43b383ca055a189c39f072e1a3a11cc1ed1d5504b607b848708b202bc00f844a824716ec3b44015911603641db8015024605443558e3d0a6e1a9406a80c721e5048e426889110ea04b4091814f002a0364036823906e60c7c11ed0bd061a43fa096c4e509ce20e2091c01500d60c7c840401590ea193c06c83b71122035c06a805f09ba14040a886ab0a6e151429c86a506aa20640a783130ffa2384256882d06fa235c3f682fb0e9e1f543ab8799250a46f4096812902460ecc1958329033608f400a482d876e03540638836862720640a786ab076e054429b86a506aa224429c864f05ea0c4c3a787450f324dcc4c0881d076e1aac0a885370d4a03540638847105a24bc41bd4e5045920b6296802501ae0354192837d069e49e240cc151112214e4012882d109a20641a795189047200c940481990462044402941290074d5494247ed8d5e1a94a72835511ae0bec18944d186aa541a11cc8111072206417b84e50c824ea43ee87450f324b544118253095a46f43ea83cb0b2616d441b40d98472036426884dd11224ea4456854309ba4b72367c2c30c35175e2d091ca89a308e406c84d1135a13744ab922b0fca1dbc48a838e89a308e406c88e70cae140426e897b288e4ec4109885c81b3222c44880d911ea23dc2a1815081b31b3c2688239076e2244037806d00d61fb432782f5029e03640a88543132612b40979373207640fc81b87970cd2185c2c985c30bae274a06cc4d10fda053c06c80d50ad6224403595d1263a420a3f6c4d102ce575c448892902a11b3e9ce84d08a8f191c8ec92d689a3134411c84ff114d13463f688908473036406a856b076e) (q (ReplayFast.packedGroup 6 0x84013815504963e54966840308123f447eb8f052c3d3d3e9e48fbb020a07ac0aa824b1f2a4b3420184091fa23f5c6d0961f1d174f247dd8063267204140178f4f05a20b4c1678fd91f823f247e181eb01123a2c94782491fa2100c2028fd70b7e40d491084070e0a3e549668f728e071c0c81a4f4f8042009c0008f4ea09341247ec560185a209c2745d2bd1d1640d29e4cfc702fa4e6600081629e3f3c7c7e34297853a4db414b5339857200b492b8fc105963f62955c6a124e718942f74e1788f23f3c70b83b12c013a1e01883f91fb212447ea84712c5e102420683ff1fa63e547e58571007a3a1a8d5c2cb09a617148d5504988f2120c23f8fd11f9a3f3c04987d8859b11e4166928e9e9b3f240f58fbb03ce3ef408a800102fa057a135c2cf04d50ece2dc83b29c2f09247e784730931354e0bf92ae858f0b1c13f473ba7ae3f021d9c5c504f23f02141cfc51fae18147ec41e3a7320fa2060d221206900060608fd1000211dcb2141c98f2a1262000c0c11fa2092400081c91f82078c82481f103ea3e547de8fc9010e0b24374424981da082a000c20b000207249558fc0800316e41248fd324e60ecc0009646849309247e681e307fa3f2c01e8435011658f2124d33901823f4423a81c91f8241240f881f703ea3e547de8fd51f9203b426982828183082cb22933901823f5c124841b24e509260e48fc1061a0924382922103923f0418681e301b648d49e48e1701d63efc7e18fc504d70a7c7a640c183923f040f981f103ea3eec7de8fc9061a0304124873b234a001436c8078818307247e080c103e63eec0fb8fd503ea3f2413596491f9909ae18685c109a6354c009826aa5570b24b2243b383923f040fb8fd500f61b4c36b86fd25f63f240ff81fb1f763ef426592ab0765591e93981c91f8201940f1925b010e3ef40fc81fb2c8d57fe16595fe818303047ec5649880649ca060c0bd018207247e081e3090a59047ea82010406591e1b58fc8ac8b07d47e4564383ee3f52b1ec9851f9d45d6075820a849307cc0f88fbb1c263ef2105c24b1f2907261258fd91f2a45d406d925703ea3f240f88fbd01ba036c06a80cf049208fc1238fc3068a0c9c4f8945b041629fc5ab81c90e3e1db4586946505614e56383878507dd45d68ba927383e64b328bad1751fae58f47e3517583e64b34b20816701b649cc7e09175272a3eeab20c48308f23f342018fd0a4e716fc939933983e63eea939c2cb03c607c40fb81f51f7a3f547e48087061a09b425a872f01d64ce49398fc4a2eb3f1c0a59175259958fe26983eea2eb45d47eb963d81b645dc7e2860708363f428bac0c901b618148ba8fc4ac770a7c17645cf80de226c07082d30b9d58e62de94e907dd58de0768434ac6707fc0b25619899e063c7e9561783d60b129cad257005a0582999d2df1f7d3bd623983b9876210ca125c24b1f9a412477a8fd7272a3f4cb0b8fd108263f1c3649189003a006c1dc8fbb099e4ccc13982d12a13173c7ec5333aa122e8a125c5551dea3f5c82480f904963f540fb889b092258647ec424b9fb241249998fc90d2614dc7dd8ef51fae4e547e984cb049658cc24496358c063f42b19d0491dea3f5c44d80f92c33355c2e7c6051f89092e824933301b6037412582730b9e1aa45d550499dea3f5c07c8fd92c363f14b0c86eb248e3efc02886032092101c7e8561b9dea58529cacef51fae1074b0d8fd0a6e358a41774ef5881a3f3477a8fd8a6673f1c16c9371231109be2dc800f1fa20b547e182d11f8a3f6403182b926661ef42fd80df01b61a443498fd50b0615aa007c2d1001758947e2400983d6018c1868009251e4ad495e800f04dd0026004800b272958c615c82d105a63f047e48237061a46ae1378703235558be3018fd68b67134c2d9562181fa3f4407d8fc5081a5882b15c0110026055c38182688f071e043c191a52442055c0078268ac4f0a7c17542c581120b1494752a587824a92b10c60f1fad347e0f681e91a3d16ce0b28fba849700a411f8fbf2c42091c206824b080216ccb138d571f9601247e1823104aa1c8c39a81f503e23f2451a8fbcac4f0ac458d56218496091c12980fb0562103420085b316353bd6b138fbb1dea58bc7e24ef5ac3210647e584832c423b9c3c192210dd63efc77a82d12c553bd67e082cb0b8a08cc1378fc7061a0e9477a8fc8ac5f107cb11562d99da17143c1922126d5589eb13841f1fa1589e7ec80f902f610640f983e32c4a3f143758e0b1f7e0064b1380df2c574bccb14c3a51f8d589e6ab9048ac4b181c7ec56238c0e3f42b10d6210aaa3eeab10c4cf08423f4ab0fc60f1f8958760768076ac37180c7ec56178bba0f8c24a84dd2c2e108ab0cc18b1f8d585e02891891f8d4e8e04493a29a3f347c7dd56158c0a3f5ab09c0ef2c230b2c8484eab88aa3aaab07c51b236157fe2df88d52bfd368623c8fd891ab000400588d486d73eec966836a9a9f3f1c68dc17d1a35347e94d8fbc9a37078c0b14ced8b8a0ebc24183f099d313bc2788da099bf0d6c5ad4c9599da347c1ab8cd8991b33546a783571a3531f663e8c8f06ca33aa63ec36106b631ea54fcced06c20d6c63e4a97992a337a52ccc8d06ca33a2501c9eb14b1276e4ed8a03153e04bc54b4a03824e04a45eb49db9412276c0988a02aaeb14b4aba427d8c72) (ReplayFast.packedGroup 6 0x1cd400082d913463f0c0058fcd0b9a4d8c7df92a11f8a09cc0148e870fb23f42005c47f0ee24eb2004c3b508fe1dec1f585c51f8216e403387710e6a022c002800100123f0c218850300163f14168827304624bfc192832724023ef2005c735000a00048ba92a10ec23efc0f581ef03ce4cc47dd8fd51f7a037c0af9449042a1592004c3b508fe1dec1d983ea800b002c7e6800509063f62002cfd9000a003c7ea80091f8a082c9e48fbb029a3f040ab933900163f342e282668013002c7e6814d1f82003c7ea80050042009c1258e531f2a584c7e84005841605347e0800b1f9a4f247dd9339000a03047ec85c500123f2416982d71f8a3f0c30392951fa21ccc3c2930d19da3f3c2b38fca8183037c105814d1f82003c7ea800b1f9a4f247dd8105017209248ba8fd11f8a173c16781591fb23f0c38285c5018100167ec80051f7a003c7ea851b1f9e140c105814d1f82002c7e685c5264d082e0a68fc1001e3f540058fcd27923eec00084cf1fa6082c124917502ae3f447e280df0afe173c16785651fb23f0c2e2903526ea09a2105c00b1f9a4f247dd84cf1fa605347e0800f1faa00147de8021004e082c0f58fc9049616047ca8fd904da394c7e896131f8a4be41ce956d04df58647e3426d8b02032c06f871723260dd40d4935a841705347e0800b1f9a09b47e4820b05a60b5c7e28fc31fb2022411b85c526dd082e105826f1fb1082e0a68fc104da3f240058fcd041605347e080051f7a4f247dd806326724e8c1c58fc304660ce49498fbf25da0e2439e8fc484db4f247dd814d1f820c347ec826d029a3f040058fcd2672171425a826f80163f340a68fc10b8a003c7ea80051f7a00bc010802700020224045889f1f863f3c247851b08a603840cb85ed28a509b60a68fc1001e3f540028fbd00163f34017800101be09b4044808b1f863f3c28d84531fb215b42f685c528a6227a136c14d1f824f247dd806326724a3c95e8fd900163f3499c85c504d905360a693c91f7609c41688fc522ea0b647e481eb04dd09a60028fbd00163f34281851b08623f3a11cc48f2bad055e01080270002038c12480e109163f42007c02d001e3f0492c8fc9001e3f04b008fc522ea4f247dd81ed005a09d41379256801f003c7e2800b1f9a3f642e2815700163f349e48fbb020a0b3c1698fc31f920c34381823882af4f247dd82690492055c7e8830d1e3e3f22134c00b1f9a3f642e2800f1f8a4f247dd84d32672099e0048fc91f8e0e64979400fa2ea4f247dd81ed00163f342699339001e082e2e28fd8801f46644c083f0800b3f640078fc127923eec0f2800b1f9a4ce42e28483000a099c7e2917504160c341418fc884cf001406f800b1f9a003c7e085c527923eec0f2810500020b3c1698fc31f9208dcb188327061a46ac26787ef04163f547e9872b049249147e893b5033d00160058fcd001e3f042e293c91f760414010802700020014071824922ea055c0708fd11f8a0c3424584871f923f1c7ea8fcf07323a4c3f5400580163f34241800f1f8217149e48fbb03ca021c031933923ee1bcc91087850416099c7e2961b26d23e54009800507e2053c92d4267a7923eec0078fc104163f1c1868fc900163f3424181e52672021c03191f70f7a17140008399070a1a442fd420b80163f3424193c91f76079499c8087001e3f042e284b482af002c7e693c91f76041401080270002038c12480e11fa2122c2438fd50fa23f3a007c00f029b00b413a400f805a49642dc8fc9001e3f5c2e4800b1f9a3f6424193c91f760794043806326720414017802d000258047e2917524ae268c98b91f701be3f0c92287bd064e067c28185f108a63f3c8f285fb1e823f52007d3c90016064c2ee95a92bda1744317811e8017003c7ca82670b72002c9e48fbb2672082c7e0830d1f923f1c0ab80b903ca05347de839b25263f0c11b826924920fde369807a82af082c7e0802727923eec005830d1f924ce413385b902ae003c7ca828300023f1c1fb8fc507321f647e8824927463f0c9498fbd010e1ba21fbc00f1f2a055c13385b9267245d446a86e885070b4c16b8fc51f8645d49d1420b84ce00b42e68e0f0505003e00593c91f7600b41058fc9061a3f0492b8407001e3f42105c2670042009c00083f7081a58847eb80e105a654220abc20b2792055c96696411fb1055e0ab80bd00f5055e0ab8da11fa1055e2388105017e4f247dd86d30dfa055c0058403080a3f4c7eb84cb1faa54242e7d3c91f76008401380010b9d099e017826707f1173e77581031f92355c1868fc084cf4f247dd9339020a00b406f84710922123424482731faa3f3c7e88fd91f8207b4045824904ce02741258f95259a57fc2048fd684cf12247e8824927923eec031847109223f540f69339091a3f3c04587610da6002c0a784cb1fa60ff42058fcb26863e52005d3c91f764ce4082800b08e2124424684891faa3f3c7e88fd903da022c12492b509963f4c204962e80174f2400591a50db2092c7ca82671f82173c7e28e8b259a0ff48338fca9d1745d403d45cf80023a2c168904884cf092c7ca800b234a1b6438292212672173c1338fc5017a3a2a133d33904ce01da2e7cf9104cf0014133400b80023d3c7e48f73017e002c7e892c51fb210142e78fd680173a2c0054f739e9e3f249e48fbb020a)))) (q (q (ReplayFast.packedGroup 6 0x17dc6fc4ced8a5610f41eb846c9913158464485230a3e07ec31386a898b33164644c68525553166291851f1ece189c31794e50d524a4c2fa4c5798a603842b0907298a7157ca2c4ae58b42169414e4aad81fe08b2535c14f0e2d298e1b9847e94a72c4c26f8b14949f137c93f49d380860f344e980989437205c91549e589ca4ea24c0c35b25ad23562568641268122d632a855b0d4122961ec85b688ff1abc351432b8fe21d5c3d6954f06550ee623f83b89143032ca56486993ca21a40948131143521a6529812718ad20ee07c896a8fdf1df436a83e9017a01d23f5c48708951f6608485ba85930b24b1b447d88fa4afa3e8c0dd26551ef602c805503c11e0e8b687fc8e77043c0db4733821e07c40db472f81e61cae02980ae8e2f049c0b8953910391c16abc8c888a0f15d4a1785068a1314f499a85088e0736ec6fa46f38c32188c73a46e986724d62363c28d06920ad2361c059009e064235dc6410c7e36da2fdc5fb15ca049c62945fb825204bc55645b39b4a16cc27784f11b19173e2438459089d1726049848f25dd16ce6d285b31b89171e250822e8b6736942768d92896b41fc82c81691f510fc60f892ce87170e2c5358a5709be298a1d9d5b5076640ec0b78f9a876705b40b58f9687170dacaa48a4e86d713ac9f442c7869e0d1c0da42c585ea56e2141c293121a3be2138c2f512ae1f748ae426f840e07440b195a884db080c2b5426b851a17d2134c4410be9099e23b81ef0ec1092e22e94d48493043c41d415788763e22000c1571f8a0004b1292c482af03fc00040098b0208e2000c00102ae3f42001c03d2c3900067ec80011f9a000c202961480033f641258f95000600047e082bd22ea4242000c0031fb2588c000800305aa3f0c04482d91f923f6415c917504963e543028fd7080a10447e68fcb090600f403b84350da607bc0f380091faa3ef47e781598b0608e2002c03b00ee1b4c39a92a0800301b400081571fa249c47e78159000a3f320acc1571fa201b4000848902b100160ab8fd100da00040028fd50916056644d80e0801705fc0af400588f6022c001917504963e540ac8fd71fb20b040028d41086a16e401d93311f7d00161258f95000a00040f781ed1f923eec005815f0da6059c03d41598006092c7ca8fd90b7a0b0468f8e1e82af5894001cfc500063f5c0ac81571f8217349eb415784ce3f441248fc502b201bc0ab80011f8e09ac72d826908e212442468fbf1faa3f3c7ec823301164dac165922104de0e2a135cfc704ce3f441248fc502b201bc0ab80031fae092c7ca806100023f0c04482c3252a4af4910826d04d60384238849123ee3f54137cd1b208a3eea135c09304d62282136cfc3011209241258f9500c20b4c7ec8fc91e9a0b32135c5c70bea2292134c1551f89099e7e280031fae10140acd62905063f340018fd702b210447e583af1fb2120c7148869046e3efc1358fc282b309a47e6815700023f441338fcf04da3f0c0488e5b1aae3f04137806b1f76092c7ca82710d8e0b240ac427183d60562136cfcd02ae092c7ca8fd104ce3f3c13882c51f820b0c13686c71a9e3eea162c269000201b416888b484e3099c7e78fcd1fa209c4141cc591f8109c60ab824b1f2a4b0c3be9297046e0b1c7ec426784ce3f42137c0012706396a133c2690002024c6ab8fc11f9a099c7ec426d88ea092c7ca824900c23f1c1cc8fc91e9a0c3416292bd206909a606f937084cf0b2c1258f9504924242105c9a325be0ad20acc39d1f91055e05d8fc11fb217147e680031fae58a47ec840507fe3f2c2dc89851fa211e4124824b1f2a00047e78e17076215bc219878b045a1b5c0b39342818308cc01d86c32c3902ee2dc93d68007000c2dc873b000616fc7ec40039f8e030400180d72649000e1258f9500da3f040378fcd00d6000c7dd80011f920b2405d81eb0d7648d423a81671f8e3f441d292ae81833f6444d824b1f2a00040ab80c11f81055e7ec889b04963e5400280011aae05647e6820b1fa2121c7e783b5253e1e1436e92df1f7e00ec0ab80791f62000a105c24902ae4cca0acc2d1113600040ac415784963e5401d8471000a00048bc80771f9e1b4c247877b1faa16cc1f740c18596055c72d80e11f86030494a92490da6082c7e684830d75082e1258f9500f601dc0b3803d27323f2c1fe92cc82af0b2c44d824b1f2a000406f847102ae1aec7e681598fb258d20abc24b1f2a4f24001405180a2491a0aac2cf2c75053623a8e7c81773eec0f5836a801f166c2da4003913645d47e282491fa2000403880c10fb23f347dd815504de05347dd889b22ea3f141248fd1000201c406087d91f9a02f405c80bb00063f5473d806d1f821704b15878307d5000e0a68fbb113645d47e282491fa2000403880c10fb23f3405e8003001e58fc03685c11f81000e3c08785234a1b740018e3e82ab05347dd889b22ea3f141248fd1000201c406087d91f9a038c0aa8f07045a3f542698829093d05568ba96291f8905368ba8fc504923f440008167259a58a495740c19f2a4f248ba8fc504923f440008fbb1f8e0e940608167255e4b32060d1751f8a0b447e082d31f920c347ec85bf059e3f0c94a92490da61cbc8d280b902aa000e0018078801f000407182491fa2226c8ba8fc51fb21f640708fcd090e4a7c1da8fce8017) (ReplayFast.packedGroup 6 0x138482d435f80d64242164c0d7004a04ac0358069004226a441c8191142e580c0df8215137e261a095c4dd288e26a441c84fb11224a143cf874b103a249a012c0d710fe0354063806f00d601a4010801702ce04ac0a283b31d8a08942c0802511ea26a4097903b20ae134c82e402580d601a400b8167004205141d984dd004a52ec468402580d601a400b8167004205141d985870b1a137401291590fba1d14a3388e7029e39e481d91ef125e0d2c347412b82ce21fc06a806f00da01ac0348021002e263c47081450ffe0ecc95784b512f645743ee87e50e8a1dbc1c78909103a053c1af812b20fa3e6c83884750591263e06b898e847b08f48405091842a285a06bc0d71c7a0b8627f84f90029035e456887510fe035c06a8385018e0bbc1b0806f00da01a486c910521f63e9485982df05c24242714d1450c5e48e22cac5951c51452e27091bca28f439c8455141a48218c48e5513d8c82190c487513bab6e11fa89cc63f0c862d3a57ac54b0a7a065457a513780d201ac0c851359ca24fd2899c3d90b5d307e2f485b6982b553460f84e1182943c62e485ee96032c04a4d8da8a1df3dec2978466a00f023ca044ab7956e40440779006956f039c07490e0870f0df4a2c838683c7010c1d7814d292a0f3a006cab7001a078a7f4c08501163fa21e3c517091e0f1a876c48307dd32f61a4833c8b67190465e438b8b660e2a873d0e709a6132c89a50e7a26e133c89d5077899e4582380c70127a5265e2fb8bd28e031c044cb93d29c17382c2b25069a0fe41a483b43d1897a011c1e84997809e265a86bc4c920f941e633c8635208b12e482250698c0e421a822c4b700651c06380823f009e097c2cc89cea01318bc8224997847e492a380c9970e024f4a705c56d0d5a1a8a4a4c4e109d62e82486c1f504551c0611f92a11c1608fc20c806924ae0ae406f920b25be268c380889b009e09f448690690802413484784190b56174432a943f07b243cc2dc89491ef6180c30790f121da41e48044949827656a410a81cf03a2084c4a45079a1de41e404583b503d64a2a847c47508f211cc8a05069883241a2705c04f1c1541a6364870108264b7c828d1270c0a4382380c4130e024144847841324de449277dc03f1df5414696f86c921ce181c899504d877e0f646eb844c8e0338e420b84010826268c96f899724164f4c0b387010d92445a380c5b900c641a423a870121ae133c1f792892272413482892b520c944e6a0186c92205435e364912a8e0311d438387010f0a435c26783eea0d341a48a391392296133ca0184832729435e03190f521ae44f495ac0ef2c2d4a86027825ea4df06044cb50678bd2419a922c113279948d60fb8590a30f11948c3522180aa097a90cc237058609fa2d4c5a923ef0a2c2f8517d86920a3415951619f9e45f47b54d0589963d32568c1fb066e3412526c0e5212128565268a1515a137bea5e8dee902f205c32c4cab86e628b61a3833c944f45648b0945c920344cc48090c0944b28946558a2d09c2289a655c4e309de32ea512ca25195613a465951f186fe43f26fecb4b16a613ac5a24d1b9a3637f28f2cee7007a53a27ffc089010a3ffa739c4311ce61ff21e1c3c32609422626484cb2111477e23593bd08cd46ae055947ca333094c96a517988823e22091c193024545d69aa8826a0eb07f40dc5073a3be142a835c643274d419e1ec8ef8a09314dc2ba503d8bca4e5a7ccc7c30ed20e3c26885748247048c1c74c5d87b2003a578c35705f654f2559cf9902da40f21c0c68d0d0e12241c04a03871e2acc96d49eb93d6280c578812718b9285e00b802100d2285a61ed54b274d2b5e0be81f31569268620289a0958f195c18d4ac5985a2ae40988c72949b28545634a17828e064250acac515ae0d9455d45fb8bf629340988a1693bf30f44ef8a14956b418c1124a1fa6fa209a4f4c9e9156a04a40938c5a93d3295c4f48131143d411608f85a2958b0d6c1ab8ac4a06f43f486c8607220928be277959c8ec7039c3b149df945e2b2c09789de945f04c40938a2e9fb3501c38e4fd78bda18d2646c2791bad0c1e9aa830698fb31f46464fd5822e58ca26ac4b10a9613526f4c36523e132f6321863d197913c66dd8de886d713c41b54fd38c8e52c2783c1f71e0d1bde07b86f692a714a44a94fbf805a3efa7e8c34f284d3ef606d8fbc8de714bc379483b80d220ea7e7c4751dcd354e0f98d52801707cc0054943811a250a7e6c5a124dd3f2e33b89ca9e1b0394786461f819e187a7e4c03720e926e60bd89b89243121c490483782d620da416c4c91059275e3589418916b1ab445a472f83ae1cba399c1cb0e6507e604289d6837b07e40de4fc781ee50727e2c34b2b3d3f0e1a695b29f83194ca0d483180e220c27dfc01b29893ef61ba952c9f7714a4a614fb181d645e23b2c7652b153e5612e825f0482475a7b9c0f3230d3d3e07993ba9e9b079481b4f4183f64ae278fc51b23393bae29784a107b2119a749c41f08323a5a745c2d91e793a1e25692189cfb150c9c643118ea20c4273dc54320d538a62cb950a9c3f4b749d44e178c0e0e4a707c42d077a10aa475c5e711d537e62978ba69beb17dc3a94dc58796230a6dbc6010719368631c868e9b2703ac92d4d8d82524f7cafb4d4f9566561a6a0c5e729b1347e09881c29a37)) (q (ReplayFast.packedGroup 6 0x1a8a993c3cb10794c9629687f9014a15d429b8068a62f2f142ef8bcb289a2e22987c687055d0bc615482f0a61b177c54752fb8caa0d7a97cca8d2c162e52628cb3309d631426fec6571bf90e1e2458386a5df529c65652ed8c82190c65c52e5a1b2181488252dd8c8618fc66752cfa5aa529463d52cd9a2214e46844c9589d6532a1fac42b085a0fd41f041ad869200bc00d8a1d125e0a140d680e0953f2a7c64a4d2fa942518a657ccc909d632ba67ecd2f06ae33f2962d34b2b010dbe1a3836ea57f31542708c60a423484415752b981e60aca07bc0f72931377ea5c8ddea56b18f434b52af8c7237e2000c14300014a965aa92919f6a2cf20d7ce5b035e4632445d5bd0262222c3a445a38b46174a945d19d0d4149c61a88da098c7190431f8c62a4df3b8c350525187ae16ba156c63907b237e415685c6a39b14c435a91cca497177c59b52338bbe2de2917c0cb01be12a290ec101095147ee27591faa2d309e42f84949929245a2573d48715cd4846a4c82b29be714e46f9514b819a03741154a5da29629746c7520ba2f6477a8f7c5290d1d37be6f78dd299d333a44fe51918a862e8a8bdc0c92a2145a65c784e51725114622883db015251f28b0c56b03fa14928aec2af24420aca840c20d2101452e27484e114a144f696a929125f933c66788603238538c62728ba28c1318242fe8e30860f12b40988307098144ee1a495c88283043c0a0513787324efa1b7c36f143921d62998874a1e3182c2fe94dc86570d94ad8853d032a0caa873c4af2a8e4a02849c4490bdd151e0a78546907b14cc41e50918566467c910489d89ca2272795cf2b0a1929ae2738a6aa11b23841585081843e038283ccfa5268a402a837c0cb22f541ae76e86a6a08b033406e8224a0131abc1ce86a2a00f56840f04fc5a94a094ca3280d89f370d44055957c90530d44414454d8a9a0aba7b3d59113253d062ac9424912314c44484015802a43c2782c015200d3b1600a90789cb700548224e53802a402270fc0151e81315e00a8c568507005414145c9802a17222d1c0150b45364e00a92709a6b00549524923802a248a563c0152bc1293e00a921c949b005469a4a1d802a53f250bc0152b7d26fe00a95b693530054add48d7802a235a4c7c0151f89261e00a945a92f70054ac6436f802a0dba252c0150949128e00a84a292d70054a76492f802a53c2494c015245d249e00a896a921f005472d4909802a4ae247ac01525c9239e00a8f0491c300548c848d1802a4842456c0151ca50c2e00a830a81c30054070449f802a127a019c0150065229e36691ca913b14e470f489783264902448c0150d5a5542445c79d2bed221626f857490ff3d9c2914875802a02ac74b956911ae0782437c38d04f60b74489429d853a0b5c351483d86a202acab481e1085e536a41cc34f0a6624e2414c0ab0569204600a82172275202eaf3858f1f11201631383c70d41200614694cf04d51ffe3ff833912c91ffe22085f28ff70054822892900651fe61a592508ddf18d4366c015143916360bf816289af18141c643b789a61bba1afc55925450b86295868e827f09ec6eb406b8a56110491c852322d212e40da4069802a4fb49198289208900962699160804303fca0040178206355a00ac35f004a01a418b880b110a222c170802506be01a418b801500d6008400b84e3028a086c4029379208101a6170813f00d2005209fc35f002a04fc40542e185c20d7a00ac02506be1acc00a83b705c219ba00ac35f004a0c5c00a42cb859629321afc02506be084c1af8015043600921afc8a706be201443788852bea202a1afc02504422214448886f107a524a1aed113217a171489640d586ca5502034c025002e01ac03483b300420d7c06a413f89fa0d7a06ac21b027d017e28993e0804b035400a805f004a13e44534025804a0d7444e805f0bce229a012c4d701aa00949c7831c89af22741aec89700be0d742f488a686bb017c45380d500d64e844058885115a222c9bc84e30bee424a164c2f529550546873908c826b139470f412b85ea41aa06cc3510255035606a8025031e08541db80d9063600949d0866702a214dc350412b81560ada06bc361149d035602f8875114e20f443f886f288222b4a988896818f02e403a406f8d5a54a2036c4e10d9a452a02fcac7004b221406b805f11ea017c012881100da224427d835e80db01b402f88e680db12b427593a90fba1e6426091bd008e1f8c3df856f00be009406a80c700d601bc2bd858d27621b54912822b037e3a7c09a810702123f740e6906e80bf009406b887f00d601a402f812b024204cc092806d112200540c884dd0592135c89e865d261e1f8c3f287bf0ede15ec1c7847701de07bc15f835d0b1a1fec03a435d80d601a402f8801121e02741ae8f9a89af035c453435d871e0e4c1ae8d928593229c037d13d2b9d01b6099812100da01ac16484dd09f620e44148641275212b43f2876f09ae14dc2c688d100de5734838406f8ff201bc03587ff090241f49bd838e91a303ac98747ff80ea1b5c97d838e8b1b01bc03580691f36134c7d344d789ba4ea43f2876f0fb61e8432084d7071e4dec2c095cc859344dc41c88290c8213849d487e50ede01b40358069261e0e3c16e83550e1d04ae01280d70042005c09582c9292622441af8829028a) (q (ReplayFast.packedGroup 6 0x2d6409f8b8c865f01b44d38b110c7201b41a895f30a62190c9f686570cee365c73a865b065e0dfc2cd800f27a20c6c83e8b7d223617bc2b3841921490cbe588806d1bae0a1c2cd95df0bde111c46842fb85f60cba09fc13f21890f76098899b26161962036c06d194a01b46b283dd27da190c32d87dd0e8a20540368a9087bb2ce4036c3dd15b201b45a28a7d293a327a036cad907ba003c1e5806d0c722d145f2834d283626ac56d813115792b6e64e90e718e12b661ee8b24929704c4aa3881487bb0f74595800f27da190c32d87dd0f321d141e58b7f102a2b7c27591bd15b50f769f686430cb6003c1ee83cb00da18e4595894b069a506c66f89ab04f61f743cc87570e8a2b6440a8add292e4ee256ccd5d19ea51cc56c494b96564fb4321865b0fba1d144a58c02916b22d432a8f8906be4d7a036c715001e0f647b98715001e501ca0d837f07964f4432b831b20fa104420c806d21493dce38a800f280e577ca0183dd1ee6375c26e87150cae0a1c1458e5b15fe14a4356937d12a642027b9d4030cae2bfca0387150b36500c0078dd727a20f5420884dd0d5a4dd42c88f730042507634682b6a837577402b86c6a1534f440078415215150665bf93b9170550260f98164a80f1c5400783d91621500e38a93d1001e195ca0190a98822106418d907d22423eac85480c12179500e38a800f082a4f42a00c58f247942967d290b321fa03048524b7d8fca1dbc3ee875716aa2dac98e8b7c93571ad44d553ed8bba4f4498b53e98a5214829f0c4e729ad1d960f687648ddf19dc37753df894611ba614cc2923d747ac61253c99c7210aa9dec091011a031406895e4a5334a6490c53bb89161a9a9dac23928494ece1bc829105b54eb621d80e0a71f26142f942f180aa0bc274cc6551dda1a8c9c78e989afb1abc1ba9528948f35f46b384ed148d4e8e4d19364a73309ec2178edea72b19547c49383a70646b2729c6311ca54dde1fe9376a71f123c7c44dcb9b9636aa905c9651b8718bc8a24da39b86368a274d20b06bd0dae1b58ba109d227ea57fc949177e2ea426f8b9a95f32bfc57784df15f14e36220923ca7071444a2c537f8bba3be498b51ab9f7a4baa1bec533235501be35693651dda01bc143837c894b12948ca51e3a3c6231a9bec6ad06be15643138ab503e214826c8cd911c1d4dee69286a286fb15741be4e03927a1a8214ac2951c06036c06f8e0b0d514de62f885f30b4e112a728ce51153a1a92644c5612ae9111622285ee98b3322462c43c187824eca9bac93d0bdd4d069a08466a417189c7b7895e999b177c6674caf8c7e190c6574a59999a31e452c4e298a6e38a28dad1b523df0cf41c28def867a07ec8d7406d996a1c140368a969bbf05bc7d24ce19bbe0d941b08ce09bbf31c41ad8c849b633d0c9054d498d9a02449924d1981be51ea686d4371b61339633c937e999b34646a4835719991c163828d0c8623192434b83110fe51c1638283652af2339266fd5ab055d32d665a8c8799be321a4e1c6770d1d26ae33c91ee9323346c898497f92fe26444e184df1355374621f85f49b7753cc29047039bde51dc6ef44f19b761c0c27885391ba143ce24794589b9319fc33c8677010243cc6e4430da0fe43f418690ba9f67120423b8fb2a0fb268c6eb4fdda6e24dd40b6907d1fba0b2c8435375a026444c165912ca6e342f40b69070a6df4dbc2df85c122314dbe85b85bd21854dae07f95aea64b17c42f980930d994bbe2348534a43f4404841830d217d3726237844e9b73032c06d82269b4303ac15e82e30e7e1b5c95e95c09af72d140a78b8e9a7736a426f8dc89a7319e42968da09a6734c42708d389a5b06a40194d0b81b2244c74b957b0482024402e83bf1246263caaf946e8e2b1c545a84cb198722b046568c19a5de526a551d2d518ed28ae551813118311c5658f8b3905ea1c543219317274e2a440988b988e2b190c98b8d2d0cb61f743f287450ede1c547e28b388e2b1c544d3c21514551c566968b991b0235ec32193170cb61f743a28cb10fca1dbc3f187bf0f321d5c1a884eb16725754129931d0e2a34cc6858db9134e4c92699c4ad243e46f2696ca2b1a7634b410a8d469a5b190c98b84e50cb234b40558e871a651c5627584af0e2a487e90f83cb0b2616d29b4c82726c74ee49aac121264d3736048808d0569357e6d684e11b99356e6ad8d5e852f032c14b5343896252ba9a0c98508494ce628d81fd247532c6a668b389457298499c8a2b16725434658533993fe2ce498b86430cb21f743a2946717314cd606c802110514cce15a9471056d25ee74b897b2af52b9e45088e0834305840b18117034106b60728ae6804f009c0d64069917201a2960c67905c13bee0748efa89ab191c26a525b81ca4b028e2c4e5238924a692889288ff314b43fc480186922002783c1011e0d3efe0178fbea4a316749284fe9810e3fa2911d25b24454cc60c381db02850ba634082b705d20ad292dc01b27e21a0433f867b0cf2012c0269006a437018492d426f83b609ba2a9c0650aa51af603086bc94431ac451051f5890658e2563c08d158d2b9e0218f008f6f07a43db4783807a1e0a141c09105050b1632182c48fb305bc3ec424da43609322ddc16f0b752876a778a1c95c7190c8fa48f595ce13ac571437b86f60de447a532b86e6) (ReplayFast.packedGroup 6 0x2ac9cc8313049e096412b813f0b5a55a474b8487040e285c489821701c20a141cf81e1043618e48d6803306fa044c6dd439fa6fa33b469642e98cf65144901424f8a6602ac06c83510c72084c1d1862b05d248b42da802d2aee078209fc313273202ac29983512b464944a1f824f00363f0c09f839f131d0c4e0498298849f084c9cc85330c7246b410392e7049e244c1d183a9074a285c311862b17f635dc378866d091a174468d424f840e02ac928943f04360964ad193990a6618e48d6829f049e037c14c84531cb606a44c8429987b255a2127c6390532093c189898ea73314cc31c86772bbe0e8c10b820712260a1c070843b247921beade874323ba4ac48d1939923711e8e1a8809f27dd048e091812125021d0c3a292b10ed221bc76b41238a6602ac1a8812303c1128e251957a8a0f2ee42838a8d174653b43d15237862e35023d1d51b178a2f0c7c485d716c62cd43d18baf08822e1a49ccbb912722e8a283cbb9174624e45dc8ba30a86191c2838bc7170e53c47e9951b178a2f0c7c4842f08822ebc25892370c06520aa78cbc717462ee43f987df13c953b65d18bb90fea1efc2a189390ae9141e2838b869273137c5ca450797722e8c5ca8bc523be2f242a1853306a224e45bb85070f2e457c96b898106aa44ec5b14507815612b426f91bd079624ccab48baf085e141a162cae9195a0b1462a54eb962652ac4f654a7a40a003a8a3d4a7158505460a89146a9cb18641af535598ce318425793a90fba1e643d695f726aa46f2a6dca270c0243a2a6cc51b1279364627c89d70942364268dd3171a35535e2818562a413482490754d5869e18e433a86af22c9533e1018908a3f31ac48fc516f8ca645baa66d31b03c152fe1ef800f29fd293e5279505131d3e6609784ed1f321d143cc94bea997236c4c054c584a62df2a5fc3050c2a52fa777d55d1ddd3e867d085670b212be612c8257006523d647a8af8a98725ac1a254bd973a2dbcaad8b5aa977019c045847b251d0f3e3718777075e0f3aa5cc68705d64bd448782b488d70234049846a859742cc7d290fb20160b2c882548389ca520aa58c373227552b63fb8980a4f7137c2a1927b1fa51ad635a84a78c72129aa53c13119650cde19b92a695631bf43bd84d309022ac471f54a1aa26467aa4dc1f503ee4fd2844c4e309ce2e4a0a8d08902a1525e14382b49f3b160442e93e89d73037c75c4ab3956605bc0b58f9ca86f50dc0f05493a5ea2ab2a43c9a327ae0ac2a3ed51526d90f261e4844aa8f72d2c0a78ba0a8f30b4c8f054779682053c5b8547380c2019c7d35471890a120c88a54658d0e1a140f081f1131526462968dba89e3158c2788990a8c742dc24090bea8b7086c1c54569891e15a2a29c2b500420adaa24c5650d4150fead1803304b224a295cc59f04ae16d2903d2b9242124fe90384e50bfe24faa1cc6790a5651d2a1bc1f1155950be09d822aa3bf18dc33a86ab22d5065e0cb91dea85b388c4d8542b8a2e15928a8c05529692c0e2179150920f2c0c63681311b591e8e17b8647032a12c42a087af0f661e8c3ae8593120d509e1e589328a1312bc28451eda50a47b49f0523b8c8a47ee3238ba48aaf155c21c887e98d30f6c053893298cb10fcab44c5b98d2319462d4d5ba3f6356a8efd23b23bd509622091c70bde18bc4b2923903fa3d0aa0dc2890045506605483db0b8d50569ea93cca80f14cc0539414a8070a2c4145401887e00ca984d3091f91482e3218dfc9b4706ac9054c95992a368a047c52d2abe023a9d6c5a122354e7e4138c5ea6fb51e4900535f8b921a829a9d439209d4cb624886a69ddb157c776530baaee24ca97cc5eb1e6903f620a841b1d2d028607e80a0a39b188ca15511b8be217bc47b93aca1cf00c4a16502584ba2df27fccff90b8a4092862d36513463f32714c349051a1b1c05480a31ba202344b58a1d06f70dec21d85f281eb0d2414693bf0d8e374404680a912d6287468c80f495c74cb490c4a2b9c523a52400c6770a5e39d430e91ca8fff2d445158ae284d7110413588010c5e1ffa854c02f036d2b860368ae1189e35b48fe8d6080df175c0374c598abe111c62c50a585ea207418a8121273d4236a238b449f37249c84641af803606ba43ac35110e911162d384449ba3169c6e84e7da9d6261a228c01f08a11fee2998f9a84df084c13741af819e06ba047c08f0ff52b1e3238e7c93bf06fc4ef400581d6001207ac0f5158d420610b89be9ee7189cab24d6585ea0bdc59f4d39a5f22cd266fd50d1ac13276a868da896fb01b45c34adfa4ee15aa56eca4127c235b256dc34f26a60eaa291d5e30791023e04780930a452b661a78ce493c30d4469c45fb8bf627824d3c5b5083216c2197c5b5082a16c209fc6390b6218ac347406d827e32949f6813f001e0f2c197806d207a44e432d87dd0f32326464e8c9f09d64ee248ac59b2802514a036c32f027e195c0368dfd215101b6036813f0a5a003c1e586770c720d3c34786af1952326448a8c9a865f166c33b813f00da4fb431c91cd15b20cbc1a885f12be609ec4d34ad99b2e2c424d3cb41167e2c94a2b8b54865f2f9409fcb89027e003c19793ed12920f2c32189a70cb504fe197813f0cae2524854413f80da2c4429693ed0c86196c6cb8639235a04fa4d3c7dd0f32506209fc7dd0eae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5267f8814903e242540ec86b720e23e8c0b49047021607d4859862b0d36018c0748167028606fc1038f2f004242ba0ecc1e3216a059c064805082931adc838862b03c642d47f8849502ce03240a490bd26e23e8c20c90c10802076485982d3073a0e1411286ed1559076685b84cf00c603a404281eb21864dbc166928921d905260f190b50c561adc838816701923b3c76884171f4605a48238149044a2ab40ec81db1d0905260b381e3216a1adc83884171f4605a4823805b0de2086c0a446f18c560ea435b90711d9e03240b381e3216a105c7d18169208e3b4494682268ddb226c44846eb8c06430a35bc16712891a064a290708c5718ac0df8ff10192059c0f190b500a23e8c01b80e91dfa5872315c1e3216a42c430790c1082a03240b380511f4642f49b8816f208e043475743f1a17a4dc40b78b05208d078e0f18fa31fe20fc437187d687e318ac7d141e39fe21a0402690470d6e4304021869b03c60fc485b877708160f4c25e90bc87e303a40b386e30f264aa424c81bf038215bc1f8909483c70f8c9b781e28d8b002c83846b78842103485e9227216d1a060b386808d3711e486146818192491a336c6eb260e428c8578049046a4722239c4732171193630790b08193032406580cd11c23fc407c8fa326121f5a315c6d71f91153e582907089e3181c85d449dab22425223ece6d1cd61a3a236c6372a7d11ae902918f09750f5e32683610bee4e221cfc63922c90df635985e91cad03f605589330496110433c91450b5217cc31786310c3a1894143896501fa34d415b431384c246b2185c5c9115a55ea14cc1e1052f09eca35426783564502130c61d2289093e1ab8122849706a425c89648413368c58f413f8bd2568a08fc25327d90476329866a82272a14596812713e901ce82288a11e0a0eec08f402780d216dc9e895a3002e18e4089834d0d1e129c6e6807308ca24a41738fc31dee46a401341138b6218949e883190e2a19b45e841039212382a039c68f08ca0ada00bc62b226619fc33c86770cf601a400b93fb00e6095c14f85ad054a5624236846f0a9e10bc8d88495083e361c9418cef1e4633746418d770906010c78a876280e718aca0b40178c561a0433c8677002e0ad42da82af04961bc200bc6810cfe19e431586230cee01a42d695ad00e6044c159846d08de46c42438103083e35dc67980e1002e3c8c66282d31986176c5fe85c5064e4992089c5ad0cf219d403481130e52107c8b8808119de3c8c6628cf71a4649541d8847d19862b8c3c6411380d22bb4315940d0d0204746bb918904c20eac089411d80d22bb409f8701023904fe33c86770cfe16b423391b100d218ac31185db0dd904763968cdc822719d433b867b0bd21c5454b8a3680e70374039802f03ea5342039c67f0b5a56b4315940d00d22be40898aed075a4fc474680730cf219dc0fa81f703e6020436283c50b9e047409f856f041a384466e8bfd1a463e7c68b8fb324c2099c738413f81020f1433c86750cee08a409f8715289a17a4278413f831e4624212411d83ee07d4040842f0d8a1a041d5820f2312361c7918cc519ba2ff46918d1724c20c9c7138d0e8227036c2d686810cfe0acc237841f22ee09da07ec5332af60c2c28f406980d2047409f82090c7219dc2cd9571022604ec086853306a2270c055824f25ce0c641ec8e971df21984a2680fd080a45a41c58fab20263f749a2413f827e166ca0695df15f2500c019413f87ae319208ec3510a6602ac0f081f100d2577c10486770b3618e44e18d97022604fc35b9145200e4a9c0de811d0c6a195434d9273191a247421d898728ca2ab4280838b063a1c3a104c0692bbe14cc31c8351138619dc05585891bae246414388d0827f419c034c113015614cc1a88069040a04fca028e9710fa11ac1eb820903c24cd412b8af9034e06a41cf946f01be4bcc489420980d204fc74b83d70a6611ac09d8312827f04fc10480690a6657a40558351287e04ec0f081a907b20df2104c11300d214ccaf4813f266a02ac29983510b5a2be46ac837c827f01a4108820502ce044c055853306a206fc31c802b005e49441eb8ced2ad246c46c98487083e04fc8b285e9289a082414289131aae0c6c38a8bcd052e4c4c969900d0b8a3fc214bcfaf25a64062104c2150d6e00bc0b39007030a148c34d90790e2a355466d83571a4104fe33d9007030a09da034c0ab0a660d4431c813f00d200c4017801f19da25ec2c4867b131d01a609f80ab06a218e4034849d0b12490ca684069815621f409f94050a6611ac034848f01be082431c83512be6044c75c83851a15093e089933480d3086410483510c72460c67285852abe01a457c9428827f044c055853306a218e4af4956d053204fc33a91650efe114c127940510ea568ca1f8e5b0352557c64481e10d3a2ab41168111052e244a43ace97022616b499a424f822614ccaf48f072abe093a3bfc113005e007c1eb94f9045a036c0a28874827f044cab682990a6602ac1a88639027e1adc9a7916b13c21dfca7f802f131f0514803413f853217a492885332bd20c4c089956d027e114a189c113049f2be499a413f822655b4388955e822702ac299835127320c4c09f824f04b2095c2d695691d2e121c1098217040e285c0708913050a0e7c0f08113005e0512089c3510a66) (ReplayFast.packedGroup 6 0x4c5c77c8a5080b707cc5348053a16a42ec2b781491f464ec436e87950c55001e003854e809b4a6c84a400780b642d423990bd000e0524029810f212a054c7d1803d03a242ec27a86d30dfa341402641d182a63e8c02d90b50d360fda0a0c64d2181014e71c8fa300a6580c7f8405b88e6092485d84131f4607447e38ff1028242dc02d90bd02923c3436986fd028e04340879071212a133c7a64249828242dc0e88149019215443c986d7049242e42bc8ff11e1a38d47d1457988ba1caa2a8c141216e11d4003856f02a6386c7d1424988e642f494487fd099e153a0a0c14108023e8a0a0c14103a205247e390bb08023e8c07686ed03a23f1c85d80c90e56001c2b780ed049107260e486dc88e7001c0e884fb02850fde003856f075305249d88e771c3507460e883f684931174239849883a338e40df8fa302eb00dc05ec1490fd101362c190be800f05240038175216a013412481bf075211647f880430fd23e8c20f8407218242dc1d780bd01321b8c944929f218502f60038149049206fc1d4804d08b23fc40ba90b500861fa47d18407216e107485e80c902ee41c426780bd1dce1e040e591a503a10ea600383a9009911566288c5a8493013400380c904921164395424982821c3a0a9c0c91c6905067f8805382924d12026c04d00a63fc2026c0c9009a05dc0ba8fa3216a42e41d8814901ca15e2029c1d700a64614026d0b9000e0524838804d0836101420f90bd216e3e8c26781690ffa3fc43c091a51e9a39cc84a850303e20922026d071217205d485a8455217a0504029804d1fe2054c7d1445582ea42d40038149083a100c7d190b708f647940038403216e134c85f848b030e1c446ff85008283226c8388175000e13740a084cb099e42fc85b848b080e11544568e8f0e2235f4a16445588aa3e8a0a0d0712172001c0a48551080e42dc3fe8781234a3d3484a81cb0292001c20390b70ffa1e048d28f4d212a060c0a04551a0e205d485a81491f4600f422a84f50da61bf47a6868089eb3e8c0a4807888ab05d485a8149037e06b41fbc1d71fe105d60038149081e104c1fd90bd1f4642dc3949071099e05d485c81690ffa3fc43c08fc7234a074c0e841759f4642dc85e9071099e11541d4400789ea42d402d8175113641c485d86f1217a0fdc85f84f5216a05242a890b7099e1ccc20c8fa30cda001c28191a51e9a425428d8e7321711cce37893c90aa313d485a86f1217a0fdc85f81f700b603241ff849101c21c441de8e3d0caa35f42a8838a8e53016c0bac10d02e91546a1785a287ef0fdc838810d09ea42d402d817582ea05121fbd0bb08ee1bc485e85710e523e8c2a883f68e531bc485e84cb217615c40a4872887ef05241fb4551899607b40a486fd0f6a34142a890950a061cca1fbc0ed07ed1cb62b88ba08ddb392c3c944f5a17613d485f84770de242f42b8814901921bb483884cb0e5a07b484a81cb0e6607c428182270aa2060c3dc8fa30dae4ec2396c4f5217e1bc485e90bb0dda41c42658571029234148d286d927623e8c394c18314b51bb6064817503e605dc394822689eb38e406486f1079642f485d8fa3084a1bb424884371c7a25fc71184f51dc51bc60c386f121751ca63768fa28de31bc4387ce391f451bc60a186ed829206fc0eb8e9f1fe110de2b1850302923e8c9d886d30ee210dc85c86bd891e1c4235bc48b0e211a069f9909488ab052423084551fe205a485c466d8292001c8d28f4d0e664252219c149081a3e8c9d886dd0f2a10cc315d0c308f2386a27ac1f70e2203846be822a886715c48db90be87e3177c53943a98192121c25441e3891612a20ecd5a709e907467a6909482d355fc786414983a23e8c1f881691fe207447d181492176059c064858b03b2089c39381f3217e41c4201840f216e518c85a84d3075e0fa43c286dd1f91076e3b8843283b306fc0b48ff103a23e8c7e481691fe207447d1803701ca3bf20e8c149217610740a490bb03a2160c85f90bd02ce104c85a8407216e20b43be87251c724b9c82395c7214507460e88e39208d074685e81492176104c85a80c902d612f483881f32316076434285330a5a074484a81db217248bc6c941dba17a059c6ae8a2f0a0a291c85f919b0cdd07660b38121217a05ac838918b019207cc9c981692b2207820b4c1492176059c76881d903ae07340ef81dd208e076c0b4845908c242e485a83b103c63e8c20e8407217a42dc0b5847b270e41c43b989930ef649e46d283e882d3059c0ec81d7208e18ac7d1816920e205bc85e81492176354c54e90bf0806106c860866d073a0ea486186a726de4fe45e790b28cdb052485d81d903ae411c3158fa302de42f420190b7081e42d41d7841b2182059c0b49071153a518c0e690950072021c08490b101d61af49b78f808c5707640e69095010e075c8238109029242ec0b3804b0826107420f8407216a42f486090b7097a019c1d7866d2162181486141db83b2075c82381492176059c2c590bd02de18aa0ecc1492176059c06487551f460764113858b217a4dc40b781db208d07663aa81d91f4518ae7088fa283b3059c0f981d920e10b364ce92ca83b305a416641498292059c70881d8859b1cc482341db80a64c7a0ecc14903b6076482341db82ce076c7d141e382ce076482381db82d21a020ecc1670e61)) (q (ReplayFast.packedGroup 6 0x27675386fb0ef20f4a04dc007208e42f425e80470292012c7d193b10daa1c941e94057891e001c8238013212a04240068ff1217a05240648057216a026c05980b1228606fc00f8fa31d4e1f6422586f50172140c76c409b800e411c02b90b5008e004c84a8109010e00347f881490192026c00f804b00aa543c7d190a300c2172415c8287215e08d413f87390dae1afc9d883af2176105c85b409b80ae42d42478007208e004c84a8109001a3fc485e8149019202bc0df8ea70dea1b940ef809b089e3efc281819b017207942dd90710ebe3e8a04dc351037e0f1c247909501923b3c4e185c903ee161414390af033242cc34e8dbb26f1015e0068ff101924cdc02b83bf12ce0f8448e85c8807f004c0068ff1217a001c82380c9013a00fc25e809a813b004c0068ff1000e411c0648047013742d422e93372282259a01fc007208e004c84a8109001a3fc40a480c901361c4c36b86f9007e04dc85a81bf2ba500fe06485c9007e123c003904700264254084800d1fe242f40a48ea7037e02747d193b1217611642c184a8813b024c02592cb1ef60a1421e896b0685026e06485c9007e140c1928007208e004c84a8109001a3fc40cf819d03ce06fc85982d3218642c437b84f0807f123c0068ff1217a001c823814901924d8485a85c903ee00fc8ce91b10b9e00bc85b90bb270e1dcc3bc877b0dba20649d890711f4605ec0af403f800e411c85e800d1fe2123c9b090b5097a011c1928013212a04240a482b9052242bc01f81370dea1cd4140403f801a3fc406481bf007e02bc00f893c807f001c8238013001a3fc40df812d217a123c9b090b5097a024c22f843f007e25ac0548b12807f0a4406d834524820de40cb4013801a3fc404980c9013642fc247851b03fa038400981bf1bce06e4016801b005e046c0568f1f237e0a141a482d3123a4572009c03f217642f40068ff1013642fc247851b26c242d40039047097a011c0fe80c9012603840a4809d20e2041c75386f50df61cd43bd8779103242dcb0783cd002602d40e69074816b0ae4192829125fe42ba04ec09b217e04543e4409b801a3fc40e6809b001a3fc4217803f217601cc85e8007208e3dec22e90b5097a2a1204dc00d1fe210bc01f90bb00e642f42b88477000e411c0df8f7b08ba42d402384bd013612643c9877707a5026e01f90bb217a00347f881bf085e01cc7bd845d216a001c8238047259615c423b8193029202dc05a80ef216218ac1508aed20e242bc85184cb046a1d942598f2a80e73e8c07683a8807f00347f8842f01923b3c7688459007e42fc0398515013606fc7bd93cf1f460ea407590b107460aac2c4935a813707c40398515000e3b44064800d1fe200fc85f8459090e42f4217904701363dec05793cf1f8e52647d183a9003642d457080eb036a12f457790b106923ce4991409b801a07347f84073801a3fc40e6812c807f116428d81fd29b2173c017801f0b4e48048e580b0801b052401f8fa31e1a00342a79094801b00fc2178579217e146c39b842f007e15e485f851b1f4642f403990b7091e039485d8011037e1fb48c9800d20e101ce217803f0af242fc0fb80c90b92123c7d18093000e0f1404d90950a36583c0ac8011037e36f40db81b90fda006c08d829103220dbc039409b800e411c0e08174807f00fc203803f0802123404a90bd000e411c85d8011037e070484a862b20e2026c85f90390a36171c8c9409b81d211dc265809c807f42dc85e8007208e052419a8413083e42d486084bd007e41c40bd80bf217e20b43be92250136127205fc17b1e0e378c0a9403fa16e0ebc00390470292133c01f8ee7017e562c37f872507a100fe25e803f27361df219ad0b7217a001c82381492176004407481bf038242543159071001a08e485f85710c990036267847502920324767856f0c9a42fc28d85c90b0a379c2be9075057200bc006919d03d6270c19a90b28c9b11d45588e708c5707c43f69197231604548ec924e8af33e8c07283a8882f42f4003904715d60fec20290b51df212f45ca43a9a17a42e400390471f4600e40a483a9217615c423b81c887533e8c0648487075212a40a4841687533e8c0a483a9082f11649a28ff08753121c29b90bd000e411c7d18039029201d4369877b0dfa20dc8388417216a20b485b94890b1e0f144c285a125360ea220bd0bd1f46001c82380390292104486083fb216e13248fa90c2809b55fc03a4011800e411c008810720e204240264011800e411c01f814900221fa47d140118022100485d90b708ea004420b90bd01d2001c823803f0292026437186e725121be43ca81370932137c1f7841926de430220bd0bb01d2001c823803f0292105c7808fa28acf41c40bf8944882f105c008d0bb216a052474f8fa3000e411c01f8011217a159c20590b68acf0f3c9544011a5521b8c37c80e9097a3a9c00889d2813b021400390470292032408381ed013a0ae4782454f8daa1b842a745518b1612a22a7c007208e070492d4473800e411c0848481029213243db85030ace42d41fbc82d2a3e3a9a1d4d3e907f2101431385d280b7092402d41c9839201d2124d0bb07fe1bac860405b80b642d42b790bb0b0242fc23b83a908163e8a02dc007208e016c85a90bd097a0524124819113e9092620681d1a1821bac85d415394ae) (ReplayFast.packedGroup 6 0x19e519950d1a0501866238d312a1a28e202dc60b2429015e38a92dd00ae575432d8bed191e333c65087dd0fb61b2c3a2915f05ba4b3c181930522fa0a341a482f319aa028c1bd8cbc80af177c3058ccd07ca352a029c0a5056501362978f38807f177caea40138a5e14c45704011a4ba2792005c5f71795002606595c4800f002c00390b507f60922003c007208e00447d180390292002436a80788013001c8238013217a12f40088fa3001242e41d880392735004e0088fa30016002485c814908060ff485d8061216900460058401002642f400890bb001242e40039047216a011c1d884bd079a016c3b940138816002a008c4070017001c82381490026002c008803f02f6104c85a841d217a12f4525403f9f46001c82380390016002485c90b7029253a43fe4011807e06fc0088ff12176004c02980ed0099014e00490b9001642dc3fe87850dba00fc0df80111fe2004c00390470292560c026cb071f4500fe0058013216e002485c8007208e052402990bb007e462c7d1803901da013201fc0532176002c00981f3216e002485c80c91d9e3b442b7803f02f6015c7f880e922e5015e7bd82cd08ca43ba01fc0532176002485c90b708f600fc7d140538016004c85b80092172001c823814900a615bc2c590bd128a05ec7d181691fe21ff47e38781216a1dd495b40538016004c0f98009217242dc1da8007208e0524064918b044e3e8c0bf8039217a05a47f887ef1f8e1c949c390b48017004c0f990b700a6002c85e84c9217e015c03390bb0e6e3d0c71e88f503e6002400390470192278c0b2929b003642548c681c1015e3fc2033d0b7001642f4009805300ae462c7d18007208e00e406481f3044e08ac26384cd001242e41da847b00ce022c0a48ed100e603b401f90b500ea139426f86d30daa1dec37092251d6e059494d801b020a425435c81391df6165c17c8ff10c2e1f548c394b50e861d3ca3a90a51965015e85b800b217a132485f801303e6002485c847b0ade160c85d803f14d23e8a01fc007208e052401c80ed0391002e0298013001242e4003904702920324005817f007e04643939095217e149c28285fa80a7004c0f9858d002607cc029821302c5014e02990b7217a132485f8057037e004c0f98009019208b44f181652536041404d852d0a49026e85e84c9217e131c2668fa3000e411c01c800921720ed4033808b0292158c39b8e3d2176115407680750da61b543bd86b9244a3adc2cb82f9026e185c3ea84df09c21d0c3a790a51995015e0df8ecf1da2160c2c28011109a3fc2029c555002742dc06490710026014c26984cf217e42f40c68727037e38447f8841d0021014e00490b9216e1ff400490b9076a11ec3c4877c802741c485b80092172001c82381491f4600e402980130ff9014e0298fa320e242dc26984cf217e42f400390470072002485c90b7076a11ec0a48057217603b403a81db0da5015e85b80092172052439b80570a0611842188ff10f161b5c7864053800e411c7d1803920e2041c00490b9216e11ec0a490b500a642fc03990bb0e6e140c218878b0dae01e2039c00921720524030d3b10da6016e3b88ef480af160406481e280271e043c291a50dba031cac5400da2c2158a004c00d019200247f88013090e11642a84013801a42ec00990b708120742009c00d0ace11d4006805b0292004c85a80571f464ec436986fd0dae03b403080c91c7e42fc2c082390b92425415c808703ca4a3a02dc007208e041408386c480af00247f8800d031a3842004c007001a004c8238009212a0704008841d1f4642d402380bc8013004c85a800d000e411c0a4803f20e2041c00490bf00ae016c85b946300a5016e201800c80af003401f9071001242fc0f68007208e041c0318085002642d40238149019242ec074805708ee42dc2468f0508160ae490984f480af11d4029ce3f09a61c1c3c28ee6807f04540054013801a105420781d0801b014c02b800d080242d2006c05b037e014c0099095007e42fc0039047021200347f890bd02923a9c03986f480b7015c0068ff100a6012c01f90bf217a001c8238149019202bc22c845d217642d42b884bd013613cc265805b231641c204dc007208e1e9c039c6fd106e027202bc00d1fe2014c025803f217e42f40039047019242dc2648057015e116422e90bb216a3f3ca4a938680af00fc85f90bd216e13240298007208e004c84a8109029206fc1fb90b5082642ec2b8841921824dbc2ea8a5f042a3702029c03f217e004c84a800d1fe242f421780c91f460ea403980eb217642c42438459082e0bc485b8053037e538c23940538992001c82381491f8e2b8485a84bd03b220b201fc007208e00347f890bd02920324767805708b2117422f90bb216a026c055803f1f464ec436a8725270e42dc2e4842d2682014c21985cb20de4e0c21b403f80ae00347f8845d216a116485d90bd000e411c01f90b7270e1dcc3bd8819013b2c1c838403f80ae00347f8809b0156001c82390bd08ba42d425e804708b200fc009909502120524056809d03ee10340039047217a42d425e80c9218216dc7bb8dab1a064c5c0ca91c71b3102b602b800d1fe2026c055845921762bb420681408137001c82390bd001a3fc402b845d216a12f402384592176004c84a81090292032404d80ad037e))) (q (q (ReplayFast.packedGroup 6 0x25ac8d1889713d9089e27c952e83b717a445292e703b507f60fe820993e6419c4ff41fd93e627bc50089fb13ea52744ec806913d907ce8ba881c81c71ac4071405386a2014a0f1c67905d1076eaac8d9083b31904a4141d1a7a6521a0cfc0dd033d044608893cc839f19eca5141c983ca3eda0d7c02d035d07160fd8336838756b49ef41b58c4a4dd20d0c4e111a9067e06f8386833b049c0e1419b8a8e18543d2417192ae1c240b84199a632375a0cbc643298e0d841298196802f19f400b4197a7da1b2a0bad26b144105a640b8b6082bf17a4a8e4159832a57c492940678f321eb403341538c7246b20a4c00b17a505060978b9281c71aac3598a5880034bec00040259ff240ca000c001004a072c4af862706bd009600084e90a521564356835f0c4e147c4af80250b22235c1bc86a6804b00040c38142800305d4012819702821564356852903ea0524071821f0432418c08080f901e63b34a45815f09f205042ac85290ade140c18e835f0c4e189428f895f130a4a4c7cf8b1b23961c5400089e9010a4164825904f2076417482b906108f20aec0f683b6829307d4012819702821564294835f0c4e189428f895f252605a406f8379029208940a98b1b0be2244c15890e7089905261af862712be4a6c29485590a3e1894a5481410d5a085442e802f02b206342c885f1029105a62ac835f0c4e257c0a088130d5a03844a984fb02d1065e0a0881302ea3ae447341758ab21ab435340258ab21ab429480250a3e189c350402582821564356852929520d7c35386270c4a257c94d92931bae00940ba81598d5a0c6c0ac858b032105d6356818d0b223aac20f85ae804b15640a086ad0d4e0d7c313895f2526375c0fa867902d2009407c8225039e129ca5b844c804b05042ac86ad0d4e07d41af862712be05a40a994a9063a4a4c6eb8715253614a433c80250b162ad41d99271141d054e0e68ae6804b1564a5485290d5a1a9c0a0835f0c4e257c9498dd7063a1c5494d89850cf2054c938802482d3037c82281ab20d5054e0a0855929521ab4353835f0c4e257c9498dd702a5009682289e90002413482c903b20ba415c012905482b313ec2c841538e2a2c820a0c8130ab21ab40a089a90d4d0526250844c82831ab406e80cd01be05042ac8f410a52086c2ab887f090e53d49af85910c4e3e748c78ae11715050629494e5235904e6a9291ce826f57544f7412d8922516208ec5e30239046e356865109f24b1a08cc52f242d04565628308820b564c2d840f5a28e30ea077d59b215503a614883528193065443740c7a6de2402054c349056e4c3c0548289006502fe1c5905a817b4b8ca9581a0800327a400040b98252049c61940b5832a15d40e2853b0a7e0e3c1c983591f0d02c662e806c813b18e473a409b80d20822039d3791a3244ea030c8b51df1016e02d8b1b00ae30e46568cb923fa138456093a901563a1c10a8cc680b7026c0308643016219743ee87e50e8a1dbc05a94db013a2cd4321865d0fca1dbc38a8b1b04763ed41298e2900e60d5c02d838c816b311c698881515a902c603087151636015c32b84dd1a6634bc29788890942083410f80ad1abe1ab495f806f0b220bd405893c10ab6238477182870be61174a4040b1894214bc8ca843b0882038414385f10c3a189490b8e0b06aa4ba4af58746815b0d848788a028137018458d805701360854697409b81561c54321865d0fba1e643d6809b18aa019c056409b8c8619743f2876f0fba1d5c3a280ab0e2a08ec7da8fc50242094c04d86c719d502b66308c67284e46f2030c0570426015c0588061015a0272058c2211a5d02b63218b351636015c32e823b1f6a2c043ee82530eae38a403980ad0442190c32e87dd0f5a08ec05880b382622a32058cae91b1e2e4c2a08d98815b1abc1a6852b258211046e185250c3a0a5c2fa409d98da241c11d40739a0604c456740619636015c110850680af015c5ee805700c2313a033c4af26d10186030805714322ce462a8c6d09de48ac3ee879900ce215c9ae8c6080cf13bc91587dd0f5a1e6431e88f306a2019c07e8c6680cf13bc97084af26c5018602b8bdd1432313c59c8c5514ba01842eb826b1872318c633915925c212bc3ee8121016a215a030c05718aa313c59c806117ba050c055806714ba4d52033c14304964c2a030c05718aa28640308aaf1b1a3182030c057189e29744798b3917ba14cc1a880ab03c207c40308067188e0c4c9ea900680cf3104a078c3880c302ac1a880d91052525c07f890f061610ec95584a50d5e08b202bc073013a02c402b80610166019a02bc09d00e6015c0338a5d015a048442b80b714ea54346d640b7943648ac12987dd0eae026a02bc0b1013a01cc05b8ce9100250641468dd1069228741aa80f50bae094c02b40b78162027403980b701720b1452840b9816201cc04e828d1052094c7da8cac816f5434a238a750242215c135922b14ce1f7425780b58f321eb499384be8167297471482531f6a28a4a868cac81633274538406194ba02b4090806110ad02b611d908c80c301cc04e80ab06a214cc17b8a5d03c2064c030825306063ed4a10874b04f61f9432f931726ca3332030ca5d013603643ac875705ba1f7c3b483930cba018431d9008813b2834a868c16813714cc1a880ab053220a2039ccdf1481) (ReplayFast.packedGroup 6 0x71e1a588871166203c09783fd117504e609c821b038d078ea3781e2838f04e445481c710e210cc05084fd07a6105c1fb43d3810e0214421880f07a62312219d3f11d19105e297947487ef021c0428855103e25b41e9d1e3241d071e09c88a9014213f4043808511c6209442c81c71215073e8d187ab241d04e60e783d311520f6c1fb8417104a105c045897d0272242a20bc41713de022c474813911a5105e045808723461ecc3ae87af0f36028426e91f30d6618dc415813127d6206c403934f103d0fde1fb899887fb49349f543f787b620bc476898327b21e7c3a59467122d0f96043808b2346454c4be43d3839e27044d9899f0962021c045850d16661ecc3ae93eb16c24dcc4e3891b133e028426e80870a961ea41e941cf91520f941fb81cf0a5625c21fbc3e50d6618dc1fb81cf15b214ac42a43f7839e14ac46f8969010e0214098920f0e3a1e6c942896c87cb0f9445d943912590f96359863707ee2b644388087010a4fac3ad871f241e0f921fbc98d12d250e49c688cc804b227c042802507ee3fcc2de8ffa804b227c042802487ef02142df85c1204d0fc645f846d11750f9642a943910850f6e27f80a087a713fc41943d1a2aa1f4cae543c79cce397c3038e6e878b14ac8d642cd859a2cca1d1c01907450efe84882ae876f2874854834087534ca415b43a38052577c1be439184be09148fb4387806625ac981437d84be37321bdc09328010de634286870f790d967308e630d1d0c4e1e78f6a83b708fc910419d93464f5c157417389223b8c2f387e681430284189831703fa05cc0a1811303b642240ce8a7d14f62a2c542814f23aa53ec8208537226a2a520cec1db02e60c4c18b81fd21120284089814306ca0dbc5a293d926ae52ac3cf8b3f05e61c841a3839b29be06721b7ca6b05922e4a1b2c36f03f9076e189831703fa0284089814302e6076c1b2836f964a053c4a2904086cb0c4c18b81730142076c1b2814303fa044c734836f0a5e51d458582c903f90dbe0b98313062e02840ed836503fa4f643cf874b022620745a1436583fa2a146bd8b450e2e2cb20edc313062e07f4050811302e6138c6bd8b45165a556440e864f05ea2e5c3a1915f0e9a0c5441a835503b62e74aac8b97271614dc4eb8b7e83b72d140fe8d7b00024fd45c884b10f42193c29b84db0b8652ba050c313062e07f40b980a104364222050c0a106260c5c0fe817316562d0c5bf82f5029e05c6097817081430d3c18983170d6614cc93c86231a3a488c33584190142491a0b9cb8102e60df45d1417397460c4c18b8143150e2cbc0fe8b8f168e1acc08e81db174205cc1afcdb91e79076e189831703b62e020b9c12f103a1d2438584ed0e2e05cc1cd883086b3019475f40b993ba02e455f812f15490d5e7088e7f056d0d169ea92f0866f0d341d5829f14590cd62838bc886271acc8c085e9062615bc195ce3d063b2f242838b1a86271acc8c0866f0bd22ee458d86f3170d0c2e2f48b9485f33a2c9eb83aa85e3239c35142e9992a29841108714859b4a045b042c58b0e027214cc5df199a053c6e341af87e229ba0cac5e91bfd057e96a8b6081ab057c06a82991bb634ec0ca94f70bfe4b220afc0d50532057c1508df71b5249f46a69439184d0356162829902be06fc2a182cd01aa0bc40d782e90fe237a466741af8d2215bc2958441284a45141ed862f1a9248e40d78db12872352a178c0d5058a0a6493e8da681ab532c0af85a1228a0b342f386530b420a642a186910ade158c06a81950a824b243d787870be23f042e882d507c6135426e866b0bfe18042fe86b321ee3c448a440d58bce194c06a84dd0cd61acc69f40d58a86191c06a8cc085d30b1414c87ad0a823762166c15f058a0a845e682990a8645e416687f11bd2334a166c2a10f5a15046ee42c58532057c15085f72a361fc43fa87ad0f7e15049f0927b058a36ac6cc81bf0d2215bc8a28a510c5e189427f923912ca49d48bd935a858b17dc93d8da90533057c19286470d220a6483385e9058a0b342fb951b0fea1efc9f0927b14aa5474a5e42cd8bd2513483382cd1fa61fd43df93e11b5e29dc93e951d1aa10b36348944d20ce343493e943b287230aa162c29902be419ca2682c51bc20cac66b42c582be0a6483385f72a361fc43d6854124f6367214cc15f289a0a845e685f724f60a845cd415f82be0b142a18299059a32846f487f50f7e35fc91b8adc859b532c694415f858a150c14c815f1ac60b3493e8d2a859b358c2f4951d14863bc4651415f858a0b3417492d70fee1fd43b787bf27c2057cac38d2685d30d9464c42c585420b1414c8bcd1ace0b362a1864709be0b343e187f10ae50b363cc8dc523790b166c182a18a86182449f42998bee546c3f987df053249ec6b385f72a361fd43df927b27c21fdc3b7854302be349c1ad85770c1a0e420afcd6102be28f214cc64709ca182432c4297834e1b342f842918ca6555a140c351138509fe32191d10fbe529408f865a84930d94a804113822604a40978a7a83fb07f44fe42098a6249c20fec9f5041228040fe80b113fd07f64fb820914021904270865d0fba1d140fe89f104a64b544f741fd93ee082450081fd09c227d20fec9f313ee0824500864103fa19743ee87ad101a0f642508eeb0b8e10bc4ff80b1238e10fc02a89f913ea)) (q (ReplayFast.packedGroup 6 0x20c0438085132a09343ad871f241e23e2126c08308a9078e04188a9010e02248d3871925624fac196835511c623e40e2d1a70e421f2c9fa8537110a23a2041c0250272020c0e281e310a60934135892b01aa2562126c1e302722542101d20927d5078e043808903c6469c38c92b124a6457c04181f904d628ac47e41f9925a365c4ba41e3810600940f1826b10a9078e01281c510a206f442f875d295907164548637004a04e40438085038a214c4ae86b10a52485c49588dd27d61d6c38f81c7a41e25520e2c0831152009421981c5069209ac07e8970838b020c0e2892d271a25020e2c083038a009441f80870112494c3ae87f70eb61c7c042920f12d228ac48541c5810e0224929875d0fee558444f808322f2237a0dec0250272021c044885124a6214a041c1390106009404380850112219c4a3896324a61d6c38f93e51671020e041897681fb14a479c40838272258c454852b004a10cc1a48f39010603f443389bd234e1c64390871f22be1f2c3b686951c2e15da07ec6491249020e29588a9004a10cc1a48f39137a150c4d24025915204e40e3808301fa009419283f081fb224c012888101fa223445b88cf03530d84043808b0a164b64ad841a5825e510207ec083004a2c7c6d188be8107009404180fd010e022445e88bb07a6233a07ec0250106232c46785431189020ea5480fd010600943558637034a19d442681f8834b53d4328863723c2080ca15824c81fb020c11c94a88107009404186ab0cea11ca041d1e10ca20214045808920023fa431b824d0dd252a2012c1a92952069421b80fd1fd2021404580892002020c012901d276e387a012c08b01fa021421b902d004a020c0d481c5205106960128083086e03f40d494a9010a022c06f8fe928da407404580852052071481640fd8352020c01284370c6e021407e80df01ba53d4246838303c606940de83f7254e4f0c33b85ed0c6a194c1e4889f04f2110c20b40fd81fa078e0d4808329520dfc0428437011240140d494a92006020c01281c51ff903f60d48083004a10dc04294a901fa194c1bf889f130a09e40d28417037a078a07ec1a901060094a54863701fa48a40d292a727860fdc33b8fd6834b06a4a548083004a10dc04380851fd63fb40e28fe481fb06a404194a9086e0d440438085034a14ccad281f11fd63fb40f08fe50d26048407e41e388860f220d2c1a92952020c01284370b1e112c0178273037a563c1e481e3034a25720f1c1e312f1110e23c8085038a409c2698fe08793021480f901b1fbe134c4cf89af0a7a2662139c1a92952020c0128437010e02147f58fed038a0dfc7f241c58d2611e44e38539137506a601281a9040647842b141a9804a020c21b9537233618dc04580851c9e3fa490092a726b200b431a8565010a022c044900101be124457281a9113d020e0128437038a11b404183c90ad209ca1e4c351010614cc0438085011203740d18fe303c20a34102946908a509ce21b8025038a11b41a880830a66021c042808904e63f8c7f581e1051a0a148d88fed1fce0e145828fe51fb61a4c26989ae84e70714236827306724e944894273a83610dc01281c5010601a4299827311ee20a412f913b08a109ce0d38437038a0d44139897b280e514a139c8d70107020c0458085011240047f482850346128a0e2c1c50116021421b808904e640020e2c1c504e70a344bb41c5804a10dc0fc81a3038a44ec4bb41c5838a09cca7a8d1884e719ec31b844f079245f432893a483533dfc1398ff4804b10dc0418087010a022401281ab0ff2099c7f48fe305120a142268fbf088655b404181ab1fd2021c04480851fc60a1422680830ff206ac7f48087011202147f18289050a3efc22194692a1e06a2221c987027a110c8d0444d88da10e44c38711035314b41a881ab0ff2557c29092f10c660adc473936c81fb25341fe88f8804b00940d48351010603f20d4c02500d22722012c3510c6e00943558ce4804b10dc0438085011225440128fe32b4a11347f241a598f2271a012c977035214b421b81a5019603348bd80250c5e559423d85ed093900960d2917b019a032c0d484772aca11ec7b78449010610dc29680cb0c6e0a0433c87a328ca549c57c9607094a26148b480250cca1092252c6370ca647fc7e0449d86a20ad415992f1286d11ee29683511cfa04f42d4808e88f325644d7835b126d06960d2862f08ef14742f741a5810610dc296847706a2069409e84790be217bc14384471cf911e61a880850112168444f8479056a0acc9c78fff200a4cec2e28fee88f3168444f86370a5a0a041a8808b010a0a1c2f68e7d0a3e40b424890210b7a40ac333900e88ef06a423b85a9006511de0d48d49212506960d2822c886f10dc35581cd1d1a11ce31b884c88b3490417f88a688ab4fac47c443f92564fac46e4437815610dc4bc843f12e2078e043808b0112078c4a8443f839a0294055897724820a3417f9324886f10dc055843f12a2021c0448979125a494c3ae87f7130225b2226c97906b624b221fc26712ed10de055897083c724b44b7907324a5071e0e38fcb03c6272a20bcff72062171481143f7a8a251bc90041e381160214044867b0cf23a341fb8e4303c6393a1fbd2311d19071e0428089038e3a3496892311c85071eab98215038d0f4e45b86491b65) (q (ReplayFast.packedGroup 6 0x1f7412983370e8a2cbc09ad2d516b9022e021808b026a2eb2045c0430d5e195444e808b010e37aa045c043113a2ccc35786550c761894314808b01fa2eea045c5dd0112094c19b829f16c24b5440b874305d247745818ede8113505c03640438d5e194432a86250c3219d45e680870086084c103928d0a0228040b183b325ce269a021c6510caa1abc5e6808701fa054c17280ff11360224045829f15da16b40218f050776464c90f910121a2427c1938c8080871abc9dd932d008617249774043a21a405488a91231ed6010c1e740fd800e195431285af01fa4cb406340fda3260ef404dd12f0b824452043c6510caa410c2f58087225e4cb48c9408b8c4a054ca0b853481130b9407f86af0c4a18a49b68337270a4a6c39d8e591e0a4cb404385b50b6210641978190810f194432a85eb018d02165a985df169d020e3578d7d1dda038200dc1b9036e006c1db407380020e2a012c02500e605646cb886c804b009443b80830fba190c32d85df113e01cc0ac85d7119901ce042887b01061f743a78159004a01cc04386432b96196c13185dd115e3f342ef889e810f020c3ee8025010e03f432d408791a60224043942104a600949f6891e810b020c3ee8025010a4b6c043808900e6009431e932f01061da430292fc810b020c3ee802500e623f496d87f128ba1da430290e881071d5c0ac81a90106026c4988d971311020e0d487ad010e022c8d18139010a26d40ac826b0eae020a042c08b010e1eb48d187570e360564042896f11be4fac907892d04ce215209cc1a90eae04e40ac88df27d607e209cc06902b2365c09c41a9910e22fc459808b010e1eb48d188c90eae1c6c0ac808527d6483c45d8da310850566012807307121c52039c899004a01cc0ac865b0bbe227c43893170bba021c04493d104a6508401293170b42177408293d110f617c48e5931882b3009432180fd8c82244204dd3eb11c5020e47893eb128101ce3ee87ad0eae020c043808b0136056435781a902a606f46cb813901fa27849f5807282731d5c04380890272234c17d88d8837b1eb40de89b70a5625da0dec08701164f8a0d4c9c911e24faca58894082b31f7404d87db22be1d5c0ac891f139227440de8941051a06a41aa913a83534c140d441bd810e022419841a9a6ca227a09cc75727d61c6c0438085027105660d4809b0fba1d5c0ac81bc8353166c45141598fba1d5c9f5871b010e02140d48159241e24c48e5898c837b021c0448b3911a623e46cb833111b106a603480fd239625da0acc8671b2e214204dc087004a1f743d687570e36022c04288cd116e056403688b311824fac90791a31176210c04d88c882b31f743a28253294a22ca09cc851241e24c207ec0691259020e46e88bd1206009438a896104fe1d646cb843e804b0094436407391da468c471402581060094043808b010a01cc476884911c612bc795407381fa01cc041813913062e4c1f287ab234d04e60438085241e04e438e891723a2205209cc087011602140e740fd80e6020c012808701162184431885923461ebc8e8824c80e7021c04580730e3a1c648e891dd01fa020c012886111da260c098881d122d01ce0418025010e021409c807310c223b490789828273009409c8087010a214c0e388dc80e7009441f8087011601cc07ed1a30a1a12c44be4073910e1ecc3ae8073115218dc04380850112483c469915511b20d246fc88de80e7020c01280870116021403989bb038a21aa039c0fd02b201cc0418b931366021c045808523461ecc390920f1665056603980830272021c045808502b2256c0d491a30f661c8490788dc835304e44aa4159835201cc139820312fa09cc1018087011602248d184af0f66056439081bd03c509ce45486b10106260c139852f12dd09ce04188a90c6e485c49d88ed02620ff2101c0870116143c3d887f50a9612c404481591d2a55141aa913b11f9078e45480250866021c042804d03c6483c46f41e391520094219804d12d106f61a489368353020c0d48087011626dc28789a4835327243d9875d11521ac401284330272021c044896324a6251c1a484a712ed01ce012886703521ec403941a9810600940d4886080e7009407e88630272020c45484330eb606f41a4828d009a01ca0d4c0870116143c42f40fd8106009409c80fd10a621ac43081a9109d03f604180870116021407e89bb038b3cac25889ae81fb020c043808b01fa469c38c91dd0a1623b44c181312882245a07ec0830272021c045808511ba256c28587b30e42071a041c08301fa23e407e88a9004a04e4000884911ba2ccc8d3871f11c61db490681c481fb04e40438085040603f40f18955241e04c47ec41e3840622a413986ab01fa078c31b8139234e1c7438f91d10eda529440a8393071e094c16e835527ea24c41a49217227e0ada139c0fd0406020c8d3871d23a220544ca40fd810609cc10180fd138e469c38e89950f3604c494289ae81fb078c041894d069222a4012843301f909ce000891b0406242c8d381310e3a1e6c94289108407009441f41e3810600940f1886b00022124431820310b1093642794a510be094c3cd84ad09be550c8de8593079616d44324203a7d61d643cd8025010e0224a10885f04a6137c8de83cb10ca003c43341e383c6021c042824d00022ccc1018b92849b) (ReplayFast.packedGroup 6 0x414aef93d10d5e18e456c838901ee3b1434f914f229a12140f4832e81ef40bc0b386290222315c836807f0382559a05cc05f0c724e549e8859b0d5e45a486483c51b2e01cc56c8167047a073c07b405f8d5e18e456c80b9069a054cad1815505c20dcc65e805f1a850b8603980b90d5e568c31c83c500da055456c8167047a496486480f7073244aa07bc34d071243d4159921101ee3dec0668fb91b4216e4707423d869a1abc0d4912b0d4a20242af8561142e481a0aac34d0d5e08f414e958902a908f61a686af03430dcc0d4932a817302e4452806c817f1ffc59c40b984a62ce47da8bee80e71abc31c8ad90002195c28081430cae02fc039831f20b501ce4f380b904a601cc05f89db0c724e546cb88690c7e177c0d08817013906864f78aa90252312a05fc00106d501ce05c82530c72195c29591ad00e64e3498b89db0bb22f5c0d08bd8817301b41ec863900da1abc32b80730cea0b8400085b50c4a0cec1cb86a5153a4c8403685b50c4a1abc2cc859f29aa050c32b937b047a02e405f433b8002140211dd4a525aa31c2099c1330475017e568833b00bd02d63a2815f0f321c6c05a8ab918e60f7461640b5a5aa30cc55280b5186d105e1a4906f22963c14a3e40b5816a4ee21fecb2f0a722cc21fbcb4f16f22e945b28253294a1d0c958874d0c9e0f421f8d29920690f962f1865314410b1635582c487a717c4606409d99ea0f7456440178a5e005c04e43cf84b2503403643c1952252745cc43598cea166c31a83c1294e12ea012c02506b10f2601285948777009490d43b7804a154a1cac02508690e4e0128f60871700943b04383804a4a3a198c0250d7d0cbe012873c83f307e4798432d96663b4c5b04327921219dc2f893790c3a45aa17dc55b0205098613092c085f34ae4007958884db3464136418d884e063421142ed8bd20f642d786250ce10b9ea0a82b685bb0284a7342c58ca2545a131c2c926ae31da127c7dd0e8a057a10ccc13154204c461e411b976e2c5c08d82c50432093c16e8b3105ce01a413142e796620b74036825305ce0bb43a587e51b161972176d4a515450b9e32086bb0bca202c6b842e59baa2bf4a4e8d9c849b094c12642dd858a2cc433a86ad049e082416e82ad04a6552c172824d0bba177c0308bb0849b196c3ee874525aa2b341268d0085cb4c5c32d87dd0e8a4b5468942dd8d5a02c4044806d0c4a16749458eea849f365c38a4219976e2c5c08d82c516620b7410c8d751a2234fc6cc8db51116093c57d42198d5a0d246ba8df9094218646cc93c71b6a47f457d957b04324d7a16ec2c51a7e36d46e989e509ca1f8c3f287bf0ede507c6e9424f849e3302162cbaf16620b145d7834d0cea1ad45c142cd8c520dcc35786a724ee211208dcbb702362ed2163d5d517c90b1613194d5170509ce5f58aa1025604c46094263975a2a24a4e8b9082372cc4131827302ce0e24355865117223e6408d8bac84e7099ca978bae84c7098c5b982718142099e27f81fc84c72e7c5c8865126ae2dcc5318b5e849b04c4184954b2679080e291844a83f34e74730415d822e057205fc501017d078e27c80a0839f0e5417383a3137e17c42f9862521e507160db82c702ab19440008155035207140e7913b16762ea45df8a93173604c44119285190237b43cf41cf82aa06a430c83c50ca236220e2c89b0d5e19443138adb1912285c2af86a6837b194457f41a98002252430c8155078a2df412986510caa18ec32e87dd0e8a06a492594a5010906a630c8155078a2df412981a90c7606f40e286af02b2071e59c881719f5057e0af8b32838b1abc31481c4837b055430c83c516fa094c0d486510d5e195431d8629208606f40e2d36d0a261a9a0decc4f102e33e20d4c6190d5e19d4347415582aa06a435786190cea0b8460641a98d5e18649608b7d04ba186435781598cea0564353416997ca575459541558ca21abc30c815482b348f4288868e82ab4b046074139a94a03d4184412782d22cca021c04300361abc30c86750d1e000435786510c7618a4295852d024e2f946538b7d1bfa094c19b865d0fba1d143cc8139158a4b546184139859a326c9428c98824f14b400086510caa189409385dd0b62094c57f81391f6a492a093c52d0a5600043288aff024e094c09c865f0fba1d14a528b2a82732efc59d8ba915262e6c098808a824f19442958b7d1715010e5a6801b00021abc32a82f90ca217ac8219085128a05fc57f912a80371abc32a82f90ca218ec0218221128a006c82185eb210a2d4c5148cc118725184656401b8d5e0eac021821b044203fc32886290cea006c0fe8bb51752055461d8ac30272049c17691d3059e28b4640415583fa2cec17a94ab1735006e35780430cea129c1d58655041e088410d80ff05f22df40aa92e70036056404e857d0d4d056607f86550c4a0bb44a792052b2a113c1fc86a705d21cdc2c0909c8273086c11082c5144a050c05c905a81fb094c05840878b5a4bba021c6af008614dc35340438d5e195417c83ab0086021c328862526d62f42045c8030611021e31d8651010e022c5a58b330c761944043808b175a2e4c4a4827103e607f409882131515022eae7889d1721021e5d48ba12b9e2e3a021c6af0caa010c04580fd010e371a07ec655174a1abc31d86250c5203f42ee865b0112))))) (q (q (q (ReplayFast.packedGroup 6 0x39c0358cba81cf194417a8ba9060e2a4a04fc65117a1022e3288b9a810f19445e3406b996603d4045404380862e1a02fc14303fa044c9a9404380262e2c8f0839b0329004e009806b0d5e027c00a81530cae088418f86750412050c2c382e913ce416a009c09f00d6054c00a801304b219d43578209069a017c32b95df1b2e083c1118221010e06e418f8143128a010cad48155137d021e0358015013e365c2cd80170c72017c357801b810e049c91e401581ce0e74073801b00d6027c0a9834d002a01b415782b708ca0be2093c6750405021e2228e030bdd0056035809f04ae039c1ba80870036054c357801503be085c8eb935f247a0a7200ac06b013e054c02f801526fe16ac0cc8534802b021c02f801b01ce027c035825904ae094c1a6837706ea054c09380152b120acc903846511c2118c09691a9031a1a442f2811b2272197c0ac81810fba14e43a2813507f9005604380e7002a46a4043805f01ce0ddc2b29458802b01ac2cd83750d5e087400a86a0824f039c1bb82e900d6166c043809f02a6017c093853483034cf40af4159838e093c32f40e788fe021e04f801b010e0d3497481a8810f021c03586250112094c00d85f1262e0ba432f87dd0e8a2ce496a8b66810f01ac35786250112094c31d801b00be1a4413d8fbd247e17bc21780e70bba046c043819304721a9c1aa832d0cb607643ee87450f5a468c59792d519fd021e02f865700d61abc04f801b0c4a02247de923f11360f3c0ac8adb010e0554840415980be01ac04f801b0c4a02247de923f0bde095c1e7815302b20dec29a415980d6027c31286550112039c2d686570036017c7de923f0bde26140a985350876115c0ac8425266214040bf95a882b3027c1a6865702b220ec0214159863e06040c495a881cf01ac04f801b0c4a022402f8fbd247e17bc12b81530b5e248c22d8535010f01ac04f826f02a5006e03586af013e054c1a6805f0cae0dcca58931705d2298c3148625059a006c65587cd27760c7c9da816701120a7c1528adb0316063c043902f268a3ee204fc06b013e53540ac931701cd0716a4e8c7282b3056403580b100d6166c0e2409f813e01ac31c805f0d5e19d40368159181a166c2f78805233e0a546eb41c5813e18e402f81b7a31e19d4a50846b11550566531809f813e083c035815900da086c312862900be1abc902918f036e1f341e992eb05360dd40d0415980d6027c31294d507b205620cfc3b303f905662da91510b8d027e0ac806b013e017c05891ab1bad06662ee913282b30564035809f0c520dcc3e680b1231e07c40e2415982b201aca6a806d04a605a20acc06b29aa01b404f862502231774061c105033102feafb947f273d027e174931700d63034a6a80be80d701ac103809f184e0444035834f00be1abc06185331386459c30c81278d5e5764a2440c3a04a027e035834f00be1abc33a8159024e030c1ba819f0c3218948e6916b0bde0e8c3f58d93090e285c00f809f1f2a3f420cfc06b024e05640618373033e0d3c2d4881100320df2093c159022201ac02f86af024e073c11e8375033e085c97489bf268e3e6a11ed3bb2701073e531812782b20444035834f00be1abc093837327760b32093c111047a0ba498b863b039e056424a805f298a19643ed87a10fba1d1409391c3259a4b5461c8c6718c2473c4f7423d842601aa0e7c159092a0444035931700be0ba432f87dd0fc61efc2bd8dd300ce2e4a0e3d1c10ae905660ac80c283530e9402141a1836a1a9a061c06b0cae084c18f806b069e1abc06183aa82b30444035865706e6084c974839b1a5e140487141558b5211140194111843601ae02d8ae104a61abc02f806b01ee3a6432b9043189e575465040f78442015a061c34d073a0e94021900880d7016c6c0405f80be01ac00080c31a5e2b84129809c8187017c02d407380b64092035c34f0426030c03585610abe195c3578073142e085c4df8ada80e7017c613852d069e01ac2af821700e61abc9a691cd137e1a8a039c07300be4092061c52d111d01ce1a786af04c101ae039806b042e030c45c86af137e1a9a061c4471ee6314a035c6af02aa01cc07b86a506ee01ac570825300be030a07bc07300be189c91c8ae104a6030e0008d2f013b313c7da8ca080e701cc04e805f1b01027629591ad0c325162039cc2700bf0554039809d00da094c02f84dd0186197c3ee87450341030e04e805f09ba03da039c09d00da017c26e80c300e603de2ee80f6818719546be88c30bca030c9bb407382a6226c0ac86af13c20d34039811118b208744df41a196564b545f9409d8c7214ac8d694d507b24dfc9c680e680bf18e43578ad900be177404e85e502b2054c073415982aa0ba4295806d04a644e40e341118d5e04420aac6af068e0682088c1a90d45039e59c82e90ffd027605886af0c722b649c68a8300be177400086af0c722b64129938d1ab6197c3ee8745013a4e34595409d87ba4b546018d970139017e00089490c72017c9bf93ed262e16ac088852b235a039c134411180be03de98b93ed04a6431492580b99f6a2d0a02fc05f0b364f4412980b901ce09a40b440e78b36041498c93d08173017c9e8859b00e618e4357834d02a6568c9ca916901720a7c152828702b2039c85085152479039e87a902f01ce432415e80650b36) (ReplayFast.packedGroup 6 0x31547e28d6080c3006c697400f9636006c07a859b001e01842ee806f0cb601ac129808880df006c905406b8fba1d140af84eb017d018607a803f00c24f42007c0f5007e003c9f68061a5d6375a007c65f0fb61d34009800f16de02fc5fa8be717ae190c09591db2b960114367400f8cbe004c0078beb17ee503c5ff400f8fba1e649dc80f50796003c00886390b3606da01fc0f5002200fc030806b1bae0a3c14a406b81ea00fc58d806181be16a4143891d26f23a5ca1a8828807f03d400d8013245e00fc343806100d216a4143882904be508c9ea80590ff5018629980f5003601842cd8dd7247a022412089210f9e463c80340618036004c8f58bf91802503c5f6403f8196006c06f80f5092a036c32b80110d461a8474c82d7064e14dc6eb92dd184a30a48e1401b8022006c01f80610d5a14c407a8281002601bc33a92710cae085419092f880c31ab429880f50502004c037867524e2195c10a8321035e394414c8e7880b714c410a888e807f0184589806b09c203d4039859b007e17748998b10807f03d4039805b007e19643ee879927720f2c0078253013e2c22035c0f5003601cc31c859b180a0444af9405b8c82190c5f4403f803601cc31c80e88037006c02d803e80c30004093401b81ea004c00d86ad0cea00fc25383530002004405883d90b8e538492f403f96562b84129801b01ea03f403580e709c22f94aea803f0bba01845d2406b95c2094c0358fb509c235b207ec01b1805039e09a8ae08037006c009865701ea01bc073904301fa016c62740fdabaa094c02d8ae081cf006c658406b98322b0200dc01b00d6039a00dc01b01ea02c412995d501cf03d405882ad1655006e07a80110b361ab431c80010332365c00d406b802603d403780b104a601ac3a587e5169e195c31f80850cb501ae96a83091b2e2b1200ad2332baa2d02008c0111656004400a865116750056092805a80230044312861900d637e40888014813f3ed440b8be0810f04c454c4015802a016c035c015010e03f4099806b09c23082035c015010e04cc27080fd0026027c00886ad0c32039c0358af71a6632e4684813115e104ce07e8015013e0044356863b0c3204cc073806b15c2094c42d92ce8267302c07ec01500221ab433a80fd041204cc036813584a604b2099c015002219d435680fd0412027c03686250bde14c4129800109ba3e849bf82c681fb00540368253013e021c32a863b01fa13845d2803f1b2e04d43a587e527b900fe0368253007e2f9207ec06d04a603f4096cfb517c903f603682531b2e523c7da930d102e2ae200ac09f002a04b400886510002530404386ad0266003c9e883cb07aa105420881b50b2214c407e413380220004348811b025a027c00a81330022186404f80152be6094c3568dd7247a09ec0a986a706aa094c328815502b21d0c09c4159a5623b5c5b44155802a194404f8d971641054e21780110c3257cc04386510a6e3c643d791d1027104ce35680011bae0a8c1999205034104b600a812580221894957811187b2505c72e85c6802b19445a98125010e00440888651013e189430c8d83111237e41648a01041a087c10a95d90029049600880010d22046c0888651298219545e680870c7604941108a00824b4f64271879719a61e843a682f52686053c18a85c309b104463288ba881fb2a4c4a58b52813f027c07ac0130e29021e3288087173503a61a595f2810f2e54074806d04a6004c38a80870c4a044405f40e9810e004c5ca87150c4a066407e80bf97ae022eaea8be6810f00445ca86550c76022c009871501ce02c412980bf055a021a05fc7150162492c2ef83f6810f196c3ee87450476312a035c5310501005607085f1050e03a2008c63b037a01ac00a871500222e4c32e87e30f7e02fc6c780f5010e54d46cc40f58022358405fc06b002202fc0de863b0cba1f743a280f500da094ca528c9881eb01ac00a81bd002218ec5b78b930c4a066432e87e30f7e15ec3069430817f2cb4008c0bf01ea313c03580f5037a02fc00a863b0caa19743ed874d0fba1d146508d7f1af225cc6b68d29102a04cc40e8011294a055409281531aea24d467c812d23b5054e1e4934281eb18ec0de806b0cba1f743d68799017e1894036825302b212bc9dc88270796011c9bf8b2b0302054c07a8c9e82b302fc59580bf00d601b4129863b037a19743ee879902b2130409881270c7619743ee87451f6a2af449a823a83033ed464d415980da094ca2f87dc82ab2b84a468ac0825b1b3cae540f58e8a1e6425f9445294902fe035805b0c7606f403580150cba1f743cc80f50e2a021c05f83cb277246f462f949d15e601a460e40bf81ea01ac00a8715010e06f431d862526fe16d432c82530fba1e643d6812d017e57dc8de8047024e054e8e29153092e46ca05fd37f0cb21f743cc80bf0242054c62f95d5196d054e9bf86590fba1eb43a28715095e054c40b94a518ea365c5f44153955620f45ec412d8fc61efc38a949d024e54d461a8c4317b2503c6cb8c3e824f1a4408d40f580d6005438a8087037a18ec599865d0fba1d143cc89c50796016c9bf83dd00d6005438a86250c52577c2da825302be2a2caaa94f92235039e31291ca810f18948a2406b8ca22cec3288bbf00d619445c5406b8116021c32881bd013e31741298b2100d2)) (q (ReplayFast.packedGroup 6 0x1c940208e5512423de41d883cd013e13742018f6929761e0c75b843103d6079c32594d2813f0064344868b0d063e2c25e847d03ae1cc483781850755027631c86370bd501ae0358e2100923832047c4110106006471b8f1b1d8203ac01d88ad0b0648bc03b84610daa38b472a4083811e020a042d5532c11020e05d80830bba18e430e86190c6e174c82140738c7201ca041c08504a60064344868b0d0618dc04e84050806504471b8f1b1f1600f4041847d1f221b4c37e818525e204340878e891d3605b470981371401020e31c825d013e02742028403010a18e404190e71361020e3458019108210142018f8b273a504471b8f1b01d6122405385bb037e05f474484cb02023e3c2c18e8f03ee1cdc0418710814f041c0be8e88813f027420284031f1638dc0b79411097a18e4528409d813a027c05380bb803218e4345823f134602d68ae825c814f006478d80eb1ed23b84b088f92813f18e431b85eb0c72097400c868b013e08fc4d1915c813f187430c85da813b021431c86371c4a388471b83af08364f542f58e2f0b720274702809f1c024e7426487c91c65027e31c81790689027631c93d504ba006434584cf273a0fb47008781068a45fc9e691a502ce0ea47a681d31c1102160428f25011f017400c86390d160974873915b07c211841d440858c72187430c86371c32023c79a85eb080a106c2dc8f271e62176c00c8f0301d61a243458683010a3cdc1b2848302de0992047c0190c163c0a044d025178d01ae01e803b1d6500660358019012200a40469349267d021602c827c80df34bc6e5406b8c321a0c03792f301be0b4c17886210d1618dc18d8f2100424bcc19e806b152d01be03783a5010a023c0448e18811f05ec2068421030639e47938f31099e07e2044c06f04260e741d281670d1218e4310868b0d0602247568a1304ba4f5419b93cd1c9221741b292d303823a42044c06f04420e940b380850d121a2c34180871e621054204841b030e05fc7928f271e5a0d9473c83af08ea03b4083839304ca02ec00340878c6e2bfa037c08701120e94037408981fe3cca043c0850112021c31b83232a663cdc0478f310812106c7938f2d01da584494e8006811f07f4344868b0d0605b40b78e79160a0d92044c637074a023a043c63708321084206841f1c22021c04483a528b63cc2044c63706464ebcb0295991e61021e31c89fc810b021c31b9315010a021c07f86371e6a4c5c0378089011f086ca2d960c81170c7c75640898c3a565417740878c3a0224aca808725ea3ae407f80e0810f088404280870c722ee2043c089011618e40078bc9010e0cd48124087801e16cc31c8d2f0c3a45140438cf081170e9479a408981120ba498b8f35031e3e2a044c6390c6e37da043c6390e0501be34486390d161a0c0a1806e80d7187403540858c7218dc5e340738c6e410a037c85706c901aeaca871480cf1a4c5e44061850e56541594057a5e2401a029c12923d900fe8f48601298d006e46d9560802b03bc856400f81ea00545ca8015003600fc007960b151900fe59a80158036004c029800f007e02c4129894900c2015c00a8b2880c32d845938fb5038a2ae202bc01b00a6252405882530cae015c7da82f7010a510a02bc59b0026006c0078053007e252483e86570636001c03280b104a6492c32f87dd0fc61f943df876f281e30c48a280b4807f375c0299139051a006c2cd8639002219d402b85af22660a0c1e582ff0c6a12ac60a803e80af166c0448253001e006c31c80530022177402b918f0cbe1f745848745025a0c0c9c682f306b1015e2cd808904a6177402b8a531665015e657865b0fba1d14aea8309010e022a029c05301ea17948624053801e006c69c403f8cba1f743cc84bf1805003e007803f01ea004c58d82eb0c72577c83e93b300a64d3c02b81a70346018414b829306724c6452740618a660f7c05381c280af03d46d18b1b0696015c1bc94be80af2c6c07a859b1d3a0222029c00f007e2c6c036825301ea014c2ee816880a7166c06193d0807f0d2c07a81bf0026195c6cb828d0bae00fc8be82b5267617ac81f831b21a6405c00382c3046e39047d6804f072100fe04680a508b2069c453400f80c203d4007803f0026004402b955f0d5217c4992862f00a6322495d4057850e3b74354403f80ae006c01f853725da34bc32e87e30f7e15d46bc4061807e2c6a02bc00f01ea0044220824b0bde17cc31786310c3a024463486ee807f003c07a859b228a003c07a859b0022006c01f806d0bde18e402b82411bad015e8c7867504b60c0431a85170a3a0de4350403f81ea577c2cd86390a5a19d41a88069079e01b412b808f1d8a0c046eb923d047255c4a66400f803603d401f800f00ae01a403685a924ae094c48a894900c2019c32f865d26fe492c30883cb22ad019e59587dd0e8a08ea030ccf52a064ffc6254057801e0184009805716de323c039884a80af02742ee800f00c20d4401f80f500ce1f748ac865d187233345a2899b1016055c02b81210a6639f2033c09d0bba003c03080f5002601ac3b587df22b233345a28cc100ce202a035c06f00d5027600780610026197c3ee87e50ede01ac039806f80de33040338ca080e734fc0338d2880df1d5c3a2835100de3f140338c6680df0274129931d19f101ae3a28b6f195a) (q (ReplayFast.packedGroup 6 0x504c69b408b95122d24598808b0e8a20546cc8a8916922cc40458745102a36746cb8b1681171da41c78361023502260028118810f0a84683407783fa2e7c59882631721014e0298077176902160088a62810704c46cf407796622e0c03b8baf00262edc00b808307b24dfa041c63d05ca365c12680b080ef2ebc03b937f07b2301a03bc27317b5014e05084f907b6046c544805303f901ce215842d1c1e0fcc1f04053973e2eb40298b9080df02b4035c00f1791019e3a1874522be1da426b869680b744f4302944e808b1d4ca2a95630bf2011430d40418bbe37d200cc63d0bbe182c2fe9389256a311c6478ceb0fe20bd43ab83110fa60ca2002c00500821a2c00c863901f20d5c58d4041800a062c00286390c6e016c20f84072966010202dc0191e6e3c0c3038f2c8083410c79a40058082001400c805b0b7201cc0338e151dd23b2cae8929524921b4c00c86391e9201dc03d8ea9006a00e40b393d5028a397a033c07300b616e40208005003218e4345806704ba4f548ae801d046201acae8806f1db60af4a8392bd24921cfc36982e30712020a037c0192ba21a2c31c825d22ba08c400e93d50b7201bc1c4808500ee01ec01c8167028a0f1a042c6d30db649243a0950705c60aec763406f80321a2c31c825d22ba08c400e93d50b72020c36992492a0e01ba041c07700f600e40b381452bf901ae002806a80e701cc98d8689000a09048ad805d08de18e45c340738032019c75480411d96385400280c11e25019e002806b008200140338edb00df181c772406780b6019c01d85b92a3249243698f9080cf001475d86071d85016e00280190c7218dc2f5904300de3c6a020c0190c721a2c020827900b60abc58d405b803218e4345823f0169010602d80410125016e033805b000a1734037cf830c0e3e4a020c067000a0104035ce2b0c0e38ea020c067000a01047af86071ed9010603385b9000a0104035806f1eb200f40a687850dba3e42037c60700cd01ae00c95d10c6e3e147a8848304ca059c18f8f2c808300643458041056e52440358ebb1ee200ec7d8406b8c0e3b0c7be803b1f223d1c96140678032001402d8f1b0b9a3c2c789806b1c8a019c75480191c2a00ec0028f131e1603b42dc806f082a3c248b6814c80df001400c8e151e16109478b94911e1e0ed405f406b80323c4c03386390d1602540444067803218e4020827d03b63c2401a83131c89016e00c805b000a3c4c3018f1c80b70014302860f1f09010602e827c800b019c00280411c5d00160338019000a3c5c020c6390c6e565a002c0730106016c03580eb000a01dc36d87bb0c7218dc02085b90bc201bc52e84a1042a2b82039c00500ce18147c6405b800a0fec02d40678806001402dc5dd0c72187430c86370ba2410a020c073000b001420d8e370106103c03580191e363e44369877b01d6100c7b4804100b615fc30f8f932c223b8416c88ac80b7100c20d8f69081e3d5c1d78f8f09020fac1f484d31d1207fc2dc86190c421a0c04286a105b24a6c13c93c4800b001430e84870bde18e424d8d80800b020c31c8637000a3e2c75e8405014e17aa002c05b0082020c0438091011e1044035809d011600143698f9100cd001600c877b2492027c04b9519000a3b1a04fcea1252a3a9204bcf0b1d963c241d78096813b020c020809d048e496204ec0190d160abc049c6391635023e00c808e8123016c020808300321014047cf1b1d82027c045c101124d021e02d808300321a2434586830b72021c20283fb28223c6c03580eb00ee1b5439283f9075a022cae1847c811700bca348e2302ce06fc0d696031ca9022615b8b1a810f022421485b90082021c25083691a4a0212044c5b90139016e71b86390c3a186431b93f70106006431c868b0c6e016c25089a3055e022202dc0871c5d0106020805b0806106ca59404180b616e40418041011e38347608eb5082201ac75983af01161b4c3bd83eb09063b0a045c0191d5203ac31b807502ce022a047c08f00b601040538e251c3a186434186a31c760244719869309922eaa048c583010d023e020805b0b72006401d80931e163cfc07582bf00ee1b4c92495191daa3db4002808f1de63d9404882d51159024e02d804101261044a5940938076016c02080a70b72006405d8f3b1e120afc07580770da61dec0498f551eb243b42c195f8812707bc04940bb875e02ec05fc03b0b72006403386d30ef60fac2418f1c80cf006403b807900ce059c0b787311cbd02ee1d7803b0b7218e407580770da61dec1f695f909422e1a053c5b900323e2c7178f171ec6104401d80eb1ea601dc1d786d30ef60fac2418f8c812f08cc9b340418106101471b8f8b2822021c760803b00323c6c07580770db21dd436a86e10d121a2c341856f09420104053847d097a05bc27b8ae1037e025c3ec8e55039a3a6a053c583160a3e3c2658e8880831a243458683273a11f43978ec100323c6c0208e54813f001477f409389020e52047c1ef090a0e52033c01901d60394722405b80b618e431b85eb0d06186435286391e963e4c0338f8e80b7020c344861d0c321a2c34186370916023c0488093018a033c06885f50d462934444805b15c22752047c53701060064047806b013a3d5c71b8f1b1d823d2c07582bf115a160c03b86d30daa1b5c3bd87710dc2) (ReplayFast.packedGroup 6 0x148400c411f8a4a006208ec4390031046e2208018823306c400c41158a3a0062089c517003104462248018821f10f400c410d8a360062081c519003103f60d9801881ef06ac00c40f5896e0062079c4b9003103be296801881db14a400c400981b60022074c39d1ddd0026068800881ab0d24a3e40cb82621f12060cb7117560d845a340bba9d62c5205cc143018a4152039c3f500e5003e0078bc6816f003c4e640b1801e2a4a056c00f16d1021e0078b8a80df003c590406d801e2cea035c00f1735016e0078bd0808b268c13a8e8b00450106a5292d50229005ea5292d517c1004e2d082872b2a0b6a007c00f0026005c5e94013802e003c5aa80450162094c009804109d64a42020c017001e2e7200bc017008a016c0208d971731005e022805b0082365c5c4801300b6010400b949d00d600641358b3880d713ac0354017808a016c0348017008101ae91587e30f7e498a02dc01305422c52022c06b008a004c91587e30f7e46442ba40459c62004a020c013008201145b1800f172a2f24275949d288e2a34090805b016e2c6a02dcb87008b016c0208045001e01b403793ed04a6286c952406f8026197c3ee874525aa094c05883c080db01040098a7f293a2d6a02dc01309d601045ad805b26fe0f645bf405b801e004c2758b9d2ac6094c0588b98808b004c02280692a9a011403483d926fe197c3ee874500822c7c058919916190116009856f129201b412980b900832cd4595804114f601a45844041964e2cbc009800f01aa2cf200bca911b2e29e2009c041002e016c00b8041008a2c6458480f71aca2c44009944d07b208846e7937f018a4e9a00bc0450082195c0378087002e2e1c04b822102860c7c0628e62802f0d3400b80bb00322cac5c48a8316b203245bf408780de0114020801316662ee45a58a8b16c22f0413f87f31726092409885fd025501be020821b177201a45c24045808201bc04381bf043601145dc408780de01040438b3317722d2c5458b930262365c98b812a810f19ec04b8b7d1656094c5c38b432baa365c98b406f80822c6407b83470cf61ad4588405b84362c62022c041008a086c6cb8bbc808b010454580171505010603780ef01da1c54037804506a201a46cb806d04a603d429880ad1bae4b1413d8b8d00822c948f38b3e8083010402d8b27010e0304124405b8c7a529403395d4808b01bc0228a7b14fa09fc3f9800f01e62a52022c0ed00de1c5432b831b001e011438a8b3d16aa2e740988d9715e22daa022c63d01962c946cb8b3f008a047c02d40cb86c201040748b372746001c3e9808719c6289a043c0cb010d03d60378b33169609fc3f9800f178203ce0cb860128b903b603780ed01df2ca45a08b6f0e2a02c41298fb509c22dc2076c06f16162c240078b2301d309fc3b588fe80df2d340378b7681cf4d1c9de40d98a3e0062067cce119f9032e32191550da21d6430293da8183190c3f887f30eae1d441e840578426015c1a780cb056e384402b834f01960abc98882b7014a036466e82771986019415e86790cee0e241cd8f4f010231fc2279523255a3a8c06040cb80ae3f441a786770cf6084c0659333003a5212065c2131c220c3a02bc21325ce09dc1a7839b01020e9433c867719ba015ca908d170c0e35da02bc67f0cf219dc33d80ab122651bc02b40c188e20cba05fc129118e138c38640978a5e025a029d10d2212141484c400189f2014c16e80bf000200641e5821516122c2c53c8b132992252a029ce3d00a64e8405f86510d6217a414880c1080a08544c2926f003e52d42348c0a818302fc9d085e901821094061c4a11815030671e80a11d9102fea5480010e6e02fc27c80c1044e439c06194a8818b044cafd40c38d6205ca05fc4f901861094060805d09f24e842d6825f0002194433a80be8187030427c86c91c79030606080ff018251e427c80a105dd030632880c10562030c95180010aba0bea061c4f9043e0b72060c0c10d1a0abca4d80f30186156ca5440c392124782060c4f90182085416e40c180021944a54855d0ab62384065810327420b742f480c126c217cc5e240c18d620a4471e80c10d620a44250818b2681030600086510d623dec057801f24de1cdc2124005800a0efa05fc005294102ee00289aa816b00149a740ad800a2e9a053c00522d5027e0029570813b001490b4097800a39d204ac00523fd024e0028eb081230014347408f800a18d2045c9df159604bc55340879b2e2c9a041c52b003101de6b78a43029e328a029c0a1063101161ad804528ad00665d78b17003201a45c14019962e020c00c80530d622ed2029c01900a602245c1405380a62dcc03b8083176901de5d7801900ee13f408e8bb116be006c08d407780ee07f2041c05316e6020c5f58b31001e2edc17a90f10431020e5d780530e2a2cc40078bb72a96020c1b0835b1b2e31da041c0830cb64fb40338253294a2d22041c7db0fca457c3b78db7256901de5d7816717662c5c6cb807680332eb40458053003231145698ce716de04c44118d3680332cc40458bad1512046c0478019010e345200cc2f706b6353ca9d874704a600640488a03010502462ee93ed27a2379200cc0531bba006496d408f96be532c17b835b003654ec3a3813104a636d44d68d9a81172eb45a48a8900a6022c6228b6f0262)))) (q (q (ReplayFast.packedGroup 6 0x38e42aa92e7248e014482c907f214e007401a910b02d6041c89084f90816508c4c5911124ae07d41d7800721fa0c341db403780e2018c04b80372021025e00181670452077c0eb81dd1ece12d2031c167012d00de0b38037128a41fa01bc00302ce08a401b80e500e2052c25a81cb2136000c0b3949321c2079411481bf2ada018ca3d947705be026436f86e50716072429d81292245025e00784f92242025c82c92e320fe05b471c8fa8812f05bc0b58fa90aaa41fa018c03112d60a2465e408b80060d244b591ee810b2e745d58b3d011604c40428bc128262d52045cbc9152a2e340348b22810b2e345e9800f0d622f2459e88b10cee2c8c4e58089152a2dac0648b9c80af365c0794027971e009c02b800316de2e4c73d8b448103003c17a94a50e8e1d241aa87bf20924fd202bc003001e2e7418582c48087003c00183490d56194414693c70a99009e0078001173a003c0018b6f0d622e541f28b9700362c4c5ad808916fd000e00780a1000619a404086b3004e0214021834f073e2dfa021c057004e010c05f8b45150a0dbc5c74085804e2e52021c043004e2dfa021c00f0142000c3348081012e010a03bc1fd16960b245d0405784e2003a013c00f00060c5c05f8027025e07f2013c0271616003c05080030cd202fc26e82f503e613141e580570106022a02bcc0b1df23032013c00f0142000c3348081062e02fc26e9475004e0bd40f984c501060f2c02b8a451df2290202bc00f00060284334808128ea137405f802703e60bd426283cb01060b246b68ef91711009e0078003017e028426e80570106287c413879f0e960c1418482f304a6009c6688c7b226e46fa013c00f00060c5c05086690d66009a02bc00f0006028433480bf09ba329465093d127fa3be2021c00f00060c5c05f80bb05ea2c2a001c043010a03140078057010a010c0a18077017e07f40f1811f000e000c82f80b90b7e418205cca8f177629ac5a74003801e02140f1811f000e010c0a180a108361084204841520b23e5c82b80b908ea0ebc00186d30ef60fac2e29060823f021403b804306bd015e03b8ba5010a010c06280571756021402181430bee4182042c3db001d01de475800e80af02d403b8057001e010c1ed81430bfe215c8304077801e37fc20d80a080af003c05a80bf00ae010c5ca813120b20f6c0a14057810a010c05a8acf00ee047c02b80bf1046003c02183db0189047e0218a84816b0654007407780862a1a02bc00f000202145b080bf00862e4c05084dd151604c4ade87490f3a13042568ba08087003c02b834f008620e43598675073e477c6134057801e015c35980b500ee04e408f8ca88273003c03b80570d6602d46b9411f801e01dc3598057016a084c524800f00ee015c35980b5017e05a46b4407780ae01dc007821b17261acc05a8213017e327c51f81691ad5047629b853d01de04e203bc00f11d648ec02b86b3043602d410b8213069e028426e80770a6e047a03bc00f023a015c109894511d61acc10d80b5042e0d3c05084dd0282047c841864500ed050600780570d6602d42a18c9a823b003c47580570d66086c05a867b042e084c1a780a109ba192408f853d0239047e4a285752a821f041aa915f2716047c03b9082823f01bca6b80ef01ee0cfc056c633023d015e05680bd001e2e1c41c8057184d02f62f4800e815b003c04086b3023a050410d821329ae05c405680bd16c214f472340bd817e0bdc0b980bd0a7a20846ca40bd801e02fc05084dd017a287c5c94173817e14e49ab8b9282e344bc8918603226102a606380a88283003c050840f0836239431281410b5e14cc10d921d090e17bc6c04141801e028420d88e5069e1acc8e640bf9656003c05f88391671015e00786b300ae029a05fc00f017e419c59c40bf801e0f6c4f78c6118aa2abc05f8c38817b0504599408b801e02041d092788103003c050867b0cea188c79488e5062e13e4a6b8081028602f46918f231916022c57a89ea817b003c040862311ca0c5c05084f9083a384470391a91b910206007862311ca020491191888103003c31188e5062e02f45fd8cbf001e3ca433a80a109f2535c69181ed00c60e6c1d28bfd0102337415f842f255a361c24084d307064a241f785bd1aed02560078f3d012a18bca1e4169801e053c17a80a109ba05c20afc0f710e505665b78b7109be2dd20abcf3d04ea036c3604155968e2d2c26f8b4482a7421c89884cb22590536003835d2722132c86b412d930a0362056c0ad14ca29b2056c54b0159046e5d28cc90a86336207ad21f21a24e441f840b78a72137c68691308163133c5d240ad8a7a296a043cb77169a2f24a208b3480df1724036c0db0ecd01ae08d8f8880b704c4096400f810e02dc007805b00de365c0368069015a02c4064806a81e72d84064c0f30192020a079c59b281a56f4064874302364ac42fa827b051646e40c980f5023e03cc019411d869e03bc04840fda2ba08fc98740a9974a152c6f940a381060d2415b80a9014603f407980e1023a047a09cc0f7003104de041811b08cd04d6808909b03824162088c02d05fa46ec1208def1eb903d607a8111023d04ce1a58371068104b625684c28117022c0fe412b89ce150c1b0819a80cf20741b08066825307dc7a241278a0615b2092c5030975048628181ba8033) (ReplayFast.packedGroup 6 0x48680590f920ee41ea046c1d923ae17c46c0845f0106535c249405382d202f412f824127aa439c13081d9011a475c0e8853308be020c10681470242535c0b7805303ab502c25e802683a3475c34681d901ce48440ea83870061023604c86230c4e02f412f82410486439c12981d9012611bc03a842f001a0364046816f019e08cc880408d88de09841a48343143a064c1aa954500a2326c01f8c4c806305bc0679036803b07444d1820b003a0664110809903b64c3a00ec1d1011a09d4745801d0b5200c4132c26103b2002c132420b844a08ac4a141d1934607440cc822101321a1c10580fc84cb089c8824263885e17cc00381b503b205a413183ff007a17145d28df109be3432131c6072196436c90c8847077101d60ec823304c6458c91787d100ea4472131c1d90466098c898917b00de447a131c03503b208cc30390df0d7a4392119c1b5007a05a42648ba504661cb401a4233836a48bc79e80c7040702f45c3403da1ba080c01e803480eb04046c9403da23201d40ec9163222a2e1488c82c128e2107c20894731f4e441c075803d0a9215146b940758c0a445a01ec03d07161b4c119816700e9080e86e8607223105a60b481b5821206d20b4c1d9040644a48bd806d02d2438c0ec86b6840707641018ba5010a150c5dd426183b20212101d12d03b217dc04241e7960a080a023c1d3008d077e0ec910502a6083a071c1a903b2038c10781e703be137c89691130b7a44aa12cc227206d00b60d09062805300b4014801d0d9a0a4c2f8420d8d1a044404140cf819e0834654425782de084c0a88ba08007000c486415980060562043c003010d030600180c08267000c2a6400f800604ca000c001001d039e00180e6819f000c06742558006105a127c00f00060b12126c2ed001d092e001945282eb05d400740e381c6003a124c00327490136026800e848f11b4007413f827e003a11ec003297108d68fc800e8467000ca93422d8006524a115c0031d7108a68ef800e844f000c962422580064bd206ac00301a9088e00191b4844345bc007421d80064ef210dc003266908660018c00842f000c68c421380062962107c0030e0908360018ce08413000c8224207800641ba101c0031ecd0086001802083ff419c00741f9983e003a0f9c003269507be0018a1483db000c56b41eb800631f20f3c003153d07960018f7483c7000c9e541df800632d20eec0031371076671e800e83a7000caae41cf800655b20e4c003190d071e79c800e838b275c00741c3800650ea0e0c00325e506fe6ff800e837b4e8400741bba4d2003a0dcc00324d906de339800e836b37ec00741b380061f820d8c00306a506be27f800e835b13e400741ab89fa003a0d4d181001d069e335800e83471aac00741a18d62003a0cec663001d066e330800e8333194c007419780062d020cac003157506360018d4c8313000c6494187800632120c1c00316ed0606001888282ff000c482417b80062dba0bcc00316d905de0018d2882e7000c540417180062a6a0b7c00306fd05b6001822a82d7000c6a2416980060bba0a5c0030709050e001822c8283000c1124139800608a209ac003147504be0018c488253000c6a3411f80062dea08dc0031a95042e2f1800e8213179c007410780063242079c00317c503960018a22818b000c61740bf8006323a05dc00305d502e60018b78814319c400740998cde003a04bc003161d01fe0018a0680fb000c64b4079800631ba038c00316ad019e001831880cb000c0ac803f02a9018e324806680b3000c26f8b7080ab000c136405180062dc2024c00303fa05540ac83611565011e0018f5a8077000cb13403780062ca201ac03503fa003c27f9121007617a42f38037253641fc02382151746132c267912322223b8c206801f27e60642023c00f007617a427f832a8077003c01d80351bfe1f1c0fe84ff0ce2499c18e403b801e00d401d8d4103f900ee00780350076099c71e403b806e4a6c01a81fd001e00ec89285e920fe439c27f91210d86097c12082450092448c7719111099e011a024d07f0996011e5d291270be2265a01dc00f000617743e3803725364f4c003804721c24bd475c9127274a15ac2df830d0236448a01bc03b224a00dc82840478c0a449a01bc00f000600dc6a084ff0076011c9e980070ce218a48928e3d05d60a7c97a912706864c042df8a9f21f9011e007803709fe00ec3388625250e38f42d8831c8077003c2f48b1b006e00ec893800f0006433c02384ff1c7a02146a0800b0bee0a345bc8b6506b655ac87e4047801e13fc71e80851a820a1c00591268077003c13d8047006e350427f803b000e01243378687033901260078003006e13fc71e8d410c523a2c1a192c521f900ee02390a7046a00d474086d30e4600ec7d484192216012412a403b807601e2023c00f0bd200d49a390e727aa09740288033048208fc8678007008e3ea474086d300f63c34075901105524382023c003001e17a49a393d521ce0144019823f000e019412090cf046209741c3803709fe38f484d807f083210348859111075e015402383310e7228d48f84047808e38e482c40558216042483f817720b10146007803709fe448484d807d00ba015402c8fa92216404409a905901ca1f6201bc1fd006b00d401b8fa8806b003c00180f902ce)) (q (ReplayFast.packedGroup 6 0x24e40b440058922076410b80df130a000c00280bd25ee06a405086870c5218942d8822304c900160b4800304c22c2c0c18bb906c215c48804003803a0764003800500064a6c006800b01ba11c41158163146205940b3811726da089c7d2909721b2414c15e80eb00720eec0f491010916076412c400b801a000c94d800504c207640058a9d02c24b8c08b936d03fa5614a0582271bbd002e0068003003a001c0da81d90016003c00a822502ca00bc1fc8227219a23ec3e94015801e002c0b3800d000a007400381d9044e3e9486c90cd057a03ac11b8e8300f5003e005800d000600140da801d03b25024017815b07f20994113828711c20b2a005c00d00064a6c0da826106920cfc1a08629051a08d40b4800b02aa05641b09104801b000c94d81d9042e074c7ea816f124e0d0a001c00503b2003410b81d302de0d2407481f5001e052c4848191002a000c0eb82b2802b0d240d08089046a1cbc31280611711003e0fa81fd121205040a183b3039606848d786290131003600281b5001a003c1fc802f003e00540108145033d00860c882151c45005600681b5130a001400a822d032200840d985f306a2072c1a08264802b05a400681b5001e0fe400f802f000a098400a81450091005600681b5001e0fe401583bd130a001400e81911c4655a44c3921d05b6383c1428014801f003400280d3019a0374115848909220fcc007816d028606440e5813b027a00cc1c385a91a1604fc09e800500e600560ec83ff1d2e00c2007c491091208ac0d081b7038a0e042c880bd0a6208240c8872f05cd003600e8007036a005400c913b001a003c06e80cd003a06d400c800503b2122c247842b084a02f401294d702da057c07b80ef015900961a482770342022404c8629067e012c0e3400f801e00740da8019069253bc00281d9004a06840db8089013202f43148cbd067e0a140f8849f01c21094016812702be087c02f402d805a012e1b691d8804b00740da80192276001c00a81d90e220032007c01d036a006489d8007002a0764112822b01fe243c65e8629013206842b5800d84c207640058153018100160da801d03b20014112822b01f60924487800d0aaa003c00c8cbd0c520bf404c80a1047a02f4950400f801a001407d822b036a0ef420684070352003c11e4019800e07641138015a0f623ec87d80b121fd0036583800501f6384402582250456078c155800d002a006405080251d2605b2012c0050032028420681d901f6384402582250456078c155800d002a09241309585121e00740039323006a3d3c1a082570ae203d200cc005036a07641128249045603ec48786290c4a32f40374015842a0714057400d83b201b409381a1046a03b48e64005803a0764002821d001a107c20c80150342026431186290c4a00640e2852f009a506411785551c7207dc23382a72672123c12895a9024e043c0194019802a06842b7800d083e00d420c840d000a076400c8ab7283a0ac42c880f900a600942aa808c804b07640298035003a001c13080750b92423c24c80250f1d01d60da8287050a0992029c217299d0096012836306ce061a00cce1101e2012c10a80ae802b003400a840d083e077401e816920d2133c5c04015801a106420f8005002a50742374015801a014c0b4841f006a106420680bd000a087400e8007036a07640258b0700ea0a9c00a8285277e022c00c8083177605346df408383b215c405b93911749006633d80830032119c0488119021e028a045d4d700aa020c2338239021e24ba00ac03503b205bc00a94d7026e099200ac1d902de05a4130910f03be005412b8571222a420c267962c80eb0abc1a481d902de4c3c04c8625036a01be2f8826480a7003420f8419000a0764313862d0c5e02643428687056e03c4025805308ce3a4c03a809303b205bc0b4826100de022a049c09f028d01d6319825480a7001431380990d0e0adc025863303b2003420681b500a63d3c06a405380ea10bc31785ef03b205bc132400d800a076405081b70c4a269c19a4005836a00740ec8005035202840db86850d0e189c314862500a6101c20989cf04820ea404989131242126c067800d02de038c06c80a92201014e00281a90d0e028431486270d0a06dc02781b503b2003c200805307b2097c12083a912261174067816f01c64b9488140cf848232f4088805501b1014e0da8005001e10040db8075085e0284312801d0bde014a049c1b700ea10bc0508625036a00742fa8053818e3612007c0a10c4a06a434281b5084616bc4e789850482119c2fa8d80800b013c13081d9017a103420f841901ce439c9ea825f0482014c33e86850d0e06840cd8005075205a4078800f08ce3a4c9228125022a044c1c3816f01170754887400f806a00740ec8075015e04941318233226200c40368103001d014e02780bd04be090420c841f081a03e49238053042a022c346852f2421022e20f804f01f2103420c80530ade026431180bd04be09041218231006a4f5487380e703b2024c91a8591156e11bc3af808b01c2049c15c80cf064a0d0c086908f09321e4494b92ff21aa181c86540cf83b205bc113808da1fe048487d408b81ce076406f808b0061014e04c8623017a097c1208245006a4f5487380e703b205a402980df01ba085c0458165011a024c237803d019e) (q (ReplayFast.packedGroup 6 0x1aa003c00f000e0034015801304a601a4004800504750046007800d000e00ac65080bf024631ea007c00d0056004c129825d231e4d4400b800503321664082825b047e168a006c1f30049001e01281f3004a00ac009825300821d243ce824f02de00140cc800704ba00bc72680271a7a166446181311cca023c1e5949e800f004c129802b0082001401287450ed21d0c8af824f02de001c34b85fd0c0243ac1c6803b26ca047a003c6130c92009c3a380bf032a01e40c4818702fe0322002c74322be0094982824f02de00148fd8696800b1d0c8af8025260a1d143b480130bfa1804875838d0076046c6eb81c2800700ac012801304a6001c1278175033218ec001853101da001400680410e86457c34c9305004100160078003000a001c0ba86290026365c008400f800614bc5c44003800a001c0d0802b004a004c129824f042a02740ba863b0332189c0d5816f001a0684020874322be1a649828537174a000c0a8854b025900360ba86250392083c10a804103de1d243ce805b289607aa002c0070026001400681a102ea188c12e81b1094e2c42002c007000a0854009800704ba05d40cc9205002a4c646eb83550056094c0138023294a003c18440238c760664012824f0e86457c0a48696800b004c00381750332481400a931904b64d440158253004a530c0118193004e001418487490e3e347c53c4005801e001401f8172805f05c401f8a98802b013c02e801480572cd459c81ff1655004e017803100664f440128013049e0524015860b29b900ce018802f004a004c5a68bc30c160f5a018c02f00264e5c0128b4d166a2e5458d806302622e1c10d8a8c805f060c9e8811e80574f445a84013802600aa016c3c3166d004e01280310026060c1b08b4c802700cc0188007005a05d431181a1049e00bc04480a702de009c059801320c900ce5c38031800e00b40d581a1037500b6016802f00624f440348b88806300bc016821b170d00be58d93d1163d00b6016824f004a2d2c5458b93166604c440a874322be021c9e8903d02524eac6f8402d804e00ac1278025005a2a449e8833514f100b6098802d00a2504c0cb402d8262032ca208b4680572ce49e88b34804b093c04240218a962e9200fc5a906920a3489d80e922b9000e0f68002803b0e9c0014019833a000a009c1850005003610a8006801304240018009031e019a004c199034e068400482070032004c0cc800c802706f40cc81a703420cd400c400dab461664af74009800600640cc81a70d0e001c477818502fa062c34281bd04220814006822b01d207046ab82cf0012004c31885a50b3232f400e8193039a092c129825f00ba089c65e8c6b037a06640d381a1003e4acc0d381a1037a10b424a8b5d010a0194563401f9666084c9598b60803b07840528e52801b06640d38019003a02ac00f800d207a094c0de8085168605e401f8b2a803f000c0038185003206640d3868711de05f400e81cd014a394c2e9401d8332069c34380190566268c2e985990332069c34380190566268c5e281990b42174a00cc1bd0032007400f8a09183605ec5f3812b1821007e0de8019003a007c0108a11140a035c5054021804200945f4956f17a9009606b81a517b100865f88c2305922f7a00fc1bd0332069c0d08019004a007402386870042007c276908b00a2053c93f807c804b068409c86870d0a079a00fc1bd0332069c34381a100320074010813500b2007a010c07f01e6011c0e78139004204bc16480508043079400184ed00420cfc319815d023a1c441f380508043064c28480f6803f49fc028401d8332069c0d08c09289a309200cc199034e068458c8003037a062c00c842b07c610b41e58b23162a191c2a18b1309be431a00cc199034e06840de81010032034406d922f289a0074612808504322fe4a658c20803b4eb458f401980320fec4618b1a803317540cc81a70cfa025200ac1ab1361004692091bf051a4f540fd8fba800f019c00140058262009a001c0050006001c00c400d8d0e268c07e82d125be04ca003c00d000e000c0d78109037e07f4042801502562c94ab78b44801b065c0bd800d000606bc0fe400d806e001c0848051037e53ec0424007801a001400181af0022007400f805102f600dc00391d503f9001e00184dd020e0394062864b26ae4f6403c8797008a457c3d080072bb617147e9807d048e061a00fc005001a004400e8003035e13740fe85750f861e6400f8b25168e4f645a2401f800613742ba87c122be3a54042824f016a106c20a8b1b1d2e2e1a008c00500220076001801997262ccc0d780768023000c0d7800d003202140fe8011034602d40c18b1b04522dfc7cc8b2a8033150c00ac05103fa2d1c5c781a5165d0036002800d0005003e9f38b24801b06bc09c4005835a000e00681b7017a001400180c2801b000c0058169036a00140ec81a901421a1c314800d001e0f8c2648015000e007424580551e862b7c1008018803b06d4001809b163900560068169001e132426781b503b23cf40ab806d2105003e0b4800f002a00f41268938802b02843128169000a268449c400f800602ea006c003162900160da8003000a06dc005c0bd1635001601a800504c205a400580bd014210ac31289a704a61c040638065166d00160018005077a0fe490281f90017) (ReplayFast.packedGroup 4 0x5600141298003000e000400480bd170e2f145ca8bb90452010c5468b630262208c5d140098016000a003c007012e02140018183032e042c05c800903e6365c08f40098bee19240bd86970fe21d1440a817300d205e2003c003000e02140048b4f078607cc5858b4d1b2e2d42004c003000e042c5a64007810a0d841e18109017a2f0a002c00500120214003803f166a00140048085000e0d84001810b0059001e01b818102f600340dc8003003a001a004c003003a19d4004800f000f001c04b400f8012060401b817b001b025c0c18179023e03246cb807080130004004800d1666003c545889517262ee45c280571779003e000822917090036001800d017a2cd2006c009001a001400182f5294a1d243df800f003a00643a384d10aed003e1148027017a1834a198a8c801b080c0014009800a000458c8b0914a60202002c0051615001e0b980a702f100165928005010a2d1443c8b4d16a22d0c1148d9714fa032459f4005969a000c0858197169e001400d8d97167d000e012801304a600ac0018005823e00fc5a840038006004c0028d971df2463c97b8029124500160018013049e007c12e4003801a000c01580250026094c00392cf00221d0c002803f22be05dc0c6816b2b62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34690 : (runProg 6 (evenMask 217) (s34690,get4 s34690 0) p34690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h54 h56 h64 h80 h84 h90 h91 h100 h106 h107 h119 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s34690 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3939 u107 107),Z6976,(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R (R Z4766 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1848 100),(R (R Z5241 u22 22) u50 50),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u56 (R u54 Z2882 54) 56),Z5958,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4139 u20 20) u84 84),(R Z7253 u28 28),(R Z188 u84 84)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z4908 u20 20) u84 84),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u7 Z1995 7),(R Z5429 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3199 126),Z6208,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4318 u91 91),(R Z7738 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5043 u50 50) u53 53),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2291 u106 106) u107 107),(R Z5543 u106 106),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3425,(R Z6492 u119 119),Z3425,Z3425⟩⟩,⟨⟨Z580,(R Z4558 u106 106),Z580,Z580⟩,⟨(R Z1602 u91 91),(R (R (R (R Z5139 u20 20) u38 38) u84 84) u107 107),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u80 Z2487 80),(R (R (R Z5739 u38 38) u50 50) u53 53),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3647,Z6680,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4008 u38 38),Z7016,(R u65 Z25 65)⟩,⟨(R u80 Z803 80),(R Z4798 u90 90),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u100 Z1864 100),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u121 Z2953 121),Z5998,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z288,(R (R Z4172 u20 20) u84 84),Z7393,Z288⟩,⟨Z1105,(R Z4929 u22 22),Z1105,Z1105⟩,⟨(R u100 Z2067 100),(R (R (R Z5458 u38 38) u50 50) u91 91),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z3258 u119 119),Z6350,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z440,(R Z4350 u91 91),(R Z7759 u28 28),Z440⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R (R Z5071 u20 20) u22 22) u84 84),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2344,(R Z5582 u53 53),Z2344,Z2344⟩,⟨Z3458,(R Z6534 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z626,(R Z4596 u107 107),Z626,Z626⟩,⟨(R u80 Z1644 80),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2544 121),(R (R Z5768 u50 50) u106 106),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3716,Z6761,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4052 u20 20) u84 84),Z7049,(R u1 Z41 1)⟩,⟨(R u65 Z843 65),(R (R Z4853 u38 38) u50 50),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1905,(R (R Z5334 u50 50) u90 90),Z1905,Z1905⟩,⟨(R u57 Z3021 57),Z6052,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4215 u22 22) u106 106),(R Z7595 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R (R Z4960 u50 50) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5482 u50 50) u91 91),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3322,Z6394,Z3322,Z3322⟩⟩,⟨⟨(R Z488 u106 106),(R Z4399 u50 50),(R Z7822 u119 119),(R Z488 u106 106)⟩,⟨Z1497,(R (R (R Z5089 u20 20) u84 84) u91 91),Z1497,Z1497⟩,⟨Z2406,(R Z5628 u53 53),Z2406,Z2406⟩,⟨Z3550,Z6576,Z3550,Z3550⟩⟩,⟨⟨Z657,Z4667,Z657,Z657⟩,⟨(R u65 Z1694 65),(R (R Z5177 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z5797 u107 107),Z2623,Z2623⟩,⟨Z3758,Z6888,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4091,(R (R Z7136 u28 28) u119 119),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4872 u53 53) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1963,(R (R (R Z5384 u50 50) u90 90) u107 107),Z1963,Z1963⟩,⟨Z3102,(R Z6130 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4274 u90 90) u106 106),(R Z7692 u28 28),(R u71 Z333 71)⟩,⟨(R u56 Z1202 56),(R (R Z5006 u38 38) u50 50),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2245,(R Z5510 u38 38),Z2245,Z2245⟩,⟨Z3373,Z6442,Z3373,Z3373⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4447 u50 50),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1560,(R (R Z5108 u20 20) u84 84),Z1560,Z1560⟩,⟨Z2443,(R (R (R Z5711 u38 38) u50 50) u106 106),Z2443,Z2443⟩,⟨Z3609,Z6636,Z3609,Z3609⟩⟩,⟨⟨Z703,Z4743,Z703,Z703⟩,⟨(R Z1763 u106 106),(R (R Z5208 u22 22) u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R (R Z2690 u20 20) u36 36) u50 50),(R Z5828 u53 53),(R (R (R Z2690 u20 20) u36 36) u50 50),(R (R (R Z2690 u20 20) u36 36) u50 50)⟩,⟨Z3861,(R Z6916 u119 119),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3976,(R Z6991 u119 119),(R u1 Z12 1)⟩,⟨(R u80 Z788 80),(R (R Z4774 u22 22) u106 106),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u100 Z1852 100),(R (R Z5261 u22 22) u38 38),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z5966,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4152 u20 20) u84 84) u106 106),Z7258,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,(R (R Z4913 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u71 Z2010 71),(R (R Z5434 u91 91) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3205 126),Z6226,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4330 u91 91) u106 106),(R Z7742 u28 28),(R u1 Z392 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R (R Z5057 u20 20) u22 22) u84 84) u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5553 u50 50) u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3433,Z6502,Z3433,Z3433⟩⟩,⟨⟨Z586,(R (R Z4567 u50 50) u106 106),Z586,Z586⟩,⟨Z1606,(R (R (R (R Z5144 u20 20) u38 38) u53 53) u84 84),Z1606,Z1606⟩,⟨(R u80 Z2495 80),(R (R Z5748 u38 38) u53 53),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3663,Z6692,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4014 u107 107),Z7024,(R u65 Z29 65)⟩,⟨(R u80 Z807 80),(R (R Z4807 u50 50) u91 91),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u100 Z1868 100),(R (R Z5301 u22 22) u50 50),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u121 Z2957 121),Z6008,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z292,(R (R Z4183 u20 20) u84 84),(R Z7527 u28 28),Z292⟩,⟨Z1114,(R (R Z4941 u38 38) u90 90),Z1114,Z1114⟩,⟨(R Z2080 u120 120),(R (R Z5463 u38 38) u91 91),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3263 u119 119),Z6358,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z453,(R Z4366 u91 91),(R Z7763 u28 28),Z453⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5075 u20 20) u84 84) u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),(R (R Z5602 u38 38) u50 50),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3498,(R Z6544 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z632,(R Z4614 u107 107),Z632,Z632⟩,⟨(R u80 Z1652 80),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u121 Z2551 121),(R (R (R Z5775 u50 50) u53 53) u106 106),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3729,(R Z6843 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4059 u90 90),Z7103,(R u1 Z45 1)⟩,⟨(R u65 Z851 65),(R Z4858 u38 38),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,(R Z5351 u90 90),Z1914,Z1914⟩,⟨(R u57 Z3031 57),(R Z6062 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4223 u22 22),Z7628,(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z4968 u38 38),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,(R Z5489 u91 91),Z2194,Z2194⟩,⟨Z3328,Z6404,Z3328,Z3328⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4408 u53 53),Z7846,(R (R Z492 u90 90) u106 106)⟩,⟨(R u126 Z1535 126),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2411,Z5637,Z2411,Z2411⟩,⟨Z3569,Z6592,Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4679 u50 50) u53 53),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R (R (R Z5182 u20 20) u50 50) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,(R (R (R Z5803 u50 50) u53 53) u107 107),Z2643,Z2643⟩,⟨Z3763,Z6892,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4118,Z7165,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z940 u20 20),Z4882,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1973 u118 118),(R Z5401 u90 90),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3117,Z6156,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4279 u90 90) u107 107),Z7701,(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),(R (R Z5015 u50 50) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2252,Z5514,Z2252,Z2252⟩,⟨Z3382,Z6450,Z3382,Z3382⟩⟩,⟨⟨Z548,(R (R Z4515 u38 38) u106 106),Z548,Z548⟩,⟨Z1574,(R (R Z5113 u20 20) u84 84),Z1574,Z1574⟩,⟨Z2451,(R (R Z5716 u38 38) u106 106),Z2451,Z2451⟩,⟨Z3615,Z6646,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z720 7),Z4749,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1787 u36 36),(R (R (R Z5213 u22 22) u91 91) u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2706 100),Z5837,(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3868,Z6926,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3986 u90 90),(R Z6996 u28 28),(R u1 Z16 1)⟩,⟨(R u80 Z795 80),(R Z4783 u22 22),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u100 Z1856 100),(R (R (R Z5268 u22 22) u106 106) u107 107),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u57 Z2940 57),Z5980,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4162 u20 20) u84 84),Z7287,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1064,(R (R (R Z4917 u20 20) u53 53) u84 84),Z1064,Z1064⟩,⟨(R u71 Z2021 71),(R Z5438 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3211,(R Z6254 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4335 u91 91) u107 107),(R Z7749 u28 28),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5062 u20 20) u22 22) u38 38) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2323,(R Z5560 u50 50),Z2323,Z2323⟩,⟨Z3443,Z6512,Z3443,Z3443⟩⟩,⟨⟨Z596,(R Z4584 u106 106),Z596,Z596⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z5149 u20 20) u84 84) u106 106),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2501,(R (R (R Z5757 u53 53) u106 106) u107 107),Z2501,Z2501⟩,⟨Z3690,(R Z6708 u119 119),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4020,(R Z7035 u119 119),(R u65 Z33 65)⟩,⟨Z811,Z4818,Z811,Z811⟩,⟨(R Z1893 u38 38),(R (R (R Z5316 u38 38) u90 90) u91 91),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2962 121),Z6016,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z296,(R (R Z4188 u20 20) u84 84),(R Z7578 u28 28),Z296⟩,⟨(R Z1125 u118 118),(R Z4947 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2095 57),(R (R (R Z5469 u53 53) u91 91) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3302 126),Z6368,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z459,(R Z4383 u106 106),(R (R Z7767 u28 28) u119 119),Z459⟩,⟨(R Z1473 u61 61),(R (R (R Z5080 u20 20) u84 84) u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2390 126),(R (R Z5611 u50 50) u106 106),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3505,(R Z6554 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z641,(R Z4620 u107 107),Z641,Z641⟩,⟨(R u1 Z1666 1),(R (R Z5167 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2608 u118 118),(R (R Z5785 u53 53) u106 106),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3739,Z6852,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4067,Z7126,(R u65 Z65 65)⟩,⟨Z859,(R (R Z4862 u50 50) u106 106),Z859,Z859⟩,⟨Z1922,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1922,Z1922⟩,⟨(R u121 Z3045 121),Z6084,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4254 u90 90) u91 91),(R Z7649 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),Z4978,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2204,(R (R (R Z5495 u50 50) u53 53) u91 91),Z2204,Z2204⟩,⟨Z3341,(R Z6412 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z509,(R Z4427 u38 38),Z509,Z509⟩,⟨(R u126 Z1546 126),(R (R (R (R Z5098 u20 20) u53 53) u84 84) u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2423,(R Z5643 u53 53),Z2423,Z2423⟩,⟨Z3575,Z6610,Z3575,Z3575⟩⟩,⟨⟨(R u80 Z682 80),(R Z4691 u50 50),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R (R Z1736 u36 36) u50 50),(R (R (R Z5188 u20 20) u53 53) u84 84),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R Z2660 u119 119),(R Z5816 u107 107),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3824,Z6896,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7217 u28 28),Z141⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4890 u50 50) u53 53),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1977,(R (R Z5420 u38 38) u91 91),Z1977,Z1977⟩,⟨Z3121,Z6172,Z3121,Z3121⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4291 u50 50) u90 90),(R Z7722 u119 119),(R u71 Z361 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5020 u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2261,Z5519,Z2261,Z2261⟩,⟨Z3388,Z6464,Z3388,Z3388⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4527 u38 38),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1582,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1582,Z1582⟩,⟨Z2459,(R (R (R Z5721 u38 38) u53 53) u107 107),Z2459,Z2459⟩,⟨Z3620,Z6654,Z3620,Z3620⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4754 u20 20) u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1791,(R (R Z5221 u22 22) u91 91),Z1791,Z1791⟩,⟨(R (R Z2767 u118 118) u119 119),(R Z5843 u53 53),(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩,⟨Z3882,(R Z6961 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3994,(R (R Z7000 u28 28) u119 119),(R u65 Z20 65)⟩,⟨(R u80 Z799 80),(R (R Z4793 u50 50) u90 90),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u100 Z1860 100),(R (R (R Z5273 u22 22) u53 53) u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u121 Z2949 121),(R Z5990 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4167 u20 20) u50 50) u84 84),(R Z7354 u28 28),(R Z269 u38 38)⟩,⟨Z1073,(R (R Z4922 u22 22) u91 91),Z1073,Z1073⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z5454 u38 38) u91 91) u106 106),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6284,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4340 u91 91),(R (R Z7753 u28 28) u119 119),(R u65 Z428 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z5066 u20 20) u22 22) u84 84),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2334,Z5571,Z2334,Z2334⟩,⟨Z3451,Z6524,Z3451,Z3451⟩⟩,⟨⟨Z620,(R Z4591 u107 107),Z620,Z620⟩,⟨Z1637,(R (R (R (R Z5153 u20 20) u53 53) u84 84) u106 106),Z1637,Z1637⟩,⟨(R u121 Z2535 121),(R (R Z5762 u50 50) u106 106),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3708,Z6739,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4042,Z7041,(R u1 Z37 1)⟩,⟨(R u1 Z825 1),(R Z4832 u50 50),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1899,(R (R (R Z5321 u50 50) u90 90) u91 91),Z1899,Z1899⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6024,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4196 u22 22) u91 91),(R Z7591 u28 28),(R u7 Z304 7)⟩,⟨Z1129,(R Z4952 u91 91),Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R (R (R Z5475 u50 50) u91 91) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,Z6380,Z3317,Z3317⟩⟩,⟨⟨Z464,Z4390,Z7789,Z464⟩,⟨Z1487,(R (R (R (R Z5084 u20 20) u53 53) u84 84) u90 90),Z1487,Z1487⟩,⟨Z2402,(R (R Z5619 u50 50) u107 107),Z2402,Z2402⟩,⟨Z3521,(R (R Z6568 u28 28) u119 119),Z3521,Z3521⟩⟩,⟨⟨Z649,Z4646,Z649,Z649⟩,⟨(R u1 Z1677 1),(R (R (R Z5172 u20 20) u50 50) u84 84),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2613,(R (R Z5792 u53 53) u107 107),Z2613,Z2613⟩,⟨Z3753,Z6879,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4083 u106 106),(R Z7132 u28 28),(R u65 Z69 65)⟩,⟨Z909,(R Z4867 u106 106),Z909,Z909⟩,⟨Z1954,(R (R (R Z5378 u53 53) u90 90) u106 106),Z1954,Z1954⟩,⟨(R (R Z3092 u58 58) u64 64),Z6104,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4259 u90 90),(R Z7688 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R (R Z5002 u38 38) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2213,(R Z5502 u91 91),Z2213,Z2213⟩,⟨Z3355,Z6428,Z3355,Z3355⟩⟩,⟨⟨Z519,(R Z4435 u107 107),Z519,Z519⟩,⟨Z1555,(R (R (R Z5104 u20 20) u38 38) u84 84),Z1555,Z1555⟩,⟨Z2430,Z5652,Z2430,Z2430⟩,⟨Z3593,(R Z6626 u119 119),Z3593,Z3593⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z4733 u20 20) u84 84),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u100 Z1750 100),(R (R (R Z5199 u22 22) u90 90) u107 107),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2664 u119 119),(R Z5823 u50 50),(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3854,(R Z6900 u119 119),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R (R Z4132 u20 20) u84 84) u91 91),(R Z7247 u119 119),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z969 u91 91),(R (R (R Z4904 u20 20) u22 22) u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1987 7),(R Z5424 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6194 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4311 u90 90),(R Z7733 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u57 Z1244 57),(R Z5027 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u100 Z2285 100),(R (R Z5536 u38 38) u50 50),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3415,Z6476,Z3415,Z3415⟩⟩,⟨⟨Z575,(R Z4551 u38 38),Z575,Z575⟩,⟨Z1594,(R (R Z5122 u20 20) u84 84),Z1594,Z1594⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z5732 u38 38) u50 50),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3641,Z6666,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4760 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1817 u107 107),(R (R Z5229 u22 22) u50 50),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2834 56),(R Z5864 u53 53),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3895,Z6969,Z3895,Z3895⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3967,Z6979,(R u1 Z5 1)⟩,⟨(R u71 Z751 71),(R (R Z4768 u22 22) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1849 100),(R (R (R Z5258 u22 22) u38 38) u106 106),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u56 Z2884 56),Z5960,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z194,(R (R Z4140 u20 20) u84 84),(R Z7254 u28 28),Z194⟩,⟨(R Z1049 u53 53),(R (R (R Z4910 u20 20) u38 38) u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1996 7),(R Z5430 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3200 126),Z6212,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4319 u91 91),(R Z7739 u28 28),(R u71 Z370 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5046 u50 50),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2295,(R (R Z5545 u50 50) u106 106),Z2295,Z2295⟩,⟨Z3427,(R Z6494 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u80 Z583 80),(R Z4559 u106 106),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1603,(R (R (R Z5140 u20 20) u38 38) u84 84),Z1603,Z1603⟩,⟨(R u80 Z2489 80),(R (R Z5741 u38 38) u50 50),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3649,Z6682,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4010 u106 106),Z7019,(R u65 Z26 65)⟩,⟨(R u80 Z804 80),(R Z4800 u91 91),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u100 Z1865 100),(R (R Z5284 u22 22) u107 107),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u121 Z2954 121),Z6000,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z289,(R (R (R Z4175 u20 20) u53 53) u84 84),(R Z7491 u28 28),Z289⟩,⟨Z1107,(R (R Z4933 u22 22) u53 53),Z1107,Z1107⟩,⟨(R u100 Z2069 100),(R (R Z5459 u38 38) u91 91),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z3259 u119 119),Z6352,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z444,(R (R Z4354 u53 53) u91 91),(R Z7760 u28 28),Z444⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5072 u20 20) u22 22) u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2345,(R Z5583 u53 53),Z2345,Z2345⟩,⟨Z3488,(R Z6536 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z628,(R Z4602 u107 107),Z628,Z628⟩,⟨(R u80 Z1646 80),(R (R (R (R Z5159 u20 20) u50 50) u84 84) u107 107),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u121 Z2547 121),(R (R Z5770 u53 53) u106 106),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3719,(R Z6808 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4055 u22 22),Z7050,(R u1 Z42 1)⟩,⟨(R u65 Z845 65),(R Z4854 u38 38),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1908,(R (R Z5343 u90 90) u107 107),Z1908,Z1908⟩,⟨(R u57 Z3022 57),Z6056,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4216 u22 22) u106 106),(R (R Z7596 u28 28) u119 119),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z4964 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5483 u91 91),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3323,(R Z6398 u119 119),Z3323,Z3323⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4402,Z7827,(R (R Z489 u90 90) u106 106)⟩,⟨Z1498,(R (R (R (R Z5091 u20 20) u38 38) u84 84) u91 91),Z1498,Z1498⟩,⟨Z2407,Z5631,Z2407,Z2407⟩,⟨Z3563,Z6580,Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4668,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R (R (R Z5178 u20 20) u50 50) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,(R (R Z5798 u53 53) u107 107),Z2629,Z2629⟩,⟨Z3759,Z6889,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4095,Z7141,(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R Z4874 u107 107),Z917,Z917⟩,⟨Z1965,(R (R Z5385 u90 90) u107 107),Z1965,Z1965⟩,⟨Z3106,(R Z6132 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z334,(R (R Z4275 u90 90) u106 106),(R Z7693 u28 28),Z334⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5012 u106 106) u107 107),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2246,(R Z5511 u106 106),Z2246,Z2246⟩,⟨Z3375,Z6444,Z3375,Z3375⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4455 u53 53),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1563,(R (R (R Z5109 u20 20) u50 50) u84 84),Z1563,Z1563⟩,⟨(R Z2448 u107 107),(R (R Z5712 u38 38) u106 106),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3610,Z6638,Z3610,Z3610⟩⟩,⟨⟨Z705,(R Z4745 u50 50),Z705,Z705⟩,⟨Z1765,(R (R Z5209 u22 22) u91 91),Z1765,Z1765⟩,⟨Z2694,Z5831,Z2694,Z2694⟩,⟨Z3863,Z6920,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3978 u20 20) u84 84),(R Z6992 u28 28),(R u1 Z13 1)⟩,⟨(R u80 Z790 80),(R (R Z4775 u22 22) u107 107),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u100 Z1853 100),(R (R (R Z5262 u22 22) u38 38) u50 50),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u56 (R u54 Z2891 54) 56),Z5968,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7261,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,(R (R Z4914 u20 20) u84 84),Z1056,Z1056⟩,⟨(R u71 Z2012 71),(R Z5435 u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3206 126),(R Z6232 u119 119),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4331 u91 91) u106 106),(R Z7743 u28 28),(R u1 Z398 1)⟩,⟨Z1355,(R (R (R (R Z5058 u20 20) u22 22) u84 84) u91 91),Z1355,Z1355⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5555 u53 53) u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3437,Z6506,Z3437,Z3437⟩⟩,⟨⟨(R u80 Z589 80),(R Z4570 u106 106),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z5146 u20 20) u38 38) u84 84),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R u80 Z2498 80),(R (R Z5753 u106 106) u107 107),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3665,Z6694,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4016 u107 107),Z7025,(R u65 Z30 65)⟩,⟨(R u80 Z808 80),(R (R Z4809 u53 53) u91 91),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u100 Z1869 100),(R (R Z5303 u22 22) u53 53),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u121 Z2958 121),Z6010,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z293,(R (R Z4184 u20 20) u84 84),(R Z7528 u28 28),Z293⟩,⟨Z1116,(R (R Z4943 u90 90) u107 107),Z1116,Z1116⟩,⟨Z2083,(R (R (R Z5464 u91 91) u106 106) u107 107),Z2083,Z2083⟩,⟨(R u126 Z3291 126),Z6360,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z454,Z4371,(R Z7764 u28 28),Z454⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R (R Z5077 u20 20) u38 38) u84 84) u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),(R Z5603 u38 38),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3500,(R Z6548 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z635,(R Z4616 u107 107),Z635,Z635⟩,⟨Z1654,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1654,Z1654⟩,⟨Z2596,(R (R Z5777 u50 50) u106 106),Z2596,Z2596⟩,⟨Z3733,(R Z6844 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4060 u90 90),(R Z7108 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z853 65),(R (R Z4859 u106 106) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,(R (R (R Z5363 u38 38) u90 90) u106 106),Z1919,Z1919⟩,⟨(R u57 Z3032 57),Z6068,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4227 u22 22),(R Z7633 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z4969 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,(R Z5492 u91 91),Z2196,Z2196⟩,⟨Z3333,Z6406,Z3333,Z3333⟩⟩,⟨⟨Z493,Z4418,(R Z7848 u119 119),Z493⟩,⟨(R u126 Z1536 126),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2413,(R Z5638 u50 50),Z2413,Z2413⟩,⟨Z3570,Z6594,Z3570,Z3570⟩⟩,⟨⟨(R u80 Z679 80),(R Z4686 u50 50),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1712,(R (R (R Z5183 u20 20) u53 53) u84 84),Z1712,Z1712⟩,⟨Z2647,(R (R Z5805 u50 50) u107 107),Z2647,Z2647⟩,⟨Z3764,Z6893,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4119,Z7167,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z941 u20 20),Z4887,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1974 u118 118),(R (R (R Z5404 u50 50) u53 53) u90 90),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3118,Z6162,Z3118,Z3118⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4280 u90 90) u107 107),Z7703,(R u7 Z340 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5016 u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2254,(R Z5515 u50 50),Z2254,Z2254⟩,⟨Z3384,Z6452,Z3384,Z3384⟩⟩,⟨⟨Z550,(R (R Z4516 u38 38) u106 106),Z550,Z550⟩,⟨Z1577,(R (R Z5114 u20 20) u84 84),Z1577,Z1577⟩,⟨(R Z2452 u107 107),(R (R Z5718 u38 38) u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3616,Z6648,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z722 7),Z4750,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1788 u36 36),(R (R Z5214 u22 22) u91 91),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5838 u50 50),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3875,Z6929,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3988 u90 90),(R Z6997 u28 28),(R u1 Z17 1)⟩,⟨(R u80 Z796 80),(R (R Z4784 u90 90) u91 91),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u100 Z1857 100),(R (R Z5269 u22 22) u106 106),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u57 Z2941 57),Z5984,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4163 u20 20) u84 84),(R Z7289 u119 119),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1067,(R (R Z4919 u20 20) u84 84),Z1067,Z1067⟩,⟨(R Z2024 u119 119),(R (R Z5439 u53 53) u91 91),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3231,Z6260,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4336 u91 91) u107 107),(R Z7750 u28 28),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R (R (R (R Z5063 u20 20) u22 22) u84 84) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2325,(R Z5562 u53 53),Z2325,Z2325⟩,⟨Z3445,Z6514,Z3445,Z3445⟩⟩,⟨⟨Z599,(R Z4586 u106 106),Z599,Z599⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5150 u20 20) u84 84) u106 106),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2507,(R (R Z5759 u106 106) u107 107),Z2507,Z2507⟩,⟨Z3691,(R Z6710 u119 119),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4023,(R Z7036 u119 119),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R Z4820 u50 50),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R (R Z5317 u90 90) u91 91) u106 106),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2963 121),Z6018,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z297,(R (R Z4191 u22 22) u90 90),(R Z7588 u28 28),Z297⟩,⟨(R Z1126 u118 118),(R (R Z4948 u53 53) u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2100 57),(R (R Z5471 u91 91) u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3303 126),Z6370,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z460,(R Z4384 u106 106),(R (R Z7768 u28 28) u119 119),Z460⟩,⟨Z1475,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1475,Z1475⟩,⟨(R u126 Z2394 126),(R (R Z5613 u53 53) u106 106),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3506,(R Z6560 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z644,Z4623,Z644,Z644⟩,⟨(R u1 Z1669 1),(R (R (R Z5168 u20 20) u53 53) u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2610,(R Z5789 u107 107),Z2610,Z2610⟩,⟨Z3741,Z6864,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4071,(R Z7128 u28 28),(R u65 Z66 65)⟩,⟨Z864,(R Z4863 u106 106),Z864,Z864⟩,⟨Z1923,(R (R Z5374 u90 90) u106 106),Z1923,Z1923⟩,⟨(R u121 Z3046 121),Z6092,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4255 u90 90) u91 91),(R Z7650 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),Z4983,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,(R (R Z5497 u50 50) u91 91),Z2207,Z2207⟩,⟨Z3351,Z6416,Z3351,Z3351⟩⟩,⟨⟨Z512,(R Z4430 u106 106),Z512,Z512⟩,⟨(R Z1547 u90 90),(R (R (R Z5100 u20 20) u84 84) u91 91),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2425,Z5646,Z2425,Z2425⟩,⟨Z3579,Z6614,Z3579,Z3579⟩⟩,⟨⟨Z683,Z4706,Z683,Z683⟩,⟨(R (R (R Z1738 u36 36) u38 38) u50 50),(R (R (R Z5189 u20 20) u53 53) u84 84),(R (R (R Z1738 u36 36) u38 38) u50 50),(R (R (R Z1738 u36 36) u38 38) u50 50)⟩,⟨(R Z2661 u119 119),(R Z5817 u50 50),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3833,Z6897,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4128 u20 20) u84 84) u90 90),Z7223,(R Z162 u20 20)⟩,⟨(R Z966 u84 84),(R Z4892 u50 50),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),(R (R Z5421 u91 91) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3123,Z6184,Z3123,Z3123⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4292 u50 50) u90 90),Z7727,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1235,(R Z5021 u107 107),Z1235,Z1235⟩,⟨(R Z2264 u36 36),Z5520,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3390,Z6466,Z3390,Z3390⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4529 u38 38) u50 50),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1583,(R (R Z5119 u20 20) u84 84),Z1583,Z1583⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5724 u38 38) u107 107),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3632,Z6656,Z3632,Z3632⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z4757 u20 20) u38 38) u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u100 Z1792 100),(R (R Z5224 u22 22) u38 38),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2769 u118 118) u119 119),Z5846,(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩,⟨Z3883,Z6964,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3995,Z7002,(R u65 Z21 65)⟩,⟨(R u80 Z800 80),(R Z4794 u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u100 Z1861 100),(R (R Z5276 u22 22) u106 106),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u121 Z2950 121),(R Z5992 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4168 u20 20) u50 50) u84 84),(R Z7357 u28 28),(R (R Z270 u22 22) u38 38)⟩,⟨Z1074,(R Z4924 u22 22),Z1074,Z1074⟩,⟨(R u100 Z2057 100),(R (R (R Z5455 u38 38) u91 91) u107 107),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3244,Z6286,Z3244,Z3244⟩⟩,⟨⟨(R u65 Z430 65),(R Z4343 u91 91),(R Z7755 u28 28),(R u65 Z430 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R (R Z5067 u20 20) u22 22) u50 50) u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2336,(R Z5576 u50 50),Z2336,Z2336⟩,⟨Z3452,Z6526,Z3452,Z3452⟩⟩,⟨⟨Z621,(R Z4592 u107 107),Z621,Z621⟩,⟨(R u80 Z1638 80),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2538 121),(R Z5763 u106 106),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3710,(R Z6754 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4046,(R Z7043 u28 28),(R u1 Z38 1)⟩,⟨(R u1 Z827 1),Z4837,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1900,(R (R Z5325 u90 90) u91 91),Z1900,Z1900⟩,⟨Z3018,(R Z6026 u119 119),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z305 7),(R Z4199 u22 22),(R Z7592 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z4953 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5479 u91 91) u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3318,Z6382,Z3318,Z3318⟩⟩,⟨⟨Z467,Z4391,Z7791,Z467⟩,⟨Z1490,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1490,Z1490⟩,⟨Z2403,(R (R Z5621 u53 53) u107 107),Z2403,Z2403⟩,⟨Z3524,Z6570,Z3524,Z3524⟩⟩,⟨⟨Z650,Z4647,Z650,Z650⟩,⟨(R u1 Z1678 1),(R (R Z5173 u20 20) u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2616,(R Z5794 u107 107),Z2616,Z2616⟩,⟨Z3754,Z6884,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4084 u106 106),(R Z7133 u28 28),(R u65 Z70 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4869 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1955,(R (R Z5380 u90 90) u106 106),Z1955,Z1955⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6120,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4262 u90 90),(R Z7689 u28 28),(R u71 Z330 71)⟩,⟨(R Z1177 u119 119),(R (R Z5003 u38 38) u107 107),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2215,(R (R Z5504 u53 53) u91 91),Z2215,Z2215⟩,⟨Z3357,Z6430,Z3357,Z3357⟩⟩,⟨⟨Z520,Z4439,Z520,Z520⟩,⟨Z1557,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1557,Z1557⟩,⟨Z2435,(R (R (R Z5708 u38 38) u106 106) u107 107),Z2435,Z2435⟩,⟨Z3595,(R Z6628 u119 119),Z3595,Z3595⟩⟩,⟨⟨(R u80 Z691 80),(R Z4734 u22 22),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u100 Z1751 100),(R (R Z5200 u22 22) u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2665 u119 119),(R (R Z5824 u50 50) u53 53),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3858,Z6901,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4135 u20 20) u84 84),(R Z7248 u28 28),(R (R Z166 u20 20) u36 36)⟩,⟨Z1023,(R (R (R Z4905 u20 20) u84 84) u90 90),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R (R Z5425 u50 50) u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6196 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4314 u91 91),(R Z7734 u28 28),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R Z5030 u50 50),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2286 100),(R (R Z5538 u38 38) u53 53),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3420,Z6480,Z3420,Z3420⟩⟩,⟨⟨(R u80 Z577 80),(R (R Z4554 u106 106) u107 107),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1595,(R (R (R Z5123 u20 20) u53 53) u84 84),Z1595,Z1595⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z5734 u38 38) u53 53),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3642,Z6668,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4761 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1845 100),(R (R Z5231 u22 22) u53 53),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2851 u53 53),(R Z5865 u53 53),(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨(R (R Z3903 u20 20) u84 84),(R Z6970 u119 119),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3974,(R Z6981 u119 119),(R u1 Z6 1)⟩,⟨(R u80 Z785 80),(R (R Z4769 u22 22) u91 91),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u100 Z1850 100),(R (R (R Z5259 u22 22) u38 38) u107 107),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u56 Z2885 56),Z5962,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z7255 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,(R (R (R Z4911 u20 20) u84 84) u106 106),Z1051,Z1051⟩,⟨(R u7 Z1997 7),(R (R Z5432 u38 38) u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3202 126),Z6216,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z387,(R Z4320 u91 91),(R (R Z7740 u28 28) u119 119),Z387⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5047 u53 53),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2310,(R Z5550 u106 106),Z2310,Z2310⟩,⟨Z3428,(R Z6496 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u80 Z584 80),(R Z4562 u106 106),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R Z1604 u91 91),(R (R (R Z5141 u20 20) u38 38) u84 84),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u80 Z2490 80),(R (R Z5743 u38 38) u53 53),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3651,(R Z6686 u119 119),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4011 u106 106),Z7020,(R u65 Z27 65)⟩,⟨(R u80 Z805 80),(R (R Z4803 u91 91) u106 106),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u100 Z1866 100),(R (R Z5292 u22 22) u50 50),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2955 121),Z6002,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z290,(R (R (R Z4176 u20 20) u53 53) u84 84),(R Z7522 u28 28),Z290⟩,⟨Z1108,(R (R Z4937 u90 90) u91 91),Z1108,Z1108⟩,⟨Z2071,(R (R (R Z5460 u38 38) u53 53) u91 91),Z2071,Z2071⟩,⟨Z3260,Z6354,Z3260,Z3260⟩⟩,⟨⟨Z450,(R (R Z4355 u53 53) u91 91),(R Z7761 u28 28),Z450⟩,⟨Z1447,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z1447,Z1447⟩,⟨Z2346,Z5586,Z2346,Z2346⟩,⟨Z3489,(R Z6538 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z629,(R (R Z4607 u53 53) u107 107),Z629,Z629⟩,⟨(R u80 Z1649 80),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2548 121),(R Z5772 u106 106),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3722,(R Z6839 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4056 u22 22),Z7055,(R u1 Z43 1)⟩,⟨(R u65 Z847 65),(R (R Z4855 u38 38) u53 53),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1909,(R Z5344 u90 90),Z1909,Z1909⟩,⟨(R u57 Z3029 57),Z6058,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4219 u22 22) u107 107),Z7601,(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z4965 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5487 u91 91),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3325,(R Z6400 u119 119),Z3325,Z3325⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4405 u53 53),Z7843,(R (R Z490 u90 90) u106 106)⟩,⟨Z1499,(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),Z1499,Z1499⟩,⟨Z2408,(R Z5632 u50 50),Z2408,Z2408⟩,⟨Z3564,Z6584,Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4670,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5179 u20 20) u50 50) u53 53) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R Z5800 u107 107),Z2632,Z2632⟩,⟨Z3760,Z6890,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4099 u50 50),Z7143,(R u7 (R u1 Z100 1) 7)⟩,⟨Z932,(R Z4875 u107 107),Z932,Z932⟩,⟨Z1968,(R (R Z5388 u90 90) u107 107),Z1968,Z1968⟩,⟨Z3114,Z6136,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4276 u90 90) u106 106),(R Z7694 u28 28),(R u7 Z335 7)⟩,⟨Z1210,(R Z5013 u106 106),Z1210,Z1210⟩,⟨Z2248,(R Z5512 u107 107),Z2248,Z2248⟩,⟨Z3378,(R Z6446 u119 119),Z3378,Z3378⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4462,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1566,(R (R Z5110 u20 20) u84 84),Z1566,Z1566⟩,⟨(R Z2449 u107 107),(R (R (R Z5713 u38 38) u53 53) u106 106),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3613,Z6642,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z716 7),Z4746,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1779,(R (R (R Z5211 u22 22) u38 38) u91 91),Z1779,Z1779⟩,⟨(R u100 Z2695 100),(R Z5833 u53 53),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3864,Z6923,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3980 u20 20) u84 84),(R Z6994 u28 28),(R u1 Z14 1)⟩,⟨(R u80 Z791 80),(R (R Z4778 u22 22) u50 50),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u100 Z1854 100),(R (R (R Z5264 u22 22) u38 38) u53 53),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u56 (R u54 Z2894 54) 56),Z5974,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4159 u20 20) u84 84),Z7262,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1058,(R (R (R Z4915 u20 20) u50 50) u84 84),Z1058,Z1058⟩,⟨(R u71 Z2016 71),(R Z5436 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3209 126),Z6244,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4332 u91 91) u106 106),(R Z7745 u28 28),(R u65 Z415 65)⟩,⟨Z1358,(R (R (R Z5059 u20 20) u22 22) u84 84),Z1358,Z1358⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5558 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3439,Z6508,Z3439,Z3439⟩⟩,⟨⟨(R u80 Z590 80),(R (R Z4575 u53 53) u106 106),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5147 u20 20) u38 38) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2499 80),(R (R Z5754 u106 106) u107 107),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3668,(R Z6698 u119 119),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4018,(R Z7026 u119 119),(R u65 Z31 65)⟩,⟨(R u80 Z809 80),(R Z4811 u91 91),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u100 Z1870 100),(R (R Z5313 u90 90) u91 91),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u121 Z2959 121),Z6012,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z294,(R (R Z4186 u20 20) u84 84),(R (R Z7530 u28 28) u119 119),Z294⟩,⟨Z1119,(R Z4944 u90 90),Z1119,Z1119⟩,⟨(R u57 Z2086 57),(R (R (R Z5467 u50 50) u91 91) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3293 126),(R Z6362 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z455,(R Z4379 u38 38),(R (R Z7765 u28 28) u119 119),Z455⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),(R (R Z5604 u38 38) u53 53),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3501,(R Z6550 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z637,(R Z4618 u107 107),Z637,Z637⟩,⟨Z1659,(R (R Z5165 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2602,(R (R Z5778 u50 50) u106 106),Z2602,Z2602⟩,⟨Z3735,(R Z6846 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4062 u91 91),Z7116,(R u65 Z63 65)⟩,⟨(R u65 Z854 65),(R Z4860 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1920,(R (R (R Z5364 u38 38) u90 90) u107 107),Z1920,Z1920⟩,⟨(R u57 Z3033 57),Z6076,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4231 u22 22) u50 50),(R Z7643 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z4971,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2197,(R Z5493 u91 91),Z2197,Z2197⟩,⟨Z3337,Z6408,Z3337,Z3337⟩⟩,⟨⟨Z499,Z4419,Z7849,Z499⟩,⟨(R u126 Z1541 126),(R (R (R (R Z5096 u20 20) u50 50) u84 84) u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2417,(R (R Z5639 u50 50) u53 53),Z2417,Z2417⟩,⟨Z3572,Z6596,Z3572,Z3572⟩⟩,⟨⟨(R u80 Z680 80),(R Z4688 u50 50),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5185 u20 20) u84 84),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2649,(R (R Z5806 u50 50) u107 107),Z2649,Z2649⟩,⟨Z3799,Z6894,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4123 u20 20) u22 22) u84 84),Z7168,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z942 u20 20),Z4888,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1975 u118 118),(R (R Z5407 u50 50) u90 90),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3119,Z6164,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z341 7),(R Z4283 u90 90),(R Z7704 u119 119),(R u7 Z341 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5017 u53 53) u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2255,Z5516,Z2255,Z2255⟩,⟨Z3385,(R Z6456 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z555,(R (R Z4519 u38 38) u107 107),Z555,Z555⟩,⟨Z1578,(R (R (R Z5116 u20 20) u38 38) u84 84),Z1578,Z1578⟩,⟨(R Z2453 u107 107),(R (R (R Z5719 u38 38) u50 50) u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3618,(R Z6650 u119 119),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4751 u20 20) u22 22) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1789 u36 36),(R (R (R Z5216 u22 22) u50 50) u91 91),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2764,(R Z5841 u50 50),Z2764,Z2764⟩,⟨Z3880,(R Z6931 u119 119),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3990 u91 91),(R Z6998 u28 28),(R u1 Z18 1)⟩,⟨(R u80 Z797 80),(R Z4785 u90 90),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u100 Z1858 100),(R (R Z5270 u22 22) u106 106),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u57 Z2947 57),Z5986,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z247,(R (R Z4164 u20 20) u84 84),(R Z7322 u28 28),Z247⟩,⟨Z1070,(R (R Z4920 u20 20) u84 84),Z1070,Z1070⟩,⟨Z2030,(R Z5441 u91 91),Z2030,Z2030⟩,⟨(R (R Z3232 u61 61) u64 64),Z6268,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4338 u91 91),(R Z7751 u28 28),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R (R (R (R Z5064 u20 20) u22 22) u84 84) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2330,Z5564,Z2330,Z2330⟩,⟨Z3446,Z6516,Z3446,Z3446⟩⟩,⟨⟨Z609,(R Z4587 u106 106),Z609,Z609⟩,⟨Z1634,(R (R (R (R Z5151 u20 20) u50 50) u84 84) u106 106),Z1634,Z1634⟩,⟨(R u57 Z2521 57),(R (R Z5760 u106 106) u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3696,Z6713,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z35,Z4024,Z7037,Z35⟩,⟨(R u1 Z817 1),(R Z4822 u53 53),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1895 u38 38) u53 53),(R (R (R Z5318 u90 90) u91 91) u107 107),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u121 Z2964 121),Z6020,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4192 u22 22) u90 90),(R Z7589 u28 28),(R u7 Z302 7)⟩,⟨(R Z1127 u118 118),(R Z4950 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2102 57),(R (R Z5472 u91 91) u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3306 126),Z6374,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z461,(R Z4386 u107 107),Z7778,Z461⟩,⟨Z1476,(R (R (R (R Z5082 u20 20) u50 50) u84 84) u90 90),Z1476,Z1476⟩,⟨(R Z2396 u106 106),(R Z5616 u106 106),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3517,(R Z6562 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z646,(R Z4627 u50 50),Z646,Z646⟩,⟨(R u1 Z1672 1),(R (R Z5170 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2611 u118 118),(R (R Z5790 u50 50) u107 107),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3750,Z6866,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4079 u38 38),(R Z7129 u28 28),(R u65 Z67 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z4864 u53 53) u106 106),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1951,(R (R (R Z5376 u50 50) u90 90) u106 106),Z1951,Z1951⟩,⟨(R u121 Z3055 121),Z6094,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4256 u90 90) u91 91),(R (R Z7651 u28 28) u119 119),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R Z4985 u50 50),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2210,(R (R Z5498 u50 50) u91 91),Z2210,Z2210⟩,⟨Z3352,Z6422,Z3352,Z3352⟩⟩,⟨⟨Z514,(R Z4431 u106 106),Z514,Z514⟩,⟨Z1553,(R (R (R Z5101 u20 20) u84 84) u91 91),Z1553,Z1553⟩,⟨Z2427,(R Z5648 u53 53),Z2427,Z2427⟩,⟨Z3589,Z6618,Z3589,Z3589⟩⟩,⟨⟨Z687,(R Z4716 u53 53),Z687,Z687⟩,⟨(R u100 Z1741 100),(R (R (R Z5193 u22 22) u90 90) u91 91),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2662 u119 119),(R Z5819 u53 53),(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3835,Z6898,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4130 u20 20) u84 84) u91 91),Z7225,(R Z163 u36 36)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4893 u50 50),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1984 7),(R (R Z5422 u91 91) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6188,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4306 u90 90),Z7728,(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R Z5022 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2266 u36 36),(R (R Z5532 u38 38) u106 106),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3412,Z6468,Z3412,Z3412⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z4531 u38 38) u50 50),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1588,(R (R Z5120 u20 20) u84 84),Z1588,Z1588⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z5726 u38 38) u50 50),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3633,Z6660,Z3633,Z3633⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z4758 u20 20) u84 84) u106 106),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u100 Z1794 100),(R (R Z5225 u22 22) u106 106),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2771 u119 119),Z5852,(R Z2771 u119 119),(R Z2771 u119 119)⟩,⟨Z3885,Z6965,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3996,Z7003,(R u65 Z22 65)⟩,⟨(R u80 Z801 80),(R (R Z4795 u53 53) u90 90),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u100 Z1862 100),(R (R Z5277 u22 22) u107 107),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2951 121),Z5994,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4170 u20 20) u84 84),(R Z7358 u28 28),(R (R Z271 u22 22) u38 38)⟩,⟨Z1075,(R (R Z4926 u22 22) u38 38),Z1075,Z1075⟩,⟨Z2058,(R (R Z5456 u38 38) u91 91),Z2058,Z2058⟩,⟨Z3247,Z6288,Z3247,Z3247⟩⟩,⟨⟨(R u65 Z431 65),(R Z4344 u91 91),(R Z7756 u28 28),(R u65 Z431 65)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R (R Z5068 u20 20) u22 22) u84 84),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2339,(R Z5577 u53 53),Z2339,Z2339⟩,⟨Z3454,(R Z6530 u119 119),Z3454,Z3454⟩⟩,⟨⟨Z624,(R Z4594 u107 107),Z624,Z624⟩,⟨(R u80 Z1640 80),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2541 121),(R (R Z5764 u53 53) u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3713,Z6755,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4050 u20 20) u84 84),Z7044,(R u1 Z39 1)⟩,⟨(R u1 Z830 1),(R (R Z4849 u38 38) u106 106),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1902,(R (R Z5330 u90 90) u106 106),Z1902,Z1902⟩,⟨(R u57 Z3019 57),(R Z6028 u119 119),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4203 u22 22),(R Z7593 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R (R Z4955 u38 38) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,(R (R Z5480 u91 91) u107 107),Z2151,Z2151⟩,⟨Z3319,Z6386,Z3319,Z3319⟩⟩,⟨⟨Z477,Z4394,Z7792,Z477⟩,⟨Z1495,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1495,Z1495⟩,⟨Z2404,(R Z5624 u107 107),Z2404,Z2404⟩,⟨Z3545,Z6572,Z3545,Z3545⟩⟩,⟨⟨Z651,(R Z4659 u53 53),Z651,Z651⟩,⟨(R u65 Z1689 65),(R (R (R Z5174 u20 20) u53 53) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,(R Z5795 u107 107),Z2619,Z2619⟩,⟨Z3756,Z6885,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4086 u107 107),(R Z7134 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4870 u50 50) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1957,(R (R Z5381 u90 90) u106 106),Z1957,Z1957⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6124,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4263 u90 90),(R Z7690 u28 28),(R u71 Z331 71)⟩,⟨Z1182,(R Z5004 u38 38),Z1182,Z1182⟩,⟨Z2242,(R (R Z5505 u53 53) u91 91),Z2242,Z2242⟩,⟨Z3359,Z6432,Z3359,Z3359⟩⟩,⟨⟨(R Z540 u91 91),Z4443,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1558,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1558,Z1558⟩,⟨Z2437,(R (R Z5709 u38 38) u106 106),Z2437,Z2437⟩,⟨Z3596,Z6632,Z3596,Z3596⟩⟩,⟨⟨(R u80 Z692 80),(R Z4736 u91 91),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u100 Z1754 100),(R (R (R Z5202 u22 22) u50 50) u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2666,(R Z5826 u50 50),Z2666,Z2666⟩,⟨Z3859,(R Z6907 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4136 u20 20) u84 84),(R Z7250 u28 28),(R u100 Z182 100)⟩,⟨(R Z1044 u22 22),(R (R (R Z4906 u20 20) u84 84) u91 91),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1992 7),(R Z5426 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3195 126),Z6200,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4315 u91 91),(R Z7736 u28 28),(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),(R Z5032 u53 53),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2287,(R Z5541 u38 38),Z2287,Z2287⟩,⟨Z3422,Z6484,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4555 u106 106) u107 107),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R Z1600 u91 91),(R (R Z5126 u20 20) u84 84),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u80 Z2484 80),(R Z5736 u38 38),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3644,(R Z6670 u119 119),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4762 u20 20) u50 50) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1846 100),(R Z5234 u22 22),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z5871 u53 53),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,⟨(R Z3911 u90 90),Z6973,(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3975,(R Z6982 u28 28),(R u1 Z7 1)⟩,⟨(R u80 Z787 80),(R Z4771 u22 22),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u100 Z1851 100),(R (R Z5260 u22 22) u38 38),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u56 Z2888 56),Z5964,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4151 u20 20) u84 84) u106 106),(R (R Z7256 u28 28) u119 119),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,(R (R (R Z4912 u20 20) u84 84) u107 107),Z1053,Z1053⟩,⟨(R u71 Z2007 71),(R (R Z5433 u91 91) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3203 126),Z6224,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4326 u38 38) u91 91),(R Z7741 u28 28),(R u1 Z389 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5053 u53 53),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5551 u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3430,Z6500,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z585 80),(R Z4564 u106 106),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R Z1605 u91 91),(R (R (R (R Z5142 u20 20) u38 38) u50 50) u84 84),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u80 Z2493 80),(R Z5746 u38 38),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3661,(R Z6688 u119 119),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4012 u106 106),(R Z7021 u119 119),(R u65 Z28 65)⟩,⟨(R u80 Z806 80),(R (R Z4804 u91 91) u107 107),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u100 Z1867 100),(R (R (R Z5299 u22 22) u50 50) u53 53),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u121 Z2956 121),Z6004,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z291,(R (R Z4182 u20 20) u84 84),(R Z7526 u28 28),Z291⟩,⟨Z1110,(R Z4938 u90 90),Z1110,Z1110⟩,⟨(R u100 Z2074 100),(R (R Z5462 u38 38) u91 91),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z3261 u119 119),Z6356,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z452,(R Z4362 u91 91),(R (R Z7762 u28 28) u119 119),Z452⟩,⟨Z1461,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1461,Z1461⟩,⟨Z2347,(R (R Z5598 u38 38) u106 106),Z2347,Z2347⟩,⟨Z3491,(R Z6542 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z631,(R (R Z4608 u53 53) u107 107),Z631,Z631⟩,⟨(R u80 Z1651 80),(R (R (R (R Z5161 u20 20) u53 53) u84 84) u107 107),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u121 Z2550 121),(R (R Z5774 u50 50) u106 106),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3725,(R Z6841 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4058 u90 90),(R Z7097 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z849 65),(R Z4857 u38 38),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1911,(R (R Z5346 u50 50) u90 90),Z1911,Z1911⟩,⟨(R u57 Z3030 57),Z6060,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4220 u22 22) u107 107),Z7627,(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z4966,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2191,(R (R Z5488 u50 50) u91 91),Z2191,Z2191⟩,⟨Z3326,Z6402,Z3326,Z3326⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4407 u53 53),Z7844,(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1530 126),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2409,(R Z5634 u53 53),Z2409,Z2409⟩,⟨Z3566,Z6588,Z3566,Z3566⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4671,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R (R (R Z5181 u20 20) u50 50) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,(R (R Z5802 u50 50) u107 107),Z2642,Z2642⟩,⟨Z3762,(R Z6891 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4107 u53 53),Z7155,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z938 u20 20),(R Z4877 u50 50),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1971 u118 118),(R (R Z5391 u50 50) u90 90),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3115,Z6150,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4278 u90 90) u107 107),(R Z7695 u28 28),(R u7 Z337 7)⟩,⟨Z1222,(R Z5014 u106 106),Z1222,Z1222⟩,⟨Z2249,Z5513,Z2249,Z2249⟩,⟨Z3380,(R Z6448 u119 119),Z3380,Z3380⟩⟩,⟨⟨Z546,Z4466,Z546,Z546⟩,⟨Z1572,(R (R (R Z5111 u20 20) u53 53) u84 84),Z1572,Z1572⟩,⟨(R Z2450 u107 107),(R (R Z5715 u38 38) u106 106),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3614,Z6644,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z719 7),(R Z4747 u53 53),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1782,(R (R (R Z5212 u22 22) u91 91) u106 106),Z1782,Z1782⟩,⟨(R u100 Z2700 100),(R Z5834 u53 53),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3866,Z6925,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3983 u22 22),(R Z6995 u28 28),(R u1 Z15 1)⟩,⟨(R u80 Z794 80),(R Z4782 u22 22),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u100 Z1855 100),(R (R Z5266 u22 22) u38 38),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u56 Z2897 56),Z5976,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4160 u20 20) u84 84),Z7285,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1062,(R (R Z4916 u20 20) u84 84),Z1062,Z1062⟩,⟨(R u71 Z2018 71),(R (R Z5437 u50 50) u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6248,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4334 u91 91) u107 107),(R (R Z7747 u28 28) u119 119),(R u65 Z418 65)⟩,⟨Z1361,(R (R (R Z5060 u20 20) u22 22) u84 84),Z1361,Z1361⟩,⟨(R Z2321 u61 61),Z5559,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3441,Z6510,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z591 80),(R Z4582 u106 106),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2500 80),(R (R (R Z5755 u50 50) u106 106) u107 107),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3689,Z6702,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4019,Z7032,(R u65 Z32 65)⟩,⟨(R u80 Z810 80),(R Z4816 u106 106),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1871,(R (R Z5314 u90 90) u91 91),Z1871,Z1871⟩,⟨(R u121 Z2961 121),Z6014,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z295,(R (R Z4187 u20 20) u84 84),(R Z7568 u28 28),Z295⟩,⟨(R Z1124 u118 118),(R (R Z4946 u50 50) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2089 57),(R (R Z5468 u91 91) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3294 126),(R Z6364 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z456,(R Z4382 u106 106),(R Z7766 u28 28),Z456⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),(R Z5607 u38 38),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3503,(R Z6552 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z638,(R Z4619 u107 107),Z638,Z638⟩,⟨(R u1 Z1663 1),(R (R (R Z5166 u20 20) u50 50) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2607 u118 118),(R (R Z5779 u53 53) u106 106),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3737,(R (R Z6847 u28 28) u119 119),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4063 u91 91),(R Z7118 u28 28),(R u65 Z64 65)⟩,⟨(R u65 Z856 65),(R Z4861 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1921,(R (R (R Z5367 u38 38) u50 50) u90 90),Z1921,Z1921⟩,⟨(R u57 Z3034 57),Z6080,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4251 u22 22),(R Z7647 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z4973 u50 50),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,(R (R Z5494 u50 50) u91 91),Z2198,Z2198⟩,⟨Z3339,(R Z6410 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z503,Z4420,(R Z7851 u119 119),Z503⟩,⟨(R u126 Z1542 126),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2418,(R Z5642 u50 50),Z2418,Z2418⟩,⟨Z3574,(R Z6600 u119 119),Z3574,Z3574⟩⟩,⟨⟨(R u80 Z681 80),(R Z4690 u50 50),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R Z5186 u20 20) u84 84),(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,⟨Z2659,(R Z5810 u107 107),Z2659,Z2659⟩,⟨Z3823,Z6895,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7178 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,(R Z4889 u50 50),Z943,Z943⟩,⟨(R Z1976 u118 118),(R Z5418 u91 91),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3120,(R Z6166 u119 119),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z344 7),(R Z4284 u90 90),(R Z7717 u119 119),(R u7 Z344 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5019 u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2258,(R Z5517 u53 53),Z2258,Z2258⟩,⟨Z3386,Z6460,Z3386,Z3386⟩⟩,⟨⟨Z561,(R Z4523 u38 38),Z561,Z561⟩,⟨Z1581,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1581,Z1581⟩,⟨Z2454,(R (R Z5720 u38 38) u107 107),Z2454,Z2454⟩,⟨Z3619,(R Z6652 u119 119),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1790 u36 36),(R (R (R Z5218 u22 22) u53 53) u91 91),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2766 u118 118) u119 119),(R Z5842 u50 50),(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩,⟨Z3881,Z6959,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3992 u91 91),(R Z6999 u28 28),(R u65 Z19 65)⟩,⟨(R u80 Z798 80),(R Z4791 u90 90),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u100 Z1859 100),(R (R (R Z5271 u22 22) u50 50) u106 106),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5988,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4166 u20 20) u50 50) u84 84),(R Z7353 u28 28),(R Z268 u22 22)⟩,⟨Z1072,(R (R Z4921 u22 22) u90 90),Z1072,Z1072⟩,⟨(R u56 Z2038 56),(R Z5442 u91 91),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6272,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4339 u91 91),(R Z7752 u28 28),(R u65 Z427 65)⟩,⟨Z1439,(R (R (R Z5065 u20 20) u22 22) u84 84),Z1439,Z1439⟩,⟨Z2332,Z5565,Z2332,Z2332⟩,⟨Z3447,Z6518,Z3447,Z3447⟩⟩,⟨⟨Z615,(R Z4590 u107 107),Z615,Z615⟩,⟨(R u80 Z1635 80),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u57 Z2522 57),(R Z5761 u106 106),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3707,(R Z6738 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4026 u50 50),Z7040,(R u1 Z36 1)⟩,⟨(R u1 Z823 1),Z4825,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1897 u53 53),(R (R Z5319 u90 90) u91 91),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6022,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4195 u22 22) u91 91),(R Z7590 u28 28),(R u7 Z303 7)⟩,⟨(R Z1128 u118 118),(R Z4951 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2126 121),(R (R Z5473 u91 91) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3315 u120 120),Z6376,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z462,(R Z4387 u107 107),Z7779,Z462⟩,⟨Z1485,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1485,Z1485⟩,⟨Z2401,(R Z5617 u107 107),Z2401,Z2401⟩,⟨Z3519,(R (R Z6566 u28 28) u119 119),Z3519,Z3519⟩⟩,⟨⟨Z647,(R Z4635 u53 53),Z647,Z647⟩,⟨(R u1 Z1675 1),(R (R Z5171 u20 20) u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2612 u118 118),(R Z5791 u107 107),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3752,Z6878,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4082 u106 106),(R Z7130 u28 28),(R u65 Z68 65)⟩,⟨Z897,(R Z4866 u106 106),Z897,Z897⟩,⟨Z1952,(R (R Z5377 u90 90) u106 106),Z1952,Z1952⟩,⟨Z3071,(R Z6100 u119 119),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),(R Z4258 u90 90),Z7683,(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),Z4990,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2212,(R (R Z5499 u53 53) u91 91),Z2212,Z2212⟩,⟨Z3353,Z6424,Z3353,Z3353⟩⟩,⟨⟨Z515,(R Z4434 u107 107),Z515,Z515⟩,⟨Z1554,(R (R Z5102 u20 20) u84 84),Z1554,Z1554⟩,⟨Z2429,(R Z5649 u53 53),Z2429,Z2429⟩,⟨Z3591,Z6622,Z3591,Z3591⟩⟩,⟨⟨(R u80 Z689 80),Z4730,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1744,(R (R (R Z5198 u22 22) u90 90) u106 106),Z1744,Z1744⟩,⟨Z2663,Z5821,Z2663,Z2663⟩,⟨Z3837,Z6899,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z7238 u28 28),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4894 u53 53),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1986 7),(R Z5423 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6192,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4310 u90 90),Z7730,(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R (R Z5023 u50 50) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2268 u36 36),(R Z5534 u38 38),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3413,Z6472,Z3413,Z3413⟩⟩,⟨⟨Z574,(R (R Z4539 u38 38) u53 53),Z574,Z574⟩,⟨Z1589,(R (R (R Z5121 u20 20) u50 50) u84 84),Z1589,Z1589⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z5731 u38 38),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3635,Z6664,Z3635,Z3635⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z4759 u20 20) u84 84) u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u100 Z1797 100),(R Z5227 u22 22),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u56 Z2830 56),(R (R Z5858 u50 50) u53 53),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3886,Z6968,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4007 u38 38),Z7006,(R u65 Z23 65)⟩,⟨(R u80 Z802 80),(R Z4797 u90 90),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u100 Z1863 100),(R (R Z5278 u22 22) u107 107),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u121 Z2952 121),Z5996,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z287,(R (R Z4171 u20 20) u84 84),(R Z7359 u28 28),Z287⟩,⟨Z1103,(R (R Z4927 u22 22) u106 106),Z1103,Z1103⟩,⟨(R u100 Z2061 100),(R (R Z5457 u38 38) u91 91),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3256,(R Z6292 u119 119),Z3256,Z3256⟩⟩,⟨⟨Z436,(R (R Z4347 u50 50) u91 91),(R (R Z7758 u28 28) u119 119),Z436⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R (R Z5069 u20 20) u22 22) u53 53) u84 84),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2342,Z5580,Z2342,Z2342⟩,⟨Z3456,(R Z6532 u119 119),Z3456,Z3456⟩⟩,⟨⟨Z625,(R Z4595 u107 107),Z625,Z625⟩,⟨(R u80 Z1642 80),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2542 121),(R Z5766 u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3715,Z6757,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4051 u20 20) u84 84),Z7046,(R u1 Z40 1)⟩,⟨(R u65 Z840 65),(R Z4852 u38 38),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1903,(R (R Z5331 u90 90) u107 107),Z1903,Z1903⟩,⟨(R u57 Z3020 57),Z6036,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4211 u22 22) u38 38),(R Z7594 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R (R Z4956 u91 91) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5481 u91 91),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3321,Z6392,Z3321,Z3321⟩⟩,⟨⟨(R Z487 u90 90),Z4396,Z7812,(R Z487 u90 90)⟩,⟨Z1496,(R (R (R Z5088 u20 20) u84 84) u91 91),Z1496,Z1496⟩,⟨Z2405,(R Z5626 u50 50),Z2405,Z2405⟩,⟨Z3547,Z6574,Z3547,Z3547⟩⟩,⟨⟨Z652,Z4666,Z652,Z652⟩,⟨(R u65 Z1692 65),(R (R Z5176 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R (R Z5796 u50 50) u107 107),Z2620,Z2620⟩,⟨Z3757,Z6887,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z88,(R Z4087 u107 107),(R Z7135 u28 28),Z88⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4871 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1959,(R (R Z5382 u90 90) u107 107),Z1959,Z1959⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6126,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4271 u38 38) u90 90),(R Z7691 u28 28),(R u71 Z332 71)⟩,⟨(R u56 Z1191 56),(R Z5005 u38 38),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2243,(R Z5508 u91 91),Z2243,Z2243⟩,⟨Z3372,Z6440,Z3372,Z3372⟩⟩,⟨⟨(R Z541 u107 107),(R Z4446 u50 50),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1559,(R (R Z5107 u20 20) u84 84),Z1559,Z1559⟩,⟨Z2441,(R (R Z5710 u38 38) u106 106),Z2441,Z2441⟩,⟨Z3608,Z6634,Z3608,Z3608⟩⟩,⟨⟨(R u80 Z693 80),Z4737,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1757,(R (R Z5207 u22 22) u90 90),Z1757,Z1757⟩,⟨(R u56 Z2671 56),(R Z5827 u50 50),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3860,Z6908,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4138 u20 20) u84 84),(R Z7252 u28 28),(R u100 Z185 100)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z4907 u20 20) u84 84),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u7 Z1993 7),(R (R Z5427 u53 53) u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3198 126),Z6204,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4316 u91 91),(R Z7737 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1280 121),Z5040,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z2288 100),(R (R Z5542 u106 106) u107 107),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3424,Z6486,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z579 80),(R (R Z4556 u106 106) u107 107),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R Z1601 u91 91),(R (R (R (R Z5138 u20 20) u38 38) u84 84) u106 106),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2485,(R (R Z5738 u38 38) u50 50),Z2485,Z2485⟩,⟨Z3645,(R Z6672 u119 119),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4764 u20 20) u53 53) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1847 100),(R Z5239 u22 22),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u56 (R u54 Z2881 54) 56),Z5956,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,⟨(R Z3935 u106 106),Z6975,(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34690 ok34690)
