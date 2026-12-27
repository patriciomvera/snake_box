import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s38738 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 7453376411968333201450) (lf 90117)) (node (lf 15436464295) (lf 9150638986443679940632) (lf 15436464295) (lf 15436464295)) (node (lf 57729259970569) (lf 8043735281518988918842) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143526599) (lf 6493920523659648335884) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1400971) (lf 3219847) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 1144030862041055272) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 8634085142770878251080) (lf 5436465227) (lf 5436465227)) (node (lf 13503584176538450182190) (lf 8559982885914686996500) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 116558434312324) (lf 123151745204235) (lf 116558434312324) (lf 116558434312324)) (node (lf 105015911276715) (lf 9150611975841031946284) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827015) (lf 9372063002007264231514) (lf 1827015) (lf 1827015)) (node (lf 1007707) (lf 7231844337501482516506) (lf 1007707) (lf 1007707))) (node (node (lf 2214797329) (lf 15704342539) (lf 2214797329) (lf 2214797329)) (node (lf 55530505150531) (lf 954865381221548086) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332689952801) (lf 7674512142180183867400) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 7674737335355692335136) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3277145) (lf 936853188446388286) (lf 1597603)) (node (lf 1400875) (lf 102258474123304) (lf 1400875) (lf 1400875)) (node (lf 936859236700815496) (lf 9371972912422530613306) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 57731273498665) (lf 7231817308207136849932) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 385035) (lf 837753102903230488) (lf 385035) (lf 385035)) (node (lf 35737416622121) (lf 15435874344) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714443) (lf 116561923440716) (lf 16040714443) (lf 16040714443)) (node (lf 1144045712428351662) (lf 7010501419716539875348) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 88520954912905) (lf 1008908580441292858) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956063) (lf 139646432886836) (lf 69823350956063) (lf 69823350956063)) (node (lf 1549304248956157976) (lf 136354743648356) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 1148553160883421374) (lf 855785094605422618) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 123158188531864) (lf 774702702281457688) (lf 123158188531864) (lf 123158188531864)) (node (lf 125907840344261) (lf 1053952271081603126) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772475619) (lf 7453205256490795139080) (lf 15772475619) (lf 15772475619)) (node (lf 3391789) (lf 7231916400593078714404) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3424613) (lf 1071984267011932264) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 128649974431784) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206509461699) (lf 116561118134336) (lf 129206509461699) (lf 129206509461699)) (node (lf 128108541542600) (lf 8560027917512914272268) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5435957261) (lf 94561624227851) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 900814488306368556) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556937) (lf 8412697198885266473044) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023603) (lf 7453250299084138692628) (lf 2023603) (lf 2023603))) (node (node (lf 837756402512576650) (lf 1144019867797536832) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1144019871287591070) (lf 918844280247222324) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 122610245001371) (lf 101164466003980) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 7010501426313609642016) (lf 3227913) (lf 3227913))) (node (node (lf 8338730055520019054755) (lf 7379535382582227583000) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151028807) (lf 1035947767908483126) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678058756990325784612) (lf 7231889363602151653384) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3424567) (lf 828759099599880230) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605864921497911300) (lf 3244399) (lf 8560226107782356140102) (lf 79791760605864921497911300)) (node (lf 97318390292645) (lf 1053952271081603112) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386436) (lf 139650862661696) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 131407411765419) (lf 7453367388276404027404) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013756563) (lf 119852807651339) (lf 12013756563) (lf 12013756563)) (node (lf 1396180759362289702) (lf 109962706092076) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1728707) (lf 136353669906516) (lf 1728707) (lf 1728707)) (node (lf 17114800375) (lf 7674737328758622568468) (lf 17114800375) (lf 17114800375))) (node (node (lf 6375612447) (lf 14630871130) (lf 6375612447) (lf 6375612447)) (node (lf 106115221553312) (lf 14630469684) (lf 106115221553312) (lf 106115221553312)) (node (lf 12913153249393756454942) (lf 7231754255613330292744) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277083) (lf 8560081971703559094304) (lf 3277083) (lf 3277083))) (node (node (lf 1026915284114751620) (lf 8265096191712208519192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 1117021358502264886) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 7305793433487435923464) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522881) (lf 7674728331454972461094) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548875) (lf 3211601) (lf 891813893100847152) (lf 548875)) (node (lf 57727112241189) (lf 837764092583575592) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028745) (lf 9150539925943575281722) (lf 7047028745) (lf 7047028745)) (node (lf 135805726941351) (lf 7305577262904345001996) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5167489029) (lf 3441021) (lf 5167489029) (lf 5167489029)) (node (lf 11879702699) (lf 14630469672) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 8486529204579442917448) (lf 5302214727) (lf 5302214727)) (node (lf 110621361574202983892762670) (lf 828750302298767380) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10604445842) (lf 126453166161974) (lf 10604445842) (lf 10604445842)) (node (lf 104466155454634) (lf 136350985551916) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510256201) (lf 9150612004428334268512) (lf 6510256201) (lf 6510256201)) (node (lf 208915397509228) (lf 8781370839695903424538) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 6509830161) (lf 16643981323) (lf 6509830161) (lf 6509830161)) (node (lf 55531042054213) (lf 900825483422728246) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321377) (lf 5903651732698609958920) (lf 15101321377) (lf 15101321377)) (node (lf 3326247) (lf 8560199065293870940192) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 1044942878038360132) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 119852807651368) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044949476249731208) (lf 9150639005135377612858) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66527500738633) (lf 8781343810401557757964) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647215) (lf 105562444922920) (lf 647215) (lf 647215)) (node (lf 11215841098488869093392) (lf 16643981352) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092566125297862) (lf 8634085144969901506636) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974947) (lf 8781388850795878055956) (lf 974947) (lf 974947))) (node (node (lf 828750302635262088) (lf 1144016568389681163) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 96114251527134608856825886) (lf 981886979388424244) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 52232909840411) (lf 9371999958209550696550) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 1071957876719599642) (lf 3227907) (lf 3227907))) (node (node (lf 2886000675) (lf 900803493190074392) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 1008918473160097846) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442787) (lf 6493992579054663139336) (lf 15772442787) (lf 15772442787)) (node (lf 3178801) (lf 8560081973902582349860) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221666949) (lf 3359079) (lf 8560181067388035842110) (lf 13221666949)) (node (lf 1417261) (lf 864793387331960872) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 8412724209487914467392) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 8560036924712169029644) (lf 1925227) (lf 1925227))) (node (node (lf 3288604689) (lf 981879286095626284) (lf 3288604689) (lf 3288604689)) (node (lf 3691405331) (lf 1008900880973873196) (lf 3691405331) (lf 3691405331)) (node (lf 123159329751240) (lf 8634085149367948017748) (lf 123159329751240) (lf 123159329751240)) (node (lf 135255098540210) (lf 891813891221798932) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 8043618172539877081226) (lf 1008918473160097803) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028272) (lf 1117002666804314164) (lf 175926223028272) (lf 175926223028272)) (node (lf 1794261) (lf 1044925281758674980) (lf 1794261) (lf 1794261)) (node (lf 3178765) (lf 6494001599448057430048) (lf 3178765) (lf 3178765))) (node (node (lf 55528894275619) (lf 9371783742546483036184) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736542807803314182) (lf 1035951066443415606) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108474425509) (lf 7305703361494888349704) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391803) (lf 882806693175001126) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10201669764) (lf 3342703) (lf 8560289163674697580624) (lf 10201669764)) (node (lf 96768634470564) (lf 954875276826345512) (lf 96768634470564) (lf 96768634470564)) (node (lf 114912724082885) (lf 112163608428616) (lf 114912724082885) (lf 114912724082885)) (node (lf 129207784521898) (lf 8781559983183671934988) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 3556941843) (lf 425991) (lf 3556941843) (lf 3556941843)) (node (lf 16644571321) (lf 8412670155297269645356) (lf 16644571321) (lf 16644571321)) (node (lf 1744981) (lf 123159932829786) (lf 1744981) (lf 1744981)) (node (lf 2089207) (lf 8781559987581718446100) (lf 2089207) (lf 2089207))) (node (node (lf 10805829787) (lf 1026943867054456843) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 1117015860944044084) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195679) (lf 8559919828922833928200) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391773) (lf 909828290536620064) (lf 3391773) (lf 3391773))) (node (node (lf 1368103) (lf 8265123213309972791320) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 1144050653250650166) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214782563847118798886) (lf 7674737322161552801800) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227973) (lf 8191264187117543702566) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 7305793455477668479024) (lf 1204357)) (node (lf 26940786647049) (lf 981879282806915112) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035271) (lf 8634058113476532584506) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266394278) (lf 8559955859918876213260) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 94567463469188) (lf 3359103) (lf 94567463469188) (lf 94567463469188)) (node (lf 11745452199) (lf 15033172008) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 126457259802696) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485263) (lf 7453205263087864905748) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1677893641) (lf 136348770959414) (lf 1677893641) (lf 1677893641)) (node (lf 855786745484361882) (lf 109955995058228) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5704851481) (lf 128657893703776) (lf 5704851481) (lf 5704851481)) (node (lf 14093884496544902529086) (lf 7453223280784909303834) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 87046201075363972919787536) (lf 774702701744554008) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926090784102505085681668) (lf 1026926274868150326) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859683) (lf 7231817306008113594376) (lf 1859683) (lf 1859683)) (node (lf 3522857) (lf 8781587015776552484896) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630618117) (lf 3277151) (lf 1044943977549987910) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 139646432870440) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979623499) (lf 8633977051981774651456) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282128667113555558440) (lf 7010483400919983849484) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1695883) (lf 126453166161960) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 918828887084269612) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395921) (lf 9150611993433217990732) (lf 53331750395921) (lf 53331750395921)) (node (lf 1007699) (lf 7010510426915794632724) (lf 1007699) (lf 1007699))) (node (node (lf 3959644179) (lf 981890281211904064) (lf 3959644179) (lf 3959644179)) (node (lf 140200686117051) (lf 1116994970222805044) (lf 140200686117051) (lf 140200686117051)) (node (lf 12765696389844702937114) (lf 139653681234026) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3318163) (lf 7674755346455666966554) (lf 3318163) (lf 3318163))) (node (node (lf 11476967587) (lf 837753097467379736) (lf 11476967587) (lf 11476967587)) (node (lf 7822338331541218279556) (lf 1008922871206674486) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930162520133) (lf 7453223270889304653832) (lf 59930162520133) (lf 59930162520133)) (node (lf 3375413) (lf 7453340379872779288612) (lf 3375413) (lf 3375413)))) (node (node (node (lf 319495) (lf 3539303) (lf 8191291221909447508030) (lf 319495)) (node (lf 59926403964965) (lf 1144016568389681192) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 8486529200181396406336) (lf 1679437) (lf 1679437)) (node (lf 59930564976683) (lf 7453277316283856453644) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1812111379) (lf 1116987274916986924) (lf 1812111379) (lf 1812111379)) (node (lf 29140480991253) (lf 1144008871808253996) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704933395) (lf 8486529211176512684116) (lf 5704933395) (lf 5704933395)) (node (lf 958517) (lf 1044936278552674324) (lf 958517) (lf 958517))) (node (node (lf 2214764557) (lf 13691347020) (lf 2214764557) (lf 2214764557)) (node (lf 106115691389105) (lf 1008922871206674484) (lf 106115691389105) (lf 106115691389105)) (node (lf 1745101) (lf 114361558327376) (lf 1745101) (lf 1745101)) (node (lf 3162383) (lf 7674593220167616217120) (lf 3162383) (lf 3162383))) (node (node (lf 55528088969221) (lf 7822320290746845429784) (lf 55528088969221) (lf 55528088969221)) (node (lf 13490512067) (lf 1035953265466703926) (lf 13490512067) (lf 13490512067)) (node (lf 127558718603428) (lf 891813890416492552) (lf 127558718603428) (lf 127558718603428)) (node (lf 3211583) (lf 999900283486847014) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13423018121) (lf 3252619) (lf 13423018121) (lf 13423018121)) (node (lf 96768634421388) (lf 1117004865827602472) (lf 96768634421388) (lf 96768634421388)) (node (lf 112713566560397) (lf 8486457146985404858440) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742765) (lf 6051225691885624573972) (lf 7315742765) (lf 7315742765))) (node (node (lf 5704425477) (lf 139646432870411) (lf 5704425477) (lf 5704425477)) (node (lf 136352328261784) (lf 8265123224305089069100) (lf 136352328261784) (lf 136352328261784)) (node (lf 12544308434414017740820) (lf 9371972930014716657754) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1693419988264583272) (lf 8560289130689348747284) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302683) (lf 1144037459983581280) (lf 1302683) (lf 1302683)) (node (lf 15235326147) (lf 15435874356) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862815) (lf 6124985639985762959368) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522845) (lf 1071957877122252832) (lf 3522845) (lf 3522845))) (node (node (lf 88858040197222780681601030) (lf 8486511163792654336024) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028807) (lf 105565599039546) (lf 7047028807) (lf 7047028807)) (node (lf 128108608643271) (lf 8781559980984648679432) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211591) (lf 8560226090190170095654) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335435) (lf 3490133) (lf 8560226095687728234544) (lf 1335435)) (node (lf 10920940892388331929636) (lf 11543085096) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 114912455598217) (lf 123157785346106) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870067985174806694) (lf 6125012663782550487052) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 139275) (lf 3473791) (lf 139275) (lf 139275)) (node (lf 16040452263) (lf 1053967664244621352) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 136352864600136) (lf 14966989007) (lf 14966989007)) (node (lf 1144045712696983758) (lf 6125057704176870785044) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12416393365) (lf 918836587893719098) (lf 12416393365) (lf 12416393365)) (node (lf 69823350956091) (lf 125351036895284) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120967193) (lf 126459138850916) (lf 8120967193) (lf 8120967193)) (node (lf 140204243271902) (lf 7453232287984164061210) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 105563922088088) (lf 1008889885857480728) (lf 105563922088088) (lf 105563922088088)) (node (lf 117111478853827) (lf 918844280247222326) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504023779) (lf 6493974564656153624584) (lf 15504023779) (lf 15504023779)) (node (lf 3260715) (lf 7453232293481722200100) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 999913478834339920) (lf 9463472261)) (node (lf 129204227498147) (lf 116553870131240) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385788735498) (lf 8633995066380284166208) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835915977) (lf 7674566187574735667212) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113261375897738) (lf 1138728) (lf 113261375897738) (lf 113261375897738)) (node (lf 12886352046) (lf 1116987273641361452) (lf 12886352046) (lf 12886352046)) (node (lf 12396644407632502292496) (lf 9150639015030982262860) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 679987) (lf 7674593213570546450452) (lf 679987) (lf 679987))) (node (node (lf 85232590957989897410068490) (lf 12885426187) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551866527) (lf 1026926274868150324) (lf 140200551866527) (lf 140200551866527)) (node (lf 14698569883) (lf 666609718516678668) (lf 14698569883) (lf 14698569883)) (node (lf 3547567) (lf 8560226083593100328986) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 1035911484024471576) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167501956) (lf 1117009263874179126) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731139018789) (lf 7231871349203642138632) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506485) (lf 7674755351953225105444) (lf 3506485) (lf 3506485)))) (node (node (node (lf 22541666230281) (lf 3391851) (lf 8560226106682844512324) (lf 22541666230281)) (node (lf 59926403915789) (lf 1035933474257109032) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 9371972915721065496640) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261412394) (lf 909828289194442764) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14161191059) (lf 105557411659787) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461588500) (lf 8633941012189639344172) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1745107) (lf 9371972926716181774420) (lf 1745107) (lf 1745107)) (node (lf 8121147447) (lf 7453367392674450538516) (lf 8121147447) (lf 8121147447))) (node (node (lf 156132798791692) (lf 1144030862041055243) (lf 156132798791692) (lf 156132798791692)) (node (lf 106115624272048) (lf 1144030862041055284) (lf 106115624272048) (lf 106115624272048)) (node (lf 69825498701903) (lf 5903588682303826657288) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293455) (lf 7453250305681208459296) (lf 3293455) (lf 3293455))) (node (node (lf 125905692565667) (lf 8265060162915189489688) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893165251) (lf 1144039658134208566) (lf 13893165251) (lf 13893165251)) (node (lf 1892455) (lf 7305766411889671651336) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 7674701309857208188966) (lf 3375425) (lf 3375425)))) (node (node (node (lf 352267) (lf 3449251) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 1026937269984591912) (lf 4228259887) (lf 4228259887)) (node (lf 14027432077) (lf 8634058121173113978952) (lf 14027432077) (lf 14027432077)) (node (lf 1957999) (lf 7231817312605183361044) (lf 1957999) (lf 1957999))) (node (node (lf 83572884127876) (lf 116553870131211) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957909034) (lf 8634085127377715462188) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14967005383) (lf 9150639022727563657306) (lf 14967005383) (lf 14967005383)) (node (lf 16712122552) (lf 6125039693076896153626) (lf 16712122552) (lf 16712122552))) (node (node (lf 1826975) (lf 15435874315) (lf 1826975) (lf 1826975)) (node (lf 14161633475) (lf 16643981364) (lf 14161633475) (lf 14161633475)) (node (lf 9371954918371161129118) (lf 7010429355525432049672) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277089) (lf 7305793446681575456800) (lf 3277089) (lf 3277089))) (node (node (lf 127005338427555) (lf 125354526933016) (lf 127005338427555) (lf 127005338427555)) (node (lf 57729796874309) (lf 9371846811632964010042) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407277777063) (lf 5903624713299868942348) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342663) (lf 909828291207708714) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3457357) (lf 7674755355251759988778) (lf 286725)) (node (lf 126455515504802) (lf 136349643374616) (lf 126455515504802) (lf 126455515504802)) (node (lf 7047094345) (lf 8265096210403906191418) (lf 7047094345) (lf 7047094345)) (node (lf 131407143526567) (lf 828743704692031500) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 3375485) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 1008926169741606952) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 123158724870216) (lf 5436465223) (lf 5436465223)) (node (lf 13503516619794991923246) (lf 8781343814799604269076) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1253523) (lf 123154631229494) (lf 1253523) (lf 1253523)) (node (lf 105015911276699) (lf 9371972904725949218860) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023647) (lf 8486529217773582450784) (lf 2023647) (lf 2023647)) (node (lf 1007675) (lf 7305631313796454940698) (lf 1007675) (lf 1007675))) (node (node (lf 4362346521) (lf 15704612970) (lf 4362346521) (lf 4362346521)) (node (lf 55531042021443) (lf 1026922976333217846) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510223393) (lf 8191020976244990836744) (lf 6510223393) (lf 6510223393)) (node (lf 3211559) (lf 8560181050895361425440) (lf 3211559) (lf 3211559)))) (node (node (node (lf 873787397950750852) (lf 3359067) (lf 891820490707484740) (lf 873787397950750852)) (node (lf 58827831877675) (lf 105557411659816) (lf 58827831877675) (lf 58827831877675)) (node (lf 8560226109437932765320) (lf 126456320278586) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500755017) (lf 7305604284502109274124) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385031) (lf 1143997876691730443) (lf 385031) (lf 385031)) (node (lf 35737416605737) (lf 15704342568) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966972615) (lf 9150539935839179931724) (lf 14966972615) (lf 14966972615)) (node (lf 9372022478413690945710) (lf 7231862348601457147924) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 101715631349909) (lf 1026922976333217803) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638576148511) (lf 864793387331960884) (lf 34638576148511) (lf 34638576148511)) (node (lf 12691900407449651839000) (lf 139653278580836) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3162371) (lf 909828290133966874) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 7822194189957278826520) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 13422362678) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007363) (lf 7674566185375712411656) (lf 15504007363) (lf 15504007363)) (node (lf 3457325) (lf 7305703376888051138596) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3457381) (lf 7453367415764194721854) (lf 11074117765)) (node (lf 8633913991695816810634) (lf 442408) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314800843) (lf 9371900858127027437632) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117020816129425608) (lf 6494001588452941152268) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2214731785) (lf 94567328563244) (lf 2214731785) (lf 2214731785)) (node (lf 3557187603) (lf 918828887084285996) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229322191048) (lf 8634058127770183745620) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859795) (lf 7453277320681902964756) (lf 1859795) (lf 1859795))) (node (node (lf 981871590588432522) (lf 13422911560) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1144019321196232862) (lf 954873077803057204) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 120410684874907) (lf 101165002874900) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 7231862355198526914592) (lf 3260681) (lf 3260681))) (node (node (lf 1351717) (lf 8486340027006813945880) (lf 1351717) (lf 1351717)) (node (lf 56630151012419) (lf 1053962166686400566) (lf 56630151012419) (lf 56630151012419)) (node (lf 107598678076771388835266596) (lf 7453250292487068925960) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473719) (lf 7305703377987562766374) (lf 3473719) (lf 3473719)))) (node (node (node (lf 79791760605869319544422404) (lf 3260783) (lf 8781587036667273412678) (lf 79791760605869319544422404)) (node (lf 97318390292621) (lf 13422362664) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386380) (lf 9372062987713613070400) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 130857656139978) (lf 7453376395475658784780) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14161240211) (lf 119856096297012) (lf 14161240211) (lf 14161240211)) (node (lf 1396180759832092710) (lf 8265060173910305767468) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 1728659) (lf 139652204838996) (lf 1728659) (lf 1728659)) (node (lf 16712130791) (lf 7674755343157132083220) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228112411) (lf 1117012563684425818) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 1117012562409111604) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424664121374) (lf 7305541231908302716936) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293467) (lf 855785095008075808) (lf 3293467) (lf 3293467))) (node (node (lf 125355399856260) (lf 8412670144302153367576) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120453701) (lf 1144042956669141046) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808365607) (lf 7453367386077380771848) (lf 61029808365607) (lf 61029808365607)) (node (lf 3547567) (lf 7453376409769309945894) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 909828291610361904) (lf 548899)) (node (lf 26940786663433) (lf 864785690750451752) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614661) (lf 9371900854828492554298) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143297191) (lf 7453151215494289850380) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5167751181) (lf 3473789) (lf 5167751181) (lf 5167751181)) (node (lf 11879702695) (lf 1117012562409111592) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 125357748158536) (lf 6375989323) (lf 6375989323)) (node (lf 140203773485287) (lf 7010483405318030360596) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1253401) (lf 128652189450294) (lf 1253401) (lf 1253401)) (node (lf 104466155454618) (lf 139649520484396) (lf 104466155454618) (lf 104466155454618)) (node (lf 8120967253) (lf 9371972933313251541088) (lf 8120967253) (lf 8120967253)) (node (lf 2089087) (lf 6125057707475405668378) (lf 2089087) (lf 2089087))) (node (node (lf 6510092321) (lf 16644137080) (lf 6510092321) (lf 6510092321)) (node (lf 55530236715013) (lf 918839882200645686) (lf 55530236715013) (lf 55530236715013)) (node (lf 123710025113761) (lf 6051225685288554807304) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408169) (lf 8781559994178788212768) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 1071964475802632260) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 123151745187880) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 136351925076026) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 6051252709085342334988) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81605370723245044590002182) (lf 109960491499560) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 17046683688) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712209) (lf 123158993305676) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 6272640663966070390804) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 1144016569262653498) (lf 1269787) (lf 1269787)) (node (lf 96114251527134608588390430) (lf 1035930175722176564) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 50033349713947) (lf 136354877866086) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 7453340374375221149722) (lf 3252619) (lf 3252619))) (node (node (lf 3422871587) (lf 1026904284635496472) (lf 3422871587) (lf 3422871587)) (node (lf 125907840311429) (lf 1026932871938015286) (lf 125907840311429) (lf 125907840311429)) (node (lf 8634112179769926238370) (lf 828752500516749320) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211569) (lf 855785095276511268) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221798021) (lf 3408231) (lf 7674755366246876266558) (lf 13221798021)) (node (lf 26941055131685) (lf 1026922976333217832) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478226456714) (lf 8634085138372831739968) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030211084363) (lf 8781397853597086302220) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 5436088337) (lf 1026915279751708683) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 1026915279751790636) (lf 12550824099) (lf 12550824099)) (node (lf 123159329734856) (lf 123159530176596) (lf 123159329734856) (lf 123159329734856)) (node (lf 991349) (lf 909828289731313684) (lf 991349) (lf 991349))) (node (node (lf 2214813717) (lf 1008918476045942860) (lf 2214813717) (lf 2214813717)) (node (lf 175926223028256) (lf 1008918473160097844) (lf 175926223028256) (lf 175926223028256)) (node (lf 1794253) (lf 101166210834470) (lf 1794253) (lf 1794253)) (node (lf 3244301) (lf 828753601639006240) (lf 3244301) (lf 3244301))) (node (node (lf 29140078370853) (lf 8412580072309605793816) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736546106405347334) (lf 1053965465221333046) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 125909316706469) (lf 7674638242969750470664) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440955) (lf 891813892429758502) (lf 3440955) (lf 3440955)))) (node (node (node (lf 109961364447364) (lf 3482023) (lf 8781695128555888640080) (lf 109961364447364)) (node (lf 792728653582860428) (lf 1008918473160097832) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027432139) (lf 9150503904843137646664) (lf 14027432139) (lf 14027432139)) (node (lf 1071985919098699946) (lf 8560226075896518934540) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3556974613) (lf 425995) (lf 3556974613) (lf 3556974613)) (node (lf 136352328261784) (lf 8634031084182186917932) (lf 136352328261784) (lf 136352328261784)) (node (lf 5704933397) (lf 8634103167064992415834) (lf 5704933397) (lf 5704933397)) (node (lf 2023655) (lf 8191291198819703324692) (lf 2023655) (lf 2023655))) (node (node (lf 1319071) (lf 15033171979) (lf 1319071) (lf 1319071)) (node (lf 13356277955) (lf 15301640244) (lf 13356277955) (lf 13356277955)) (node (lf 15101321423) (lf 5682263782215928414216) (lf 15101321423) (lf 15101321423)) (node (lf 3440925) (lf 936849888300892192) (lf 3440925) (lf 3440925))) (node (node (lf 30239321546787) (lf 8412697165899917639704) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436416071) (lf 7379562422871689527354) (lf 5436416071) (lf 5436416071)) (node (lf 108203214755541699262988326) (lf 8560181037701221892104) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260741) (lf 8560199068592405823526) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 7674728336952530599984) (lf 1335429)) (node (lf 57727649128485) (lf 1008900880973791272) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614601) (lf 119859250413626) (lf 114912455614601) (lf 114912455614601)) (node (lf 8781695141208057757862) (lf 8781316788803793485836) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112159649513604) (lf 3383707) (lf 112159649513604) (lf 112159649513604)) (node (lf 12819226795) (lf 1117015860944044072) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 128656283091016) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485231) (lf 7674566191972782178324) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2214797321) (lf 139646432886795) (lf 2214797321) (lf 2214797321)) (node (lf 1564735) (lf 112155286749236) (lf 1564735) (lf 1564735)) (node (lf 8120868889) (lf 136354475212896) (lf 8120868889) (lf 8120868889)) (node (lf 14093884496544902398014) (lf 7674584209669826576410) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 106113677910169) (lf 83566373699608) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681079912863791333380) (lf 12885426230) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 7453178234893030866952) (lf 6913040483) (lf 6913040483)) (node (lf 3162411) (lf 8781695102167609573408) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 1071965575314260038) (lf 2483200005)) (node (lf 102816082665643) (lf 102258474139688) (lf 102816082665643) (lf 102816082665643)) (node (lf 99739700883462732043010058) (lf 109964048269376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196222757367775272) (lf 7231844329804901122060) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1433759) (lf 128652189450280) (lf 1433759) (lf 1433759)) (node (lf 105564995961004) (lf 954857684640104492) (lf 105564995961004) (lf 105564995961004)) (node (lf 12396644407632502292552) (lf 9371972922318135263308) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1007667) (lf 7231871355800711905300) (lf 1007667) (lf 1007667))) (node (node (lf 6107127827) (lf 1008911876090232843) (lf 6107127827) (lf 6107127827)) (node (lf 140200686117039) (lf 1144016568389681204) (lf 140200686117039) (lf 140200686117039)) (node (lf 12765696388194831515674) (lf 9372063010803357253738) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326211) (lf 8191264180520473935898) (lf 3326211) (lf 3326211))) (node (node (lf 12013838499) (lf 864774695634255896) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 1026937269984591926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 55531981545509) (lf 7674584199774221926408) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391797) (lf 7305793448880598712356) (lf 3391797) (lf 3391797)))) (node (node (node (lf 581639) (lf 3309929) (lf 7674737355146901635140) (lf 581639)) (node (lf 26941055082509) (lf 954868679756480552) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 8634103152771341254720) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076604459) (lf 8560081960708442816524) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1220755) (lf 3624304651) (lf 1220755) (lf 1220755)) (node (lf 1387172460461703204) (lf 7822257251347178405932) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6107586627) (lf 8634103163766457532500) (lf 6107586627) (lf 6107586627)) (node (lf 2023543) (lf 1071957876316946452) (lf 2023543) (lf 2023543))) (node (node (lf 156132798840852) (lf 1117004867103031372) (lf 156132798840852) (lf 156132798840852)) (node (lf 106115691389089) (lf 1026937269984591924) (lf 106115691389089) (lf 106115691389089)) (node (lf 123159933780172) (lf 127555697860712) (lf 123159933780172) (lf 123159933780172)) (node (lf 3211535) (lf 8191102054232423186464) (lf 3211535) (lf 3211535))) (node (node (lf 55528894341157) (lf 8265042148516679974936) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893181639) (lf 1053967664244621366) (lf 13893181639) (lf 13893181639)) (node (lf 1044961022799544484) (lf 909828288926007304) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3277119) (lf 1044936279760633894) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 1144026463994478632) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 116561655005256) (lf 13758980237) (lf 13758980237)) (node (lf 7315693645) (lf 6125012668180596998164) (lf 7315693645) (lf 7315693645))) (node (node (lf 5704687637) (lf 102258474139659) (lf 5704687637) (lf 5704687637)) (node (lf 1531963) (lf 8634058105779951190060) (lf 1531963) (lf 1531963)) (node (lf 14295916741) (lf 8634112174264247173210) (lf 14295916741) (lf 14295916741)) (node (lf 136905775456441) (lf 8781650059574266019860) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12819095707) (lf 15301640199) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 1144040757645852724) (lf 13624729795) (lf 13624729795)) (node (lf 17114587355) (lf 6272559592575707807752) (lf 17114587355) (lf 17114587355)) (node (lf 3178785) (lf 7453340377673756033056) (lf 3178785) (lf 3178785))) (node (node (lf 88859811084653856798556166) (lf 123155503644696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528713) (lf 9150449853951027707962) (lf 4899528713) (lf 4899528713)) (node (lf 128108608643239) (lf 8191291192222633558024) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227975) (lf 8781587019075087368230) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597579) (lf 3539285) (lf 882809992917844030) (lf 1597579)) (node (lf 10920940888539839889416) (lf 1116987273641295912) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 128106595131529) (lf 8634103149472806371386) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 6272586616372495335436) (lf 1908841) (lf 1908841))) (node (node (lf 253969) (lf 3506559) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 15301640232) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 139651399532616) (lf 16040730831) (lf 16040730831)) (node (lf 1144045712696983726) (lf 6272631656766815633428) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10805780617) (lf 954865381221548043) (lf 10805780617) (lf 10805780617)) (node (lf 35738356211759) (lf 126450682740788) (lf 35738356211759) (lf 35738356211759)) (node (lf 8120770585) (lf 128658162139236) (lf 8120770585) (lf 8120770585)) (node (lf 140204243271870) (lf 8560036932408750424090) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 123156108132504) (lf 1026904284635398168) (lf 123156108132504) (lf 123156108132504)) (node (lf 125907571876035) (lf 954873077803057206) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772459235) (lf 828750301493461000) (lf 15772459235) (lf 15772459235)) (node (lf 3309867) (lf 7453250307880231714852) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 1044949475108126800) (lf 10000343173)) (node (lf 129205167038635) (lf 123151745204264) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509478091) (lf 112163071557696) (lf 129206509478091) (lf 129206509478091)) (node (lf 136904835899593) (lf 7231862344203410636812) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1140957193) (lf 136348770959400) (lf 1140957193) (lf 1140957193)) (node (lf 12886352044) (lf 1144008871808237612) (lf 12886352044) (lf 12886352044)) (node (lf 12396644407632502259728) (lf 136353133035596) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 111830139851395718072385586) (lf 8191102047635353419796) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008776339) (lf 12886040640) (lf 102815008776339) (lf 102815008776339)) (node (lf 864796144299262110) (lf 12885426228) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14698504347) (lf 666609718919331852) (lf 14698504347) (lf 14698504347)) (node (lf 3383707) (lf 6125057710773940551712) (lf 3383707) (lf 3383707))) (node (node (lf 15235080355) (lf 10200989720) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 1144030862041055286) (lf 1630279) (lf 1630279)) (node (lf 59930162274341) (lf 7305658325498614562824) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522869) (lf 8560226089090658467876) (lf 3522869) (lf 3522869)))) (node (node (node (lf 40134926082057) (lf 3441003) (lf 8781695121958818873412) (lf 40134926082057)) (node (lf 11068262641749675245580) (lf 12885426216) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 59928551710733) (lf 126456722931776) (lf 59928551710733) (lf 59928551710733)) (node (lf 109412288167125515646877738) (lf 936849886958714892) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1269907) (lf 112155286732811) (lf 1269907) (lf 1269907)) (node (lf 1396149973036711974) (lf 105564659515436) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 14295916739) (lf 126458065109076) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 7674728321559367811092) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302559) (lf 1144030862913814612) (lf 1302559) (lf 1302559)) (node (lf 106115624272032) (lf 1008926169741606964) (lf 106115624272032) (lf 106115624272032)) (node (lf 69825498701855) (lf 6051162634893771505672) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326223) (lf 828759099197227040) (lf 3326223) (lf 3326223))) (node (node (lf 125905692565637) (lf 8412634115505134338072) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503777987) (lf 15435874358) (lf 15503777987) (lf 15503777987)) (node (lf 57731273482279) (lf 7453340364479616499720) (lf 57731273482279) (lf 57731273482279)) (node (lf 3408193) (lf 8560145025396877279270) (lf 3408193) (lf 3408193)))) (node (node (node (lf 614411) (lf 3473785) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 1053958868151468072) (lf 7449485359) (lf 7449485359)) (node (lf 13758931085) (lf 119860189937736) (lf 13758931085) (lf 13758931085)) (node (lf 69826438324327) (lf 7305604288900155785236) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 954846693886673028) (lf 116557561364534) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957909018) (lf 123156845821996) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827027) (lf 9371999951612480929882) (lf 1827027) (lf 1827027)) (node (lf 136905708339384) (lf 6272613645666841002010) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14966841503) (lf 15436177510) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 17046683700) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 7231790284410349322248) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 7674728328156437577760) (lf 3195173) (lf 3195173))) (node (node (lf 11678310562) (lf 9150611964845915668504) (lf 11678310562) (lf 11678310562)) (node (lf 44535120437257) (lf 8043699252721969889338) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805324288199) (lf 6051198665889813790732) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162443) (lf 7453340383171314171946) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 548869) (lf 3490125) (lf 8191264189316566958122) (lf 548869)) (node (lf 26940786663461) (lf 94561490010152) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436416009) (lf 8412670162993851039802) (lf 5436416009) (lf 5436416009)) (node (lf 127008828350631) (lf 7010429357724455305228) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 1035947767908483112) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 9150593976835685220424) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538449985582) (lf 6051252713483388846100) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1302681) (lf 125351036895243) (lf 1302681) (lf 1302681)) (node (lf 105015911211163) (lf 126455380754476) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023623) (lf 8634103170363527299168) (lf 2023623) (lf 2023623)) (node (lf 1007725) (lf 7453205266386399789082) (lf 1007725) (lf 1007725))) (node (node (lf 6509830169) (lf 1144042957541720170) (lf 6509830169) (lf 6509830169)) (node (lf 46734412161093) (lf 12482723894) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457250336) (lf 8559955857719852957704) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227943) (lf 7674755349754201849888) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3391835) (lf 909834889216999492) (lf 1089541)) (node (lf 58827831894059) (lf 112155286732840) (lf 58827831894059) (lf 58827831894059)) (node (lf 1044945627757707400) (lf 9371981919621785370682) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66527500754985) (lf 7453178237092054122508) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 385055) (lf 3489988619) (lf 385055) (lf 385055)) (node (lf 35737416572945) (lf 1117021358502264872) (lf 35737416572945) (lf 35737416572945)) (node (lf 16040714439) (lf 119860458373196) (lf 16040714439) (lf 16040714439)) (node (lf 958563) (lf 7453223277486374420500) (lf 958563) (lf 958563))) (node (node (lf 101715094446217) (lf 12482723851) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216705591) (lf 918836583665713204) (lf 69823216705591) (lf 69823216705591)) (node (lf 1794139) (lf 9372063007504822370404) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 936849887898239002) (lf 3187075) (lf 3187075))) (node (node (lf 2617548835) (lf 8412490000317058220056) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853765) (lf 1117002666804314166) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007331) (lf 8560009900915381501960) (lf 15504007331) (lf 15504007331)) (node (lf 3506477) (lf 7453277329477995986980) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221601413) (lf 3506533) (lf 7453376422963449479230) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 136347495350312) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314768067) (lf 8634058116775067467840) (lf 129207314768067) (lf 129207314768067)) (node (lf 136355080093896) (lf 828753600296828940) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 3288473609) (lf 900814488306286603) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 954857684640120876) (lf 3959873587) (lf 3959873587)) (node (lf 114912791199944) (lf 119860995244116) (lf 114912791199944) (lf 114912791199944)) (node (lf 1859763) (lf 8560081965106489327636) (lf 1859763) (lf 1859763))) (node (node (lf 981886983952621706) (lf 954875276826345483) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1581121) (lf 1008916274136809524) (lf 1581121) (lf 1581121)) (node (lf 999919527894007962) (lf 792723702625468452) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293449) (lf 7453223284083444187168) (lf 3293449) (lf 3293449))) (node (node (lf 29139809902627) (lf 8633913979596758794264) (lf 29139809902627) (lf 29139809902627)) (node (lf 12027628456416746422278) (lf 14630469686) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 107598678076773038304034852) (lf 828759097586614280) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522871) (lf 7674638259462424887334) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605869320014209030) (lf 3285391) (lf 8560226109981379395658) (lf 79791760605869320014209030)) (node (lf 95119232770189) (lf 1117002666804314152) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124496039062568972) (lf 8412634141893413404744) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130857656139946) (lf 8560181039900245147660) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1220629) (lf 125351036878859) (lf 1220629) (lf 1220629)) (node (lf 136902151184537) (lf 112161729380396) (lf 136902151184537) (lf 136902151184537)) (node (lf 14698569923) (lf 9372062998708729348180) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 8191264177221939052564) (lf 2040055) (lf 2040055))) (node (node (lf 6375596059) (lf 1144034160575987723) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 1026943867054456884) (lf 4765294659) (lf 4765294659)) (node (lf 12913288357932668928030) (lf 7453115184498247565320) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326235) (lf 882806692772347936) (lf 3326235) (lf 3326235))) (node (node (lf 1026915284114751620) (lf 116558433779736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899528773) (lf 16643981366) (lf 4899528773) (lf 4899528773)) (node (lf 61029808136231) (lf 7674728314962298044424) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178821) (lf 7674737338654227218470) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 1044936280431722544) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 900814488306286632) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147973) (lf 8265123232001670463546) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805189808295) (lf 7674512144379207122956) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 1026943867054456872) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 9150611991234194735176) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994831) (lf 7231844334202947633172) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 18143619751945) (lf 442379) (lf 18143619751945) (lf 18143619751945)) (node (lf 104466155389082) (lf 102258474139700) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510256153) (lf 126458870415456) (lf 6510256153) (lf 6510256153)) (node (lf 69826438225983) (lf 6493992588950267789338) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 35736342700049) (lf 17046683659) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042086981) (lf 954868679756480566) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101206689) (lf 6125012661583527231496) (lf 15101206689) (lf 15101206689)) (node (lf 3424553) (lf 8191291205416773091360) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630585349) (lf 3162463) (lf 909835988728627270) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 426024) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 50033081294923) (lf 139650460008506) (lf 50033081294923) (lf 50033081294923)) (node (lf 57731139051561) (lf 6125039685380314759180) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1302667) (lf 116553870016523) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681310224) (lf 94561624293420) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 44535523156041) (lf 9150593979034708475980) (lf 44535523156041) (lf 44535523156041)) (node (lf 974899) (lf 6494001592850987663380) (lf 974899) (lf 974899))) (node (node (lf 3959676955) (lf 954868679756480523) (lf 3959676955) (lf 3959676955)) (node (lf 106115691405487) (lf 1053944574500094004) (lf 106115691405487) (lf 106115691405487)) (node (lf 12765696389844703002698) (lf 139653412798566) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260675) (lf 8560172040397571784730) (lf 3260675) (lf 3260675))) (node (node (lf 6644097059) (lf 10200973336) (lf 6644097059) (lf 6644097059)) (node (lf 125908377182341) (lf 13690830902) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 7231862342004387381256) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 909828290805055524) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7231862348606289805445) (lf 3424615) (lf 8191264200311683235902) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 1053944574500093992) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058123378647646346) (lf 123158187999296) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61030211084331) (lf 7453250294686092181516) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 5436219409) (lf 11543085067) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 11543167020) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 9150593983432754987092) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 936849887495585812) (lf 958565) (lf 958565))) (node (node (lf 2214813709) (lf 1026932871938015243) (lf 2214813709) (lf 2214813709)) (node (lf 1441187619047604256) (lf 13690830900) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843413) (lf 882796794684669990) (lf 1843413) (lf 1843413)) (node (lf 3293453) (lf 7231871362397781671968) (lf 3293453) (lf 3293453))) (node (node (lf 55528357437477) (lf 9150449835259330035736) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736546106338197510) (lf 15033172022) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108474179749) (lf 855785093397463048) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506491) (lf 909828290939273254) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13422895236) (lf 3359091) (lf 13422895236) (lf 13422895236)) (node (lf 96768634470540) (lf 1026932871938015272) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912724082829) (lf 8265096218100487585864) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742821) (lf 8781695091172493295628) (lf 7315742821) (lf 7315742821))) (node (node (lf 5704458261) (lf 1138740) (lf 5704458261) (lf 5704458261)) (node (lf 16644513944) (lf 116559775957036) (lf 16644513944) (lf 16644513944)) (node (lf 46734814781461) (lf 125358956118106) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 8560226080294565445652) (lf 2039929) (lf 2039929))) (node (node (lf 12819112095) (lf 1117015862219309152) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 1117018059967332404) (lf 13624713411) (lf 13624713411)) (node (lf 17114603743) (lf 5903624711100845686792) (lf 17114603743) (lf 17114603743)) (node (lf 3473693) (lf 999900283084193824) (lf 3473693) (lf 3473693))) (node (node (lf 56627600613411) (lf 9150566928849641881624) (lf 56627600613411) (lf 56627600613411)) (node (lf 57729796874311) (lf 7822284280641524072506) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214782563847118569510) (lf 7674755336560062316552) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3342661) (lf 8781559997477323096102) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 7674737344151785357360) (lf 1597573)) (node (lf 57727112224777) (lf 1026915279751708712) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 9150566947541339553850) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076843046387410583718) (lf 5903651734897633214476) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 918828891447050372) (lf 3408255) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040452267) (lf 1144037459110920232) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 9150639012831959007304) (lf 14027448523) (lf 14027448523)) (node (lf 140203773452495) (lf 8191075026037589147668) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805780629) (lf 139647305891894) (lf 10805780629) (lf 10805780629)) (node (lf 35738356244535) (lf 116553870131252) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120967241) (lf 139653010145376) (lf 8120967241) (lf 8120967241)) (node (lf 140204310388927) (lf 828753601236353050) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 123708011454623) (lf 837753097467265048) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681115941660810297348) (lf 1116998268757737526) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181475939) (lf 6051252706886319079432) (lf 7181475939) (lf 7181475939)) (node (lf 3195179) (lf 828753601907441700) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3342687) (lf 936859785516154954) (lf 4630683653)) (node (lf 129204361732267) (lf 105557411676200) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291179273090748661770) (lf 9150485886046581620800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835916005) (lf 7305631306099873546252) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695903) (lf 327687) (lf 1695903) (lf 1695903)) (node (lf 11879694508) (lf 1008900880973856812) (lf 11879694508) (lf 11879694508)) (node (lf 101553310987325458780586000) (lf 126457528238156) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 7305658332095684329492) (lf 811091) (lf 811091))) (node (node (lf 6107389979) (lf 1008911878976176192) (lf 6107389979) (lf 6107389979)) (node (lf 140200686117023) (lf 918839882200645684) (lf 140200686117023) (lf 140200686117023)) (node (lf 14967070923) (lf 139654620758136) (lf 14967070923) (lf 14967070923)) (node (lf 3350935) (lf 8560199061995336056858) (lf 3350935) (lf 3350935))) (node (node (lf 15235063971) (lf 1008889885857595416) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 1035944469373550646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930430971973) (lf 828753600028393480) (lf 59930430971973) (lf 59930430971973)) (node (lf 3424565) (lf 7453367401470543560740) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3342697) (lf 8560181070686570725444) (lf 1122313)) (node (lf 59926672416805) (lf 1008911876090232872) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162635) (lf 125357211287616) (lf 59928820162635) (lf 59928820162635)) (node (lf 109412288176133265261609034) (lf 855785093665898508) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 10403094675) (lf 9328574516) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703188) (lf 8043618180232095678508) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6107586579) (lf 125358553464916) (lf 6107586579) (lf 6107586579)) (node (lf 8523817079) (lf 7453340371076686266388) (lf 8523817079) (lf 8523817079))) (node (node (lf 156132798840844) (lf 1026937269984591883) (lf 156132798840844) (lf 156132798840844)) (node (lf 106115691323553) (lf 14227767348) (lf 106115691323553) (lf 106115691323553)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 8560036935707285307424) (lf 3244303) (lf 3244303))) (node (node (lf 55528894275589) (lf 109961363914776) (lf 55528894275589) (lf 55528894275589)) (node (lf 127007486189767) (lf 15301640246) (lf 127007486189767) (lf 127007486189767)) (node (lf 125909249589412) (lf 936849886690279432) (lf 125909249589412) (lf 125909249589412)) (node (lf 3309887) (lf 1071957877524906022) (lf 3309887) (lf 3309887)))) (node (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 981901273039798312) (lf 3288719403) (lf 3288719403)) (node (lf 14027432133) (lf 9150539933640156676168) (lf 14027432133) (lf 14027432133)) (node (lf 7315693613) (lf 828747003763834900) (lf 7315693613) (lf 7315693613))) (node (node (lf 117108257235091) (lf 105562444922934) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576050203) (lf 119858310889516) (lf 34638576050203) (lf 34638576050203)) (node (lf 14295802005) (lf 126458467762266) (lf 14295802005) (lf 14295802005)) (node (lf 16712122600) (lf 8781695095570539806740) (lf 16712122600) (lf 16712122600))) (node (node (lf 14966579355) (lf 15301640203) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 15704342580) (lf 14161600707) (lf 14161600707)) (node (lf 17114587343) (lf 6493920521460625080328) (lf 17114587343) (lf 17114587343)) (node (lf 3211553) (lf 7674701306558673305632) (lf 3211553) (lf 3211553))) (node (node (lf 88859811120685952419553286) (lf 9150593950447406153752) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57729259986953) (lf 8265042167208377647162) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805726957799) (lf 8560226073697495678984) (lf 135805726957799) (lf 135805726957799)) (node (lf 3260743) (lf 8781695105466144456742) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335443) (lf 3178841) (lf 891817192172601406) (lf 1335443)) (node (lf 10920940892388331929608) (lf 1144008871808172072) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 128107132035209) (lf 125356808634426) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500755045) (lf 828747003226963980) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385041) (lf 3539327) (lf 385041) (lf 385041)) (node (lf 8781505959783715651750) (lf 1117018059967332392) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893198023) (lf 9372062992111659581512) (lf 13893198023) (lf 13893198023)) (node (lf 1076488969238724782) (lf 6493992585651732906004) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12416458905) (lf 981886979388424203) (lf 12416458905) (lf 12416458905)) (node (lf 35738356211743) (lf 442420) (lf 35738356211743) (lf 35738356211743)) (node (lf 1549291054011318296) (lf 9150639028225121796196) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 140204243140798) (lf 7453250302382673575962) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 123158188531870) (lf 1053925882802274328) (lf 123158188531870) (lf 123158188531870)) (node (lf 125907840311491) (lf 981894675969933366) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 7231844327605877866504) (lf 15369789635) (lf 15369789635)) (node (lf 3326251) (lf 8560054952304818077732) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074084997) (lf 3375461) (lf 1071971072872398928) (lf 11074084997)) (node (lf 129205167022243) (lf 125351036895272) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206375243971) (lf 9150503900445091135552) (lf 129206375243971) (lf 129206375243971)) (node (lf 1117020816129425608) (lf 7453223273088327909388) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2214731789) (lf 139646432772107) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 837764092583657516) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 139651667968076) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023651) (lf 8560036929110215540756) (lf 2023651) (lf 2023651))) (node (node (lf 120409073901723) (lf 1116998270033264704) (lf 120409073901723) (lf 120409073901723)) (node (lf 1144019871287689390) (lf 1116998268757737524) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 122610245066955) (lf 747674512212148236) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 6493992592248802672672) (lf 3178761) (lf 3178761))) (node (node (lf 12013887651) (lf 1143997876691976216) (lf 12013887651) (lf 12013887651)) (node (lf 43435608825923) (lf 1008926169741606966) (lf 43435608825923) (lf 43435608825923)) (node (lf 107598678076773038304280644) (lf 7453232278088559411208) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359031) (lf 828755801064947750) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79790579942186610048679940) (lf 3457387) (lf 8560199086184591867974) (lf 79790579942186610048679940)) (node (lf 11068532857727317475340) (lf 1116998268757737512) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388872717) (lf 128655746220096) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962059) (lf 1044936278015803404) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1466515) (lf 112159514787892) (lf 1466515) (lf 1466515)) (node (lf 11437512784544503578662) (lf 7527172396562072010796) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916691) (lf 128657088397396) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 8781532965983954173972) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214846491) (lf 1026940568519524363) (lf 2214846491) (lf 2214846491)) (node (lf 106115624206496) (lf 1026940568519524404) (lf 106115624206496) (lf 106115624206496)) (node (lf 69825364451407) (lf 6124949611188743929864) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195163) (lf 7453277327278972731424) (lf 3195163) (lf 3195163))) (node (node (lf 94569074278532) (lf 112160387203096) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503843527) (lf 1144040757645852726) (lf 15503843527) (lf 15503843527)) (node (lf 61029942616135) (lf 7674701293364533772296) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440961) (lf 7305793449980110340134) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1155211) (lf 3539321) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 14227767336) (lf 3154468903) (lf 3154468903)) (node (lf 936861435992506508) (lf 9150566955237920948296) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826438291535) (lf 7453178241490100633620) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 116558434312338) (lf 119852807667723) (lf 116558434312338) (lf 116558434312338)) (node (lf 11585104751532957843482) (lf 9150593961442522431532) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1728711) (lf 136354072559706) (lf 1728711) (lf 1728711)) (node (lf 1040507) (lf 828750302701420570) (lf 1040507) (lf 1040507))) (node (node (lf 1318945) (lf 1144040758518464614) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 1144050653250650164) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338129) (lf 7305577260705321746440) (lf 6510338129) (lf 6510338129)) (node (lf 3227941) (lf 8191237162221244547104) (lf 3227941) (lf 3227941))) (node (node (lf 126455515504802) (lf 9371972893730832941080) (lf 126455515504802) (lf 126455515504802)) (node (lf 7047028805) (lf 112162668904506) (lf 7047028805) (lf 7047028805)) (node (lf 135805324288167) (lf 6124985642184786214924) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195211) (lf 8781505956480817807402) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286731) (lf 3178833) (lf 8560199070791429079082) (lf 286731)) (node (lf 22542605918217) (lf 94561624227880) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 116560715481146) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805726941383) (lf 7231790286609372577804) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5167521805) (lf 3416479) (lf 5167521805) (lf 5167521805)) (node (lf 7449600047) (lf 1053962166686400552) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 9371954905720602493000) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538181550126) (lf 6125039689778361270292) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1302675) (lf 125353654517814) (lf 1302675) (lf 1302675)) (node (lf 102816351084699) (lf 128654404042796) (lf 102816351084699) (lf 102816351084699)) (node (lf 135254830104774) (lf 125359358771296) (lf 135254830104774) (lf 135254830104774)) (node (lf 958573) (lf 7674566195271317061658) (lf 958573) (lf 958573))) (node (node (lf 4362346513) (lf 16643981319) (lf 4362346513) (lf 4362346513)) (node (lf 55530505183301) (lf 1116994970222805046) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321425) (lf 8781316786604770230280) (lf 15101321425) (lf 15101321425)) (node (lf 3309863) (lf 8191264183819008819232) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3473755) (lf 936856486981271620) (lf 872488965)) (node (lf 58827831861283) (lf 116553870114856) (lf 58827831861283) (lf 58827831861283)) (node (lf 1044949476249747592) (lf 128655343566906) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 57731273269289) (lf 7674539165976971395084) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 647199) (lf 3624206347) (lf 647199) (lf 647199)) (node (lf 91880723694654925561987088) (lf 1144042956669141032) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16040845519) (lf 8412724216084984234060) (lf 16040845519) (lf 16040845519)) (node (lf 1007735) (lf 8191093040436098662420) (lf 1007735) (lf 1007735))) (node (node (lf 101715631349897) (lf 12483387450) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823216705567) (lf 954865381221548084) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232909905947) (lf 128658296356966) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195139) (lf 1044936278955327514) (lf 3195139) (lf 3195139))) (node (node (lf 2885984291) (lf 94568200896536) (lf 2885984291) (lf 2885984291)) (node (lf 125907571875973) (lf 1144024264971190326) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772442819) (lf 6125057697579801018376) (lf 15772442819) (lf 15772442819)) (node (lf 3522861) (lf 7674638258362913259556) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074183301) (lf 3539301) (lf 7674737351848366751806) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 139646432886824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8043708269824413548682) (lf 119859653066816) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355080077512) (lf 7453232280287582666764) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 5435957257) (lf 954857684640038923) (lf 5435957257) (lf 5435957257)) (node (lf 3691405347) (lf 981879282806997036) (lf 3691405347) (lf 3691405347)) (node (lf 123159329751244) (lf 8412724220483030745172) (lf 123159329751244) (lf 123159329751244)) (node (lf 1728691) (lf 855785094202769428) (lf 1728691) (lf 1728691))) (node (node (lf 981886983751221386) (lf 981896874993221643) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35738356162593) (lf 13422362676) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843419) (lf 101166076616740) (lf 1843419) (lf 1843419)) (node (lf 3326217) (lf 7674584212968361459744) (lf 3326217) (lf 3326217))) (node (node (lf 29140078338083) (lf 102264782405656) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217785703672605851654) (lf 1026943867054456886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474425541) (lf 7231916385199915925512) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359035) (lf 855785095410728998) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110511187370117) (lf 3309935) (lf 8781695125257353756746) (lf 110511187370117)) (node (lf 97318390243469) (lf 1144024264971190312) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531337228) (lf 8633995070778330677320) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 130857655943338) (lf 7674755338759085572108) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1677893651) (lf 128652189450292) (lf 1677893651) (lf 1677893651)) (node (lf 12886417560) (lf 9371864818334892130348) (lf 12886417560) (lf 12886417560)) (node (lf 14698569875) (lf 8634085152666482901082) (lf 14698569875) (lf 14698569875)) (node (lf 17114783975) (lf 8560199058696801173524) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375858207) (lf 1144034161448697946) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 15033172020) (lf 5033730115) (lf 5033730115)) (node (lf 12913288357382577569822) (lf 7674476113383164837896) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3375389) (lf 891813892027105312) (lf 3375389) (lf 3375389))) (node (node (lf 125355869642884) (lf 9150539907251877609496) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259987013) (lf 17046683702) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118798918) (lf 8560172030501967134728) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195205) (lf 7674755353052736733222) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3293521) (lf 7453340386469849055280) (lf 1138821)) (node (lf 57727112241161) (lf 954857684640038952) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 8412697184591615311930) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266394310) (lf 8191020978444014092300) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112711552835717) (lf 3539325) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040468655) (lf 1053965465221333032) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 9371972920119112007752) (lf 6375989319) (lf 6375989319)) (node (lf 131407411994799) (lf 7305631310497920057364) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214797333) (lf 1138742) (lf 2214797333) (lf 2214797333)) (node (lf 102816283967642) (lf 105557411676212) (lf 102816283967642) (lf 102816283967642)) (node (lf 8120868937) (lf 9150621011627589025888) (lf 8120868937) (lf 8120868937)) (node (lf 14093884496544902529118) (lf 7231862351899992031258) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 53330676293657) (lf 1144050654123114616) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042021381) (lf 1008911876090232886) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709957996704) (lf 6493947543058389352456) (lf 123709957996704) (lf 123709957996704)) (node (lf 3457321) (lf 8560226086891635212320) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483134469) (lf 3211615) (lf 936857586492899398) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 136347495333928) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50032947060803) (lf 9372062984415078187066) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500509225) (lf 828750301761896460) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1433739) (lf 125351036780555) (lf 1433739) (lf 1433739)) (node (lf 11215908654132547092496) (lf 864785690750517292) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750395977) (lf 125358016593996) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007715) (lf 828753600833699860) (lf 1007715) (lf 1007715))) (node (node (lf 6107160603) (lf 981890277923356683) (lf 6107160603) (lf 6107160603)) (node (lf 106115691405471) (lf 12482723892) (lf 106115691405471) (lf 106115691405471)) (node (lf 12765696389844703002650) (lf 136355146301546) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293443) (lf 7453376403172240179226) (lf 3293443) (lf 3293443))) (node (node (lf 11208532131) (lf 1116976278525083672) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167502018) (lf 1117004865827602486) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731139264549) (lf 7305649318299359805448) (lf 57731139264549) (lf 57731139264549)) (node (lf 3309873) (lf 1044936279626416164) (lf 3309873) (lf 3309873)))) (node (node (node (lf 73735) (lf 3457383) (lf 8781560010671462629438) (lf 73735)) (node (lf 24741897609229) (lf 12482723880) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478159274122) (lf 9150593972437638709312) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 59930565173323) (lf 8560054939110678544396) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1204243) (lf 11543863340) (lf 1204243) (lf 1204243)) (node (lf 102266595197074) (lf 1116987273641377836) (lf 102266595197074) (lf 102266595197074)) (node (lf 6107603027) (lf 9371954912317672259668) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 999900282278887444) (lf 958549) (lf 958549))) (node (node (lf 1812111373) (lf 13690830859) (lf 1812111373) (lf 1812111373)) (node (lf 175926222913568) (lf 981901273039798324) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843405) (lf 101166881923120) (lf 1843405) (lf 1843405)) (node (lf 3326221) (lf 7453232291282698944544) (lf 3326221) (lf 3326221))) (node (node (lf 55528894308389) (lf 9371810764144247308312) (lf 55528894308389) (lf 55528894308389)) (node (lf 113812943986883) (lf 1117015860944044086) (lf 113812943986883) (lf 113812943986883)) (node (lf 127558718603460) (lf 882806691161735176) (lf 127558718603460) (lf 127558718603460)) (node (lf 3522875) (lf 936849888703545382) (lf 3522875) (lf 3522875)))) (node (node (node (lf 109961364447364) (lf 3391859) (lf 109961364447364) (lf 109961364447364)) (node (lf 95119165653132) (lf 13690830888) (lf 95119165653132) (lf 95119165653132)) (node (lf 13758980293) (lf 8412670170690432434248) (lf 13758980293) (lf 13758980293)) (node (lf 7315742797) (lf 5903651739295679725588) (lf 7315742797) (lf 7315742797))) (node (node (lf 3556941829) (lf 136348770959412) (lf 3556941829) (lf 3556941829)) (node (lf 136352328261784) (lf 9150539918246993887276) (lf 136352328261784) (lf 136352328261784)) (node (lf 5704818709) (lf 9150612001129799385178) (lf 5704818709) (lf 5704818709)) (node (lf 8121147497) (lf 8781587009179482718228) (lf 8121147497) (lf 8121147497))) (node (node (lf 14966595743) (lf 1144037459110920203) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 1144039658134208564) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862863) (lf 6051198663690790535176) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490077) (lf 1044936279357980704) (lf 3490077) (lf 3490077))) (node (node (lf 56628540153895) (lf 8412724187497681911832) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453641) (lf 8412580091001303466042) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777123) (lf 8191264170624869285896) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162439) (lf 8191291208715307974694) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204363) (lf 3424597) (lf 8191291214212866113584) (lf 1204363)) (node (lf 57727649128457) (lf 1053936877918584872) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035269) (lf 9371927876426256826426) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 6051225687487578062860) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112161729912970) (lf 3441023) (lf 112161729912970) (lf 112161729912970)) (node (lf 12819226791) (lf 1035953265466703912) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 9371999941716876279880) (lf 14027448519) (lf 14027448519)) (node (lf 140203773452463) (lf 8781370836397368541204) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268876937) (lf 918836583665713163) (lf 10268876937) (lf 10268876937)) (node (lf 35738356244511) (lf 123151745204276) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510157849) (lf 9372063005305799114848) (lf 6510157849) (lf 6510157849)) (node (lf 140203773386943) (lf 7231871359099246788634) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123708011454617) (lf 864774695634141208) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926681115943860034904068) (lf 1144019866924613686) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181492323) (lf 6125039683181291503624) (lf 7181492323) (lf 7181492323)) (node (lf 3244331) (lf 7305658340891777351716) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 1044946176573243466) (lf 4630814725)) (node (lf 102815948431523) (lf 112155286749224) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385855918090) (lf 9371846814931498893376) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 128108608659657) (lf 7453205258689818394636) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695919) (lf 327691) (lf 1695919) (lf 1695919)) (node (lf 105564995961004) (lf 11543150636) (lf 105564995961004) (lf 105564995961004)) (node (lf 12396576851988690042896) (lf 128656551526476) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811059) (lf 7453232284685629177876) (lf 811059) (lf 811059))) (node (node (lf 50031738740763) (lf 1035933476740448320) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200551866543) (lf 981890277923356724) (lf 140200551866543) (lf 140200551866543)) (node (lf 14967070875) (lf 101164197568520) (lf 14967070875) (lf 14967070875)) (node (lf 3449251) (lf 8191291202118238208026) (lf 3449251) (lf 3449251))) (node (node (lf 11476983971) (lf 1026904284635512856) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 14227767350) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930430971941) (lf 7010510420318724866056) (lf 59930430971941) (lf 59930430971941)) (node (lf 3473717) (lf 7453376408669798318116) (lf 3473717) (lf 3473717)))) (node (node (node (lf 22541129293829) (lf 3359083) (lf 8191291225207982391364) (lf 22541129293829)) (node (lf 59926672416781) (lf 1026926274868150312) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921869) (lf 9150611986836148224064) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133265261609002) (lf 882806691430170636) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 12013707411) (lf 102258474123275) (lf 12013707411) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 8412580083304722071596) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12470404363979179180050) (lf 9150611997831264501844) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 8121147495) (lf 7305793440084505690132) (lf 8121147495) (lf 8121147495))) (node (node (lf 156132396138508) (lf 14227767307) (lf 156132396138508) (lf 156132396138508)) (node (lf 106115288670369) (lf 1117009263874179124) (lf 106115288670369) (lf 106115288670369)) (node (lf 69825498701915) (lf 5682227753418909384712) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260687) (lf 8781397864592202580000) (lf 3260687) (lf 3260687))) (node (node (lf 88255274378863047984037892) (lf 9150485864056349065240) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503794375) (lf 1117018059967332406) (lf 15503794375) (lf 15503794375)) (node (lf 127558718357668) (lf 1044936277747367944) (lf 127558718357668) (lf 127558718357668)) (node (lf 3350935) (lf 7453340380972290916390) (lf 3350935) (lf 3350935)))) (node (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 1008922871206674472) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 9371900862525073948744) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 7010456383720266088468) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108257235077) (lf 112155286749195) (lf 117108257235077) (lf 117108257235077)) (node (lf 32439015923739) (lf 8412724198492798189612) (lf 32439015923739) (lf 32439015923739)) (node (lf 117112082825364) (lf 128657491050586) (lf 117112082825364) (lf 117112082825364)) (node (lf 136905708339384) (lf 6051252716781923729434) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1564831) (lf 15301959780) (lf 1564831) (lf 1564831)) (node (lf 15235342531) (lf 1144042956669141044) (lf 15235342531) (lf 15235342531)) (node (lf 17114587295) (lf 828743704423596040) (lf 17114587295) (lf 17114587295)) (node (lf 3244321) (lf 8191210140623480274976) (lf 3244321) (lf 3244321))) (node (node (lf 88859811120685952352403462) (lf 8486529178191163850776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416069) (lf 109963645616186) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777095) (lf 5682263784414951669772) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293511) (lf 8560081977201117233194) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597587) (lf 3227993) (lf 909831590682116158) (lf 1597587)) (node (lf 10920940892388331913224) (lf 3624304680) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1044949476249747652) (lf 9150611983537613340730) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 57731273498697) (lf 7010456379322219577356) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647185) (lf 102263909990407) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 1144039658134208552) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 8412670172889455689804) (lf 14966972619) (lf 14966972619)) (node (lf 1144045712696787118) (lf 828752501322055700) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 12416393353) (lf 981886982677020730) (lf 12416393353) (lf 12416393353)) (node (lf 69823350956087) (lf 136347495350324) (lf 69823350956087) (lf 69823350956087)) (node (lf 1549304248150851608) (lf 9371999957110039068772) (lf 1549304248150851608) (lf 1549304248150851608)) (node (lf 140203706269886) (lf 7453277323980437848090) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1008911880453079192) (lf 10200875032) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125908377182403) (lf 1008916274136809526) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 7305631303900850290696) (lf 15369789603) (lf 15369789603)) (node (lf 3375405) (lf 828759099465662500) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221568645) (lf 3391845) (lf 1044957171689521246) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 126450682740776) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129207314784459) (lf 8634031095177303195712) (lf 129207314784459) (lf 129207314784459)) (node (lf 136355080093924) (lf 7674584201973245181964) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3288473613) (lf 94561490010123) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 864785690750533676) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573321) (lf 9372062994310682837068) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023635) (lf 8781397857995132813332) (lf 2023635) (lf 2023635))) (node (node (lf 120409073868947) (lf 1144019866924613643) (lf 120409073868947) (lf 120409073868947)) (node (lf 1144019871287689374) (lf 1144019866924613684) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 122610245066907) (lf 792710508485935116) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 828752502127362080) (lf 3211529) (lf 3211529))) (node (node (lf 15235113123) (lf 7084387477402337886232) (lf 15235113123) (lf 15235113123)) (node (lf 56629748359235) (lf 1026940568519524406) (lf 56629748359235) (lf 56629748359235)) (node (lf 107598678076773038304280612) (lf 7674593206973476683784) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408183) (lf 7453250308979743342630) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760533807327459983364) (lf 3162479) (lf 8781560015069509140550) (lf 79791760533807327459983364)) (node (lf 11068532859376786243596) (lf 1144019866924613672) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 59928820162573) (lf 136352327729216) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407411962027) (lf 7453340366678639755276) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1728659) (lf 116553870114827) (lf 1728659) (lf 1728659)) (node (lf 1396180759832092722) (lf 8633977040986658373676) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1794259) (lf 9150639019429028773972) (lf 1794259) (lf 1794259)) (node (lf 7986798647) (lf 7453376399873705295892) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228128799) (lf 14630469643) (lf 4228128799) (lf 4228128799)) (node (lf 869299194036617376) (lf 1053962166686400564) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 69825364451359) (lf 6493884492663606050824) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244315) (lf 7674638256163890004000) (lf 3244315) (lf 3244315))) (node (node (lf 125355869642914) (lf 9150503878454858579992) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035941177416278210) (lf 15704342582) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 61029942616103) (lf 8560145008904202862600) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506497) (lf 7453367402570055188518) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1269899) (lf 3187075) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 1117009263874179112) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 8412724213885960978504) (lf 1695823) (lf 1695823)) (node (lf 69826438291503) (lf 7674539170375017906196) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 116558232961156) (lf 119856096297014) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104749883086422042) (lf 125355869110316) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16577716423) (lf 139652607492186) (lf 16577716423) (lf 16577716423)) (node (lf 1007723) (lf 7010483408616565243930) (lf 1007723) (lf 1007723))) (node (node (lf 4362346527) (lf 15704342535) (lf 4362346527) (lf 4362346527)) (node (lf 1613893) (lf 900822184887795766) (lf 1613893) (lf 1613893)) (node (lf 6510338081) (lf 7453151213295266594824) (lf 6510338081) (lf 6510338081)) (node (lf 3309861) (lf 7453376406470775062560) (lf 3309861) (lf 3309861))) (node (node (lf 15436406946) (lf 126454038577176) (lf 15436406946) (lf 15436406946)) (node (lf 4899512329) (lf 9150503897146556252218) (lf 4899512329) (lf 4899512329)) (node (lf 128108608413863) (lf 6272559594774731063308) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244363) (lf 7453367404769078444074) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p38738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aa2b3c70d0acd485e12482b4a42b034c07f521381660ad2908c6530871483e05981faa41b1604850520ba33e202a904c21707ea1cae027872aa40f1d44055520584920aa20f3c1e703e5480e059869e90df221c43786baa4030c6451951ff809e081c015805ca3fb0d1c15651fb8b0212ea8b9c345057107d68b981f48fa721943e951f981660ae28fbc35704ce0aea8fac3650906455e00680ab22ae1c9a8f9c8330f354576040915c8fd321c43f451f1836209b28f7c0d323551fe63eb87f88e931d2405551ed808609948f5c1b103b947a63a980aaa14302ac25d90a10ea1479e8cf874a84530bd411451e580f208a2892c6cb2249478e1468268a3c30a8c1a7511ba2361e328efc35723a9477618c8348a3b722543e4c8870f9147664328798a3af20443eb874ea3ab0a2c15c518f80fa099c8c751d390ee1f72398c731102147463cd800d239f20cc39751cd84ce0ad28e5c28b03f5472637891c78e1221d44438884a38b1edc3c7c86b0f1d470e091835ca383046408a835aa37f0a2c89e51258daa1bc2412c88710491f1e89287c690ef21e443b51bd8eb202aa40ac8871029435e36882c105a91e4e3c990d7054d44ae1a4912b0f8d46ee16082d2a3730b1419282faa36f126c34f48919126224489951b58d960b0417d87c7112621cc37851b3823601a28d8c49b017146be2538578a35b05cc1a15141815a45028cec6d1233946ae0bb8108a353049c1a98198a33b0b048ce51a78456469605591570f29468e43f8792a34321c43c2519f90e21d028c9c0510416464a8cec2d3222e0bea8cdc8930f8d466605a8342a32f1b4416991310de146563ca9179055101ae01d806aa32700a402e5087a28a0aa239dc6bb0e12421c43647138e761c4a8c8c6cb0e7644ca8a7c6bb229e20f28c7c0430121463603c8051035245fc1158783231722043ca5173a2e61e128c4c05122fd1d263a8887f0e9145c605f825305511e0603e803901211cd63fc873181561cd43ad47258f021e1c39287310e7a1fdc8b851878eaa02aa395c0ab0ea21d54392872b0e7a1fcc8b8d17100c146161b280ab078e1d548c1c8710fe546063c388330fed45fe0d481f2a2fb17941b483cca2f705b41a150af807a42ba8bcc8810f5545de01d8068a2eb020c24a80b8a2e721c43aa47af8e621eba8b8c005078d45be02181dca2db01f48a0516b839e2ada8b4c10b00d1459e02e91438156450c39e5165852e07ea8b1c8650ec145468a88780a2c318dc0f1515f90fe1e023aec8810eb945760d882468fdf21fc3f7515b81561d5439587f307894566055875d22af22043a9414580fe05128aac343051a0d828a9c0d30211454643f873ca29f224c43650c38106430a8a6c7310f0d452e01c8068a293225442cc88710b1079e3c380ab0e621d620efc1df0026079a8a3c1a903e1451605587a9228721fc3a851418082024289fc297227b06bc0fd513b851a429284ac0150042077283cc03f2129220e388873b91221cec3e2c8830e11052603f8148867f1b5483c433d867e02cc19e47398e721f1288bd1170f8d44e60dc81bb0d9144de31c86f4a26b04d40a951338daa4472898c8750f67221c3d9473790ee1cdc3ee8348a25f0a7c1a448378e12161441b8884a25b4314011512b8e761f62894c6dd0e25449e0c7834aa24b1cec3ec834aa2470d2c16f91218fb21ef644987bc906f221c41b511f83160d2a88ec6fd0e251ed63da834b22371cdc3ee51199122445e44987b0a22b0b54863c709218e1ed2889c2bf03de0b72888c76b102f21e440b48239046224c3b3510f8dc21c6a886c04703c1442e414883b0f9944264498822a20f1cdc3e082dea20b0c2c18682cb0481440e3b5910190f21ed287fc01d003e16aa87ec1bf052a090287dc293047d43e61488240a1ef0e4400687e510fe1c8a87ac6dd063e0b72879c011003e0ec2878c1b303620c3a877c30b061e02040d88293048143b6198830aa1d7035c07c509d86e64272874c083093a0dcc22750e7822a439606980f8a1c717c436450e1995e32ec30e8cb4a1bf308c3128a4ea1bb434c6fa83f11bd1436e07c801d03c54366154878121af21fc3d446fb8dca1bea86ac0b50335434e20183eb1bd5434637583de80d7048403550cf87be17ee2f885fb0d9143360588022a1971b342e290c98e122104863c879111143160d981b50d91430e24f844ea1831b9437a50bf82d6046c0cc50bd894e02e285dc6e30df542e624084b8a16f155c2c250b582d6046c0cd50b3824e01a2416c87f105942c608a80d301f542be20e806ca15b1b8437c50ab857242a6059819ca14f106c03650a586ae0ae2851c4b50fde428643f8806a13f0a3c350509d81061274223509b82de16240cd508f81060db48475099892e102c84bc36b07bd423624b908ca12b10640365093892e104c1ef5091883201aa847c469092a111a846c4130991422e3848349110a221c3ed50898e0210c4337852d0e12208c843c893110542160db823e8cb31c0433784310cb1420e36586f10b7e21d441fc887107d420638487a310d6222a83fc701086214ca83ec4bf017141ee36586d50dfa185430c861b0cf241e6378871110e641de4498890a0eb038c0a15073853207ea26ec4db09ba008a838c671154541be38182c5062a0be2101c1b70522080a836c1ef0431) (ReplayFast.packedGroup 6 0x43e23cac08121f51e4e02390ea8f0b012c85344478106111a04ac07d012911260418448889b020c22642478102091a11fc081047d0906040824084870204121475781024212122c0810489024e03e8092812301f4048409780fa025a3a9c07f20e9050e03f8142828301fc0a0414780fe051a073c11923dd02ae0738fd71e561d5c7b980ab029a397a055d00f0eae3dcc795815d1ff601dc3c28ddb02963b540558119203d1d063c9822a8157034c064810902f241348a0820b035209dc028822b231a1e5c3ca85d910e222043a087530156493c247904b208a426492f90428f0b452c08f901e8eaf3cac9498ed50eae053c72f4757a52a047480f474d807246ca073d2750eae039c78f8e512516402c94784ad82d6047408440e784f2039c2568f191b26389478e8f05041601d412681a9045645e493744ad8f0a12b4726814d1eb112b6028816300ee09e417a81a925423fa493d823102121e5c3ca879b016a21c444088330e821d4c3d5874d22fe031410580ab24d6082c062805100ee4a5c94c8027049a0534030922507c2114425684c51f094a660898e36a52f014402e802501f149ae7488e0b049a49ba8bfcda1228f05346b24785a4d63d3a073c0e71e3a3934949814f1d81039e949816b04f201e48bf8e7d1e32364c712802900a206a4062820b049a08ac3cb879510e222043a087850f564a6c8a382a70216039c18e8109003e4a628bfc079252605ac13c82f5252e06a4118879710e245fc084810b023a4a728bfc27900f20bd40d482310f2a22043a9879710e21e143a0872900a2058c00f80cf254a031410580ab22fe11fc2ec92a7029e00a4006806107860f841ef8e62a54f176423f8e0b004e003403083c307c20f7c76f52a59afe053c6b252979c8e053c75b529382d604548a947578eae3c7c80587d11eba052c76181190296476476147d182d604749494757a4ea1f4478e8fbf1b8601dc0b1805104164a5c7ac814b1d821d5c08c8ff8a00b169c011475781a604240898179200a02d41a380c50eae4a7e2bf81908eaf031413c87770ef221c443287410eae019402e924f07c200b48018fff08ee131294bd295023a3fe28c9c7b70f4721ac3d147d1a4ea4a5c3e8929f1fd2364c78291931cfa04647914fe9835201e413c82f5254208c43ca88810f563fa408c8f691ba6497406191fc9fd309e47f4529f9e323d3c0a58eb702323f323e8c7d1253e364c782919323b239f28c9c20b018a09e408691930e8221c43d691fca53f4a848ec929ea28309248a051d981a64762951c07d01f6154404952a184f201e40d482f504621e5444087530f2e21c43c287410e52058c02880d102963684062820b005202ac8bf800d00c211fc2ec8363077e0f841ef8f7ea53f09e403c81a905ea08c43ca88810f563fa66bf8e91018a082c8fe47d180f209e46de8f191e9e03140b182f5068e052c75b80d3021205e47f487d111021e5411647d1809e1d4c3ba87d101560ca42ac811303214a5e03c827924ea4a5c0d492950216047408a929d10e21e5c11882f51e454a763a08dd31d964a6e0629192a53306a402880790f2e1e5443888810e521d043c28753001a01848bf80ab077e0f842ec847f07be3cba94bd295023a3f3294ac16b25270424948c011251301f4049854f033549d693a8f1f25123944945928d251f05347ae528d82d6046c084528b81a6053c7615289a4ce402a93ad26524ea3c749208f59250e05347265287a4ce3fe293ac27900f206a4920927524fa3894782824d04561e5444087ab24de08147918f11250b047c91f527da4fa4a0e72c9281829a3da293fc24d1cb149f608f917724f149ee0699279a4f205340a58e0aa4f338dc0a78e90a4df09e49375275a4ea49de9338f22a4eb499c8e792739ed249c60a58ecaa4df03241a382a6a48305ac08d9240a4db08ac3ca88810f560a9c1a28198a4d309341258e3ca4cb3c649328f4f24d249ae0a68e46a4d33f34933c039249545e68bc8794a4cb05ac08d8109002e00440698eb724ca053c7235265a16a153c049526385ce3da2930c03922d145be12487808ec301dc3b0422d80f208c411681a3034e09248b78f98a4bf00b41ff8060a3b3010407c4761827208c48ec87608fab20cc3ea525da016082c6e948018fae200291fc03d00d1473e01d923e8f0f00348e78786a4b7007c1db5259835e41ca92bc28b056949560b580b8a4a702ac3ab8865106215828d2d1a50461424601f9090a4a300f40365203816a480a927c0cd090a02aa859c039216549363ab80aaa497047c0345249807a42ca923c41500d9491624b80b8a487126405c47498e920232920c109002246ca91fc11700d11fce14782b88eab02ac3aa88710fe6486a91ec7ef0e7948ee027807b0e6a487a91cc451098907d60fa80aaa46f09f48a352358fe21ff644087fca467020414480b88897020c2254751809e02ac3a8887f0e7a018400181e6a4630a341a1444f8106113a917caa1154619ec555522d851602e2915c3fb096948a605b82b4a2fb02ac3aa88710fe645f2913d17306514896013808c8eb302ac3ac883310ce1a1a911d19f0f2d482606284892411487e240804f06d2487a910c04f243f0fbc1e35219a43202aa90ec807096d486e02783ef079548663aa919f00c14746027802b034e4744118475b8eb6)) (q (ReplayFast.packedGroup 6 0x2ac1538205041608343a091811b423d147b48f89007a49e40929206a303082c8c090f924ba0d4c09182e6a3034604952ce5924db053c7655181a01e4a923a0c20b255a1d043a6925c934f048c0cc4741a352049c102820b230236c2153d17f0352269c06282a70e8249b471b527f8222382a936c24d2329488e0d491a3237308c4179833a8e830a9c4d380c522fe06a413a80ab0e82488c08581231cb2093401391b8a44706a40b6922324fd1d0615389a722fe49b4085811d0e813b7e0d4827510e208ac2ec8797233e3b7a936d17f0352269c055816d24460a9c93f5223818a09d403c824d24d91d060d482751cb23b2c126929b244608aa153c2a71ed20a9c05589a70e8204440738e90a4c70bdc39d4741854e02ac3a080e71ed11d0615389a722de3d14021917f035209d49598e90854f269c062917f035201e4055816d054e042c93192b522da09240cc83450e814ad60888ecaa51343140f25263821646a276cc4a5212d0a9e0b680c5035209d49318ed9251245b412482a704560d143cb919f00ca4aa6954840520694a269318ed92512010c0d482751d964ace959929a9db34a2402180c5035209d409192b50f0645348c5874504564a6c0328ed90492101404a84771dc54ad60d482752312176476f92b38e7a468c947d2ab04553b7e062929b00ca3b6420283f31dc6426476f5289a2de04747d6526382da4a249314ed9818a4a6c02e802d1db14a260219288a4c746a47d6916f818a09d412591baa2831aec3d849a7a2fe06a403c80ab134e042c8a0916f1c6e093405f8741068a498a8b7c10b22de02fc93fd1a91cb145be08581a900f249fc6b2824d22dd49fe085923f251d45064d3914124c23682934c29b0e31450605589a724c2374c0b6810b06a645028b7c741068a0b9c6e949a7a2de02fc93f8e371aca269c9248e58934f02fc13592691cb2049c4d3527fa4fe4ab69568da0a5630a6c24d92af82ee02e2956d2671ed149fe055874d24fd4aae1248090a55316340ce52a7823a16340cf527fa36a374a91dc6e90e3145be8bf81a900f202ac8b7927f1c6e36841268741068a49e491d9262a4ff49fc950d293254949fe947811b249205b40d4807903320d1493f8740a53b0a6c94cc4a501714a3e0d49269232948ee0928f68a2df45fc0d4923b1b4245bc8ca528b83ba49d60da8668a4d7104c928523ba2fe1d3491d525f900e12d291dd23b0492092c6d880430121493e38b829b068148ee0d4919584ea465291bd0c90b8548ae14d80b8a44b44242965221880a3f9a908c043241311e4049520791021e4c07c85c901b21b2437982eca3fb0494034517fa2fe3d3c05591fd1f990a9e13a8079054e1d043d68003233e01728fec14b01ce3ada8fdc477012947468f9822aa377069c01591b98456488c02e51b5823a46a61a982e6a33b09d40d39195a32a08aa8c8c7090fc20d2a8c6c37106de1b228c0c353008605b4049854f033945fe7e680ab22f304741a9816d2283067c8d580dd061e44de19d833d053644a6374856d0e3143f616e90fb8f7a1ec287cc12122ed43ae2c684c8a1bb46041e3474184ea1d023a4c0750e91079e02881e683eb01440fa47138dfa1c4a86dc6d92369434e03c91d0a10b01ec9045075891248ea392c0530e4908a603c82289127031c915488f890a47ea446c27923f9222e03d92108acf124c2b348898dfa464219fc6fd067d221e30d90dc9103011c86d487f8906488243cc075244921c613e918c90db1c0c8ce486b8e0646e2434c04703b9219e37e912890cb10148694061809e018202ec04f00b9018e027806280bf013c02f4065809e019232dc6ff0cb5195e37f86568cab1bfc32a45318e0214c2296c7010a59170636685c08b871b342e141f180a207c2046c075011908be03c822e845701e4115413980ee04e21e4c05307910f1e02983c6886b01ec21a43c580a60f121e6c05307990f2e02983ca83ef01440fb41f380a207ca219c07b086510de03d843685af1b4416b42d58da20b5216cc6d105b113c636784f085a71b44169423180f208c221cc07b08711bc636586f08e1f1bf438742f98e060be2299c7010a6514be380852e85ff1c0c17f42fd8e060bf217dc70305f51c4637e87108b8b1b342e245bd8d9a16f22dfc6cd0b7d213643c884c8f8321e43e0478d90f21e32420c8791081217e443886c8f43221c3d04769910e1da2394c8710e51207e438881e8efb21c43be483b90fe481a391c87f0e451fee43f885e8fc721fc3fd47e18fc61f823e7c7e30f9d1eee3f187ba8f4f1f8c3d347918fc61e423b8c7e30ee120e641d8838905320ec414481990762062402c83b10091dbe41d876e90bb21ac42e484f90d6213a401c86b1005210e43588428d77224c35d48579126215a424c89310911f5e3eb886890ab1f5c42a48358fae20d2408c7d710211fb63eb87ec906720cc43348539066214a3bfc8330efd135e43284d690632194418482190ca20823bcc8650ef11c9e44087268fcf22043f3477b91021dea384c88f0e112216446870890db2214384481391161c22399c8890e111aee43686ba89af204c26b400d8e660032397c72f00191cb6396800c8e531ca400647278e4e0032391c7230019412e0289236a0871b448dd500f82da46a27fdc6e3226d3fa637286f88f57020487e479b8102) (q (ReplayFast.packedGroup 6 0x1e063c0822d2502403e08f91ab002201a27ebc59b0b9d1e067eb878124f93f9e0bb828d06a20cea3c0c177051a09f40d4805124ce3da40ae87809faf1d348078e589f7f09f40d4807900a246f48f991b88f0301e403e87810172092423f91a6914302ac4508d931f7e3c1493b8e2502a2473c73e4fbfa17e0d5c79148a1815622847348f19810a053493c91cf1b413ade14782b49cd302140a792a1138b42fc1ab92931d952286055813104fa06a403c8051138a22848698e691bb635946d082f500fa052c1188d7f231601048f4809308fe02e40bc8def090a11e46f64e69a4fa434c13e81a900f201443c0824904560c348c591e9057206a413e8781049208ac3cc87d321a60d148a58e691ee6052c76a8125203d39a623f827d05ea0ca438590bd0cce309a450c9c5026209f40d4807900a222846ed8d6505ea058c03e8231231647a423f9254914304c413e81a900f201443a68e5f05ea058c118918b23d211fc0b5811b01720c3445049c5826202ac1478eb71cd2376c6d082f5029635fc1868667138a04646e94e69a1a60a3c13e81a900f2014478c8fbf1cbe39a493c82f5007608c48c591e90922398c08b841300dd3efe869828f00f21e047eb8249211a08ac1868667231647a461382f5209e12448224f19851e09f40d480511f7e3c647334fbfa1a60a3c13e81a900f201443c0824904560c34333918b23d23f9c7df50d382c605747b94fe7890e413c17a8c269f7f3e140a591cf1dc53ade055828f016609f40d4807900a23efc0ce8eb70b1642fc6ed8df11bde0bd40b1849323493f5e01c806d0982024a75bc0b3033a02ac14780791fae3c647ef8ddb1d6e37c27efc0390a9e024a7ebd0bf1bd93efe15883571cb21e046e94f1980f2397c7348eb785ea058c24391a49c8f0a048c341319e3204c472380ab029a053c7a78eb71f9a3e661ab8123033202cc85243bd8b160672116c28d06aa0ae2098c0ab1f9a4ae40558f19045a3d3c0a58eb700820244124809324ca36f4061815d0262463c7cc82151fd63f340158fbf034e013c03b8fd7061a09fc17a82290f2e462c8cf91e900be0ef406781190aa203ea1dec3e108fe3efc8698363077a3f8c1ef85f70cce04644e2422da4ca36f40558fcd1f7e3c641ab877b1fce031c116913b1fad08b68c78f99034e09fc17a82310f2e467c116477b8b1a42aa116d18f1f3200ac02f90eb244104c605592651b7a3c647df822d02623d3a117c17b067504c6061804f00ee052c8c78eb71f3201040d3802b0122024c02e82490e7a1cfc8d1877b045e075c09a81310e4615442a5847b14ea0e0c7ef422d9f9a02ac78c8fbf24ca08b48bc8fd6845b36f48c78f99005609fc17a822d0f2e467c02e8063018e3f9c7e690eb87c20d5c15c80b721d54ae61a892b7851a0ae2947c32f017149a633481b50b36078a92ec28d23eb05ec921517f82f61e1285ec6a10d3e402e2d08668821b160c25a40ab815604348054f5d8bb20f7a086c0ab021a3fe238bc4a70e2d3c7e00583c49d8709dc2ef86828f0b0a6c85e47418b3619a2086c0ab1e4604340a68740821b02ac79180ab1cb21d048bf80ab021a374c938820b0352010492e410d8f0a3b0c08647178e2e4ab2086c03922fe02ac934810d041a00d40369037083640923c2cec300721d040ae80c922fe06a403c827700a202ac934810d040a0834068806d1f5a40dc20e8785082a40d481291f520593b0e08b914a821b3b2c055c0ab021a3d7478f8e51029e3b0a8cac5c90d913d7608680ab1eba46547128151251d47f601d91fca5570b0417c529b8bb21902945c10f1d8148ae2a883b2a32b05f407392789ebb45fc08680ab1eba3c747128f050352093405f900f1b26082c8ca4f5d81561d048da8f589dbf0444760410d8156043478f91791dbe3d72908c02103c53e2616987b30fb60d22761c0e71d853b7e073814b1d8536c686281e2854f125c261410d8156043415380e71d810a9e78e917902963d62086d26722fe04341538205041648446d842a7a2fe499c05582a725360a9c8bf80ab1f12039c08992b900863b7c124928b15450a9e15392b6a3031c5c350516f80420eca772c83b0eb61cf43fc92ba821b45fc0d4805104ea499c055810d040a082c6d88d931bda010c3a0815d019a48aa086cee522fe06a493382a7019246046c9810d1cfa01048b751819dca0a9c085917f1f12460402080432571460606481a922df4aac8ca42a7821645fc93382a71b263c148b781231e223b7c02192aa9dcb45fc0d4805104ea01e4933807d01563b94102820b1b62364c6f680430e82057406691809dcb45fc93380ab256e3b9494dcd93021a4a3e0738e7c821b06a413a810d253645bc39e8f112346010c9474ee5a56e45fc0558f891dca00448d54ee581ce044c77252bb80c200141e24ee582ba03240d4827500f201f495c899d1dca08ac124928a9dcb01443cb918b233e47a494d8ee4a57345bc0a58ea4a56f02ac15391a91e094ace13b85df21b343640f9517fa2fe3c6290ec83b24394ab614d86a0a4d31d048bf81a90072497695580c923293e26055874101ce3e22915c07d00f246068c091bd23e64a3a8c0c47f090a121c6f7922b1be13e268c0811f1f113b9623f8ee3090a121c7728ee9245705ec9155207a4d20cea8c0d14b1f13052c6bf4741a2fe) (ReplayFast.packedGroup 6 0x2d408990d3035201447b98f87013a123c7bf85051f0e124c7c5871d21793e6608591529cc70664055806b025a27140bc8e629e6b16a48024e638216140408990d3035201447b98f7f013a398c24887f31f153cce07381131ed13cbe30086070d913c8e0888f229e570a3c05c4f2382263a42731c09d08fe042400b801124f602e41588090833301ac08580ab033202ac035929305ee4a940859294938b04b403580ab0ef627146c98da11d4a374c6c98e6304fa05740d4805102160bd404e82310f321f4c8a3827d01a63b0423f807d017205e46f784931be242f438592269d8302cc0844e63a572376a4e2c06b138a36f60859176938b22847828e7d1e46499c4d3c1511c492286085914b24f106660cc8f228ef74a4c055806b0ef6374c055806b0ef63c8c055806b0ef64984952477b82160662096c06b24ca36f409681131e9d0dd61bb83750d9104b60968fcc85671fe41e2412d85ee02aa04ec07904fe0bd48d2406b815604b43bd806b1b86030c04e8f58826345440f9409d85ee3fe2035c77b025a01ac7ac80bd250e3932035c77b025a027c04e8131114239340609003134e0acc090806b247e42441f08413083a3e6c7ff9001200e06942f0836521ba07ca4d3cff92492049c7cd80710412107480342b38ef63c7415988a18ef642cc7fc477b825a02ac4e280c3018e22847828f310ef63c8a4cac357254d228609689c50176030c05588a11cc638da450c12d138a031c061809d026202ac4508f2b132a3b04146835502da45b44d3922304ce3eb439e802b2552018a795c2071e5645b41338fad0ef63ee24cac8a1025a271406192931ee60bd47b48119061a265278cc357024616340d048a1825a27140558f1911413cae8c78f449e33030c1168ec1a5723da2450c12d138a031c06181310352026404e8051015622847b98e911f0a0bd4068802904621e5c8cf91a10e52463c1b18f45040e018c8c483e1077e176476a8f7e9143271409880ab1d82081c4504ec1825a27140638099013a04c40558ec11e323b2c0688029203e06a402882f504621e5c8cf91a10e52018c8c4836307c20efc2ec8ed520593c660638ec10ef70d5c3bd4ed5892e0f7a760c2f7206927160968131138a364c93b8e25018202f47988f051e46492409380711e22104c20e824f1e5e3cd42f0820910e1269e0b689a69cd3010490449c59cd2039405589c51e323b046b291fd1cb13b06055812d1cd203944e28ec1239e374a760c04123fa368406592091bd927164e282f71ba539a60558e6924f23a9493392729cd339a417b8e590e9a374a752cd7f029636824cec4cf0a591e0687881e2825b04b47fc812d01563c743c08e4d029e05347608f991eb106661ab816b03311e0678e82f71eb2052c4ce8ec088f3053c0a68ec121f23d62159c2b31d810c8e09381988567053c726412d826202ac3c0812d051a42fc15992b9064639621e1c40d07bd0c8e14682b906aa4a0218bc48510750ace116827d062e1cf40d491a3045609241598f6922da49c2159c3170e7a09f40d491a304560924146835105650c5e14691ff05720d448e68fac825b1e04098827d035202ac0968f2b08f20f0c0ad815f02ce3c147998ea50e7a468c118831706463c8c1ab811d13653a96712802700be3c8c1ab811d1daa162c0cf43c38f0204b4055813108f23cac75283c29dab101479843c387863c8c1038f111f6a3c1471281511cf93a9617b8f2287873894013827d03520f0c02e823104561cf4127915f1e22412c18a8f231d4a3c140a88fb51cf93a961ab811d132d11e6795847902be3c1475282071e2247dc7914ea59daa1cf48ff8ea49dab09f40d4915f2346412c191823088f311e41038ea5a31e3c4223cc27d00f201448c78f11237647fc124873d012e20ec75284791e613a9624184851e5e14047994e5f8dd215b438e412d815604c43c0812d040e397c75292791daa4a0c7dac0471f63034c08c80f89dab38f40a68f449d4b04c40558781025a081c72f8e63a5264a9417bc16b05ed397e4508e5e9cc305e40844e5fa31e3eb47a2814b1d4a2676069804102324a8a450c16b231e3eb417bc357023a0662096c781026209f40d480ab05ee058c4508e5f004e04b2450c16304fa06a4450916d1daa00a4096c05d0e7a468c096823085ef04c43c0827d03520bdc1e1823105ea397c0a78ed5252646e21e1c27d00f201443cb918b233e46848f4805d00ca462423f802d004e0f841e085d91cc2425c73142f7815604c43c08fb5203e3ed413e88a107863dcc7db829f02963b5408c899705ee3ec4434927513390bde13e81a923fe1cf48af91a32096462411886df05ee0b7c391d12106910f0e03e827d035201e4028816b22da3b54068802900ba1cf48af883b0e46462423f83c301724114147904f0a02124c8264fb7a2f23edc8758e5f237305347b950eb84fa06a417a927b046249e43cb919f00ba009c72c8119252d3ede13e8fb51ee6052c8758ed49f6b09f40d4807900a20bd411887972316463c8cf91a123d247fc02e8065231211fc01683e1078217647da90971f6d45e61ab91791cb24a4c936517986ae463c80f827d03520bd41188fad0f2e467c8ff50eba2da2286124826723763ec23c0c131015622843c090eaa2771a4438c50eb851a42fe15c83511e451e063c092b91ba5)))) (q (q (ReplayFast.packedGroup 6 0x38a400b81511e1212b4794490b92160c944c24efb924e01ac09a88fb12cf259c19288fe91f7151c2a488fb064a25c4285895a9d1709b405782b89c6302bc040807d057209b2467c6e900d60c4c38d871d09f6232404080b1015e020c00b80190e821a7416785990d912326040807d04de227e007801903c501ae493806b01ca243c48188ec80d702b40578927113e3bec1a1806b1c621944365870310be1c243df87cf05f604d474588fe8ca3020c03f84df0ae61512295c70310bd01ae44f89271df6243c057808300fa020403f865104da3bfc33485a10cce1b0c2c891810a8a02bc00c81fb010601fc04088cf00d61b6416286cb0e063a2c47687bf0f661f2443782d305f60be4295825111913bfe4c188cf8ce2233a328c927113e3bec48782c5015e020c03e800f01023f9c1aa82b504de070c9348e8b25da1efc93c87b30f920b4c17c865111cd3bee00b80ad0212470400b8e1b095a247e03e807f123d3a2e36c82de918725dc3368982913f249c05780ad0676227c47a86cb0e06005c056810900fa01fc461885f0fb60d2c0be8e1b0232248479048c380fa020497188c304da09bc14f81c306921f6c3d9904311a9227e05680af0676249c00b810900fa3a2c44f8547033a386c08c892100fe3c8270dc07d00fe24ae4958e1a913f227c77d4e8b8db20b149744e31858a0b0446a492b92563a2c0a78e309df7249c47f86d9058a02bc056807d067624c418a912305be24ac17d8e778f921efa70fd107112d386e70f8efe9c2b1eec73b4189810601f4039808100fe03bc0748efb1c2a389470c8d571c36388c0c492769df7020c039808100fe054477d8f051b123be478180bb24ef017c0d4836924ed4bb603e807f1dfa38740a88e74a5d71ce443e52e9826a0bec88387caa5c7020c04086710cea4b8c48552e78582445244fd293002e02b4084811911fe227c49852e58aae14ba8f3c02700be479c43c52e38e82241a481c6d9058a0b5487d82de91f723ec2858902926b24d418a8902a2471b6416283152245389e0a8814b1c4d4b8605782b49edb1c0442f4f63907e217c35785be9cef21f43784e1f9cee054470f492b82960534702491f9e4239540a78ec6913f01f49708921062a227c48f49219caa05347b1489fa5c204bc44f808300fa01cc18d831f1256397c490818b1c5e3da40a785291d123db408b85011b363d9c05d851506d212248ad52e180fe3bf4790818b062a0c7c4908e5f12554b7e0228094a5bb1b443d9885f04b20b6296dc1bd037e1b2296cc07904ea46f28c0c4a723014b5e0d781fc87870dac1e152d5891a0da42f283cca5a717941e552d18892152c22752cf80f6122c41d52cd8506059c8c352cb8afa15927bec57d0b063df2964c26301294b1e36d8710a58b05b405c52c382de02e2960c28905694afe1448261257b06c411f52bb82da0a341aa833aa56b18a464852a98c4618746454891912221ca952d287017201fc18752a38dca0b9c37c4e63894a1c62171ce6307950b6e16d86ad05c54a8632980aaa52f194c21a5295851a0cea945c6530d094a1e040829301714a0e33290e8a5030ffc277851ca4ff038418181490ae60cf293ec0e1029149ee2c4819ca4ef1c9c39f5275809617340f1527384ea069c125822aa4e312442ee83c6a3b312748ec526d860a1e52933d1010fb949965bc9261945a18ac5b552278b2616fa911c849107903f6080801101f9488631d90c0a3ff0a4c1a051fd8d9e204a8fbc2e50df147661b983de8773210442d43af875e00541dc51bb86da0ec28dcc2bf0f760b4a8d6c81911093e163368f8485fb0c6417e51a58746467626c84f6a2f30afc18f82dea2a3204c42e865a86df1b0c2e885cf00960dbc1d8514787521752875c7cb2202435a869c23b061d42fe2cd8662a1670e8c2e750a78b3e008a84bc5570a61413e35c82fea09b167c2ce8022a097474c1a5504585361a72816c0f302ad401e374871ca00b0c4c1a55003a3361d9a800c23b0cc93ffe3e282c123360bfa7fcc5730e393ee611d83089f6f0b0417f4f99836209027c2c07b00f23e127c5c07700ea3e1e0c581549f0b165432d4f7f899e14ca7acc293060a46b2799c6e90e413c8e02887f7230645348c3800703e53c6603d848d10753b7e03e80b89d4b00440ee4e91808a024a733c3c71cc748f40304df1805a031410b840100c137be2d086629bb700b41f483c71ba748f402f4dc387e60ffc8084dbd8072024a6c9c28f09361a724e2c0db251922860b880db02811f4e29f87528fa31774341477b8dd21c6a23cc03f214d0ca60b88119021106660948108831b0304018845d011902ae125919c80d701ac055818d1b8606640898f5883334a4c0c68edf1b8506360c68f591ff247f4945418d9e3a3fe485984791c9904b60b78f2a815701ac0558199025a030c06380bb031a3e1471b8e6902223a420c6c18d0652042c3bd91d91cb11dee95a83299e321f4493f418d9cce1f4481a412d833201ac085877b025a364c78280bd22963892096c77b033204b403588a1031a374c6de806a831b026c13e81a9021647f46d0818d01ce034c6ed82f504621e643e983290e16042405980b502f237bc38690bd1be122864508ea4833301ac4e281991cc6044c7824e63833227140358f231e6601ac09689c503323c8c7318f990166) (q (ReplayFast.packedGroup 6 0x4aa69548d1b0ce632da954c66f0cda32ba443c3ef26c506b60d68886a1df0c3c13090ee90cb06b44328df4835b0fcc0d6453f991a4aa464440e381c614fa9c6c4050b0612ea9c5c1a5050607c207dc03b01a6045c07d5389847209ba9c3c1b103c14e16364918d27071694011538186ce114c219537f8bee4c129b0c66125a14bf620e806e8f3706dc3cd4f5982e60c1414980db06763d640a484df25fa1ba42834f979f2e082c9b0537d893e15042bc537b81b646aa9bcc6eb0c1d1a6e0bb83408d331a6405b869aa6ef08ec13450a184f20334850537587ee117401880c109060d9498987f123061f9c40583910a1a12d239ac07700a6059439a9312a6e70d94241818d0e964dc68c183c4a6df00fc20d806ea6db19cc2de53118bca4c429b5c74b0efa075a9a7c1a5269d4da63c181f2a6cf15040a1536588ea13129b1d36307f610048305363a0a6101c82a5361840e3e8a9afc07903521c9a6cfcd9d1b460f8c6cf534387da4d0a046c253011912e639884b8a6bb1eec16c535ba6b637441ff9022a6b70fcc1f28dcea2631bc489882d4a6b30fc41fe8de0a6af0fcc202902ea6ab0ffc2049054a6a706a40f345c5927617128c4c27d231122464489124a6a337ac1f28de6a69f081498a534d8dc21bd29a5ce1512694d26345871a9bdb37b422c8d669ef33de41f78f7aa68f1ab416a41ad880a102483041ab835a06ac35d53458f6e1e3c10d534387ce37929a0c5990ba13c0e32386450b32175271ac5930b79185e3d982d88c27185c35e86129c47388c781814f1c69388e0a8814b1c454cfe36a870ea67b10fc331533b86d210ca99cc7b305a54cde0e790429aaf355c6b68d55029a35aa6abcd571ab2053c6c44d5782a2052c6ab53358016000c73346f78dc21bda999c02d00be0e4c998c7e70e7d3b5e1f783fb1dad35f66be83e31af54cbe39e87ef078948ae91583b49f130afc7c44ddb86ca376a7e1c7431042147a7cbcf9704223f0a996c93b05a54cae3f38390a6530c7c433932786924c963f0889ca647365c1068d98a643083c10b8f48a63f0cc41ae531d8862118a762cec51aea083c756531b8416081c7cf531980160f3298bc7430fea0fbc1e2800500bd4c5613b81e68e4b1c940f9531386ca0f941e25311850a07ca987c0bb091614a41b3845908661ffc400919f0fd21d3c0308393039a0232986c03900dd4c2e240845308660e44984c7e90ffd4c1e86683dea60b12941ef53038b4219aa7b0cf6104163d52980c47125ff0db4223453f8a7e052297ec3310ae6052297dd13903f54be62948138a5ef13841bd86c883ef09f40fb52f584561e743eb86829243248434152f18db21b5c89492f50a8e44a433c86d90d962f14978854f17594bd65ed868b17bd4bce250865d06f61122978c6a70d5210c433792ef9026217432a482790ba209a976d2ed01d603cc4f152ed935603b45a952e983fa006405c52e39046055293bc6e70e3149a601d806ea4b7190437a51c18b2a16f28ddc16d250d25c62cc8970a30317442e7804b237544462cd82350cc9441e33b808b08cf204c4018466a017155c2964f7387360e9c0114f3182b244442784f298022496a78ec675039a0a8c12f4f09863e0d2a77fc0830102402a477c6d111dd3bee4238791043138a67de8fcd0ca63f5270dc599131f0f5c30a49858e6644041694131826201824b8c6370b9d25b636f85970e75259e00c81fa92c719e4388495b9d1239d40a68e02928301f4040826c927b16fc49dc8430f6d24de15f80eb05a924d615f82d4926312343ac4921906646f248fce85029a37ea48ac8b90c5625da47ac6d90dae2422477d0c72085235643a881b8f66410a328c5950b7d193621886548c971eec40d4455801e062600c81dc80d702bc056807d002e0204084892700d6062422a864b068619443268fe705ca22ec4778963026a21b40e181cb04d62342326c06b1fd2262a325c017015a0424325807d00fe247c7909293124111560c4806b124e005c0568109015e0cec326864b08a922a615c826a8bdf17bc36444559fd222a449e82c50e0602b4041807f11ea1f3c17d813512c6137c2a3854b11aa15140ce896d12a6225444d85550316217c41c858508aa3dca47ac07f113a23544b181351e412356041807f09be19442a2898f0aaa219a454c6d111dd193600b80ad021224447f4864b823a046470d418980d6249c00b80ad0212042c057801900fe0c4c48a864b026a24c432686e91cbe067449a893b221e1c7437a8fe909f6140408f811903f60b3c36485ef1282014445488f511aa062c7378d891e060fcc0c448a9862a22a40f78936928301f403f8ef91ce6054470c493b92220c5449e4931815a005c08488ff00d6262a48ac017015a0424328864d11fe2444192898e91ff0b947f4464b92c623fc18a8fe905ca24c2035c92700d6192c48a890f062a24ea48ac0ad002e0c4c08480af056a23ea485c813108616f247dc359023a0d72467c85d0cad19363268915063223d2326c315064a2502325c081124e01ac3658703016202bc041807f119e42f43338efb11f6259c48589850c963c743268885105214c47bf870d12b615342a88971098e15f4798464b8e06192c32988850e1220a43e782ff0d720b14297870d1229261600b80ad021201fc4c28e8302323ca24c2c07f00fa) (ReplayFast.packedGroup 6 0xc2c04086c129d944563689114a85350a4225544ba89653a2a7ac33106b553ce38086ff19f153c638086ff18892f0e38086ff178553be1448240a9db0cc4882830d29d70a5438d47ab86121eac36454e986621c72a73c7c5221241faa72c36d0891538e165859f0d9132de65b866f0ce22b92a70ccf70ce22bd2a6fcd2f0ce22c22993d3270e2153760e582d2a9b719c457d469f8d3e0a6430a54d9a8420c7c99354d7a18a0772a69c6d129a533ee37e870119f553560e5946ca9a7217ca68c7db069d533e0c594cda98205629d0c08b2741532e12982d8996f32dc33b8b06a9930db4226548789b24ff29e2d3c5290d531e68d8675160d4ce684188750d6e4ce2a62c6ad2659530e0c28152a9831b443b5877122021c24a5fc6b305a952f649d9226a97719d4a5b54b983a6073c50954b783a652922d2c5a50d9152d60e981cf143552ce187830b052609028e9c18b23a552c620183fd07e2414aa57c6c5061152b602483b2a957039449a54a983962a329c2c6eb2709216e42d884d0bd1529e0c58f08a94b1b448dc4c9f8cde19b464f47378e6e1bc27c4c31f1f115096a128506a293519c8a49494a94719d442f54a183a6073c505549f86f2141aa4ed0c92381526e41987f6a9271eeca49549980960ed2a4bc17d0b1d525633d86db0e1d524e35682d2a923062ca02548f829e1192a46c08b02b1522e00e8240930b1b444c25489839629e2a43c331274d52160e78a1ca907212443954818b261b7c8a0547f857e1b7c35d547d8dae2c6a853c5d70ba20eac853512f862644baa3dc93b05b14fde0e193f68a87150c36454798dfa1c22a3bc08502b151d616c82d50d721ab427885b90de151ce37583d70a0d51c63708718a8931b5ca24546f83a651b615f82d2a6bb4d743844e4b83de392aa35c81310ba519aa34c50b1a15519e2cb867b0ca946e68dc8708a8cb420412e5463811622144028464a8c3010c049545f83164642a2ec31f2321211642288470f762064a2c82d6a8b70a7c1345405863e50121a6c7710fc2062c187830902560c4c7c3834d010a0a7c13654598d7213c2a2bc66f0cda329aa2ac66f0cda32c2a29c6d70c4a4d2aa28c1c305a5513e6de82709d2f3a0c74b814d1c2551360e79226a8971b0487654498c3a1bc2358c7b90f76206438486b109e13ffe7ff84f0a88f0dcc24e8448a88b107c01f8426a74f4e9c38e5443861e51061848173028550fe37f85950cda50f686485bea877023c13652ef8dfe165433692eea8731bac36454378dc61862a1ad0d705aa0afc5c14a978c5e188c54b54338316060c4f754318c522d1aa17c0b5068150b637486c8a8571b2c3668b6c9e073c0c2eb5429816a0422a13c289048d5096361860ea84713840114aa78c562a9aa10c6dd063e1c42a0fc6eb0a0d50763758618a2a34544955541ba22e4aaaa0cc70325cf1b44973541790322112a0ac6e70c310dee1bd836d0b9d504e0df81b10ba14f6e9ed8896a823142c2878c82a2830afc8a08934a81f1b0c35e8506a81b24d4a05d1190e2150261d08970a80f05c406d8142a80b1ed449a53c586624f129e7c6fd279d4d1e42f873310ea44049a386f0a80703cca00c18b02b14ffe8d684f0a7fb1b9428353fb831620da9fcc0f319b94fde88082d8a7eb1ec416953f38cf632429f8c67b19b54fbe30b8874a017133c80553eb81e64faa9f6c023059a219627186c8835b06b443253eb83164fa649a9267069d474e1a791d30de14f9e00a81e2a7cb0f5c9c853e39f6e445c82153e1874217529efc3ab27bb076c2ea53db90ee44929ecc0f319c14f5e36586cf16ad4f560b480b8a7a7440449a53d1809609c29e7c85f10ea44929e6c5090a1632329e5c2890571272e0c289ca9ef71b347bd53c98316054a9e3c1b70522091a9e2c71f0e3a1b9c99a53c38dc21c729dec18b18bd476e0d881e2a2a3476c38850578cda33527bdc6ff0cda3dea7ffc6b905a93df63818ffe9ef716548a84e959ef615f42c18f7d09de3a527bdd3bd20ae15fc7bd53c18daa1b645904b2d8e061bfc59653bf8a12142c5a44b778dfa1bfc5bb53bd89de3bac2bf8e92a71b2dac3368b74a61f00ac987419982f2066204ec1630139436e38190daa6c3031c9c6532189424d8239ac48f0e694c5e0639316a6170d9c9854f61a6423d829ddc0cd05594b3602892cca5971214965527f82f649fa3e8c4910fa14ace10692b2a0eb031c83a48878956221a3c2c07d0f090236017808ca6bf01449af534387ea4d0a9aac3f326a94be60b292f8a5a7124496952b58c3a4ad293dc16f24f54ee614692c4845309fc114488f8196223a446c0c91119222e246888a8acf059c2b3433f8d960cfa0dcc1b903fd4e062409380a6fb05d49be53b782ea4d9a852c28f21494ed618f8866a49f05ec927432981b60ca21dec16f077921e605d887881c705d407153b3807201b23e9c1750fa51eae32f87aa8eaf0a443ab53b18bca1c929d7c07700f23eda9d6c4a727570a5405c53a9860a0d729d3c6c106114e960e9825ca74718d437a53a19026200c231539f86621c6a9cec621039a19d4913539b851608029ccc01d0022078a915c011003e48aa9cbc1af03fd4e562cd85d0a7270d941e4526f849649ba99ac4a1052a198434e4725a66a1c920fbc1a903ed4e4637484df0ae6141a9c7c04701fd))) (q (ReplayFast.packedGroup 6 0xb1418a82dcac1f400411d94aea7170e8c4b84787834a1e1c9c5531789064c5a9ddc27b2775564e3369592a38319b48e0478582f61e12046c0bf0119305e37e8c16a8571b44a15496d8dfe25b2498c07b126100ce01983f106ca16e42778394a1bb179486e9310a9970fec016805ea5bb532c12bc70504ae4b74a6854cb90be1ccc3ed910129960d3aa51c6cd29453d8e3668f62ac1b0ac405c560b8ada163ab04c6e10e320a6c9e156078dce1a5c38d56059cbe44a419a83332361580e6c9871eac0303cc86b5135a26a57fe88190d6a9d71c6c14a94eb061a03840a1504ba0961bc2afec335066602e2aaed55d2b9957ee697866f197557e6138826f0562091aafbc55710cd57d61308351061957ce130835cabe300fc03747578cca1d5c30c55ef8b3a0e7c2e746098c121b22af6c4cf09e126c618c89b0aa1312542614b9b97365422631c59f03b21742617cc2f18c557ae7e382071b99502e18c940b20854e1626c9384abd30b04af055b9839656e2af3c24b0691305e3808703182d1ab6356911cabcb19dc3388c3890cb1bac4324fa580fe02041874f9b9c7a3e941268f9aaba7020cae955e382f60c2aaf0c31905f5577e144828f0cc956f62cd85d12b7a577602585ceabb70a8c10f55d98d8a06ccaa555d782e2036c08455d582e60522752c01d1d49574e1b680229f2315fc386857d1f2157461498246aa0f194c115437986f2111aa11c0df28452e6ea8385151735573e18987b58f6a0b4aacac6c70d8a56529ebc6d127ad45e636e9178985f30bc18a8be8ab9b0c641a555b99692499c82150159b96404c1f49014973f51b487d917897372e6c5cf850b174929ce33b8a7297e756e45f955cb86322dfaae4c02900bd4c6e33b825ea4030dac9834ccf999e480451a4d179a2e36ac98d8f94ab8f072cae2c2a304b5570e0e58218ab83072c82155bf87da101c6e855bd8b3619a48f585d0a3f701148fd4dc5816a0f7a68bcd171b89551e24c84c2999f0c7c1928a48999b0a640fe4c6d999a274428c8c6c999b144c28589d297e72fcc1928b9493af333c4eb95471999345e10882051b69321e6eb900d04163f4a63bcd17190e31da7bec6d11ef95426a848bb89a2f327467285091a2d321e287850b190d56ee18c82f893930c544e44dc59f824c6c6e24bed859e46325c6cbed064a2e32adcc31f06322e1aadbc7c1112d036606b80d90d9156a6ad48fc1041e3712adaca631922189464c55b389c20df2ad8d0430632506a46ac8d52249446688c9420ab5f07bc87a55ad97ce0c5461655ab81ba1b22687ca9303de343a5b4c6f1224a2da2ad4c20d042e36d2ad3c1ef161956965aa8509168d4f6e9ed933eab471c54364528f865a4a3aad0c62b1431567e3758610ab3b3984283559b884e511403455998daa1b645f355978c3a2dc2acac37d29ed564e2ca8654ab23187c695558f8c5218ac531558d87ae1092ac5c28d0681562636a8cfeab0f0c7c1a455858c56296aac1c3311cbd1e9e3d3825ea9d70cdca758308a9cf142c66a54b78dfa52daa62c6ff29cd4e0ea6285be8b471bac36485a327052a563158a94ab031ae4297557f80964a22abec62b155555ee1a0829b052e184aabcc3d7083d55de27085a3287155d606684b6aae71b149bc5515a2125452ab8c5750e3155be3158a38aadb14644f2464b8c9613c2a9bd5370f6155ae1c6838918d14896912883ca90b074ca4255698c364302a42d4851575531ea6386710cda2bfaab3d3b522334464a365565839e1942a4ec6ff29391e9e3d38846932707344c94651a8da24ec3284af38e021bfc579532da65a1942675c7010dfe33aaab1d2fb0c25558614a910e919f204c2ca88ceaabf1c0437f8cf6a24f449caaed26705a9556e0f785e8aab3443c25393c2879f0f3c1be5557897a02e2413c8270ca955561e9869caaa74d34169861b127955462188460aa9f186c9a65089886242242be8460a87f1b34a1f554d85324beaaa5c5cf00960772aa4c63b2699551e28b8c74aa8b19e42aa9470aa870a543bd55418dce1c6aa9fc4e1285954f627083d106f954ee83b8962aa7312542255537a21214baa9ac50d11fe2752a99cf730b9d54c615e9450a3ff0c3c8ff830aa7471b949d154ed866253b2a97c6fd0dfe34caa96c49f089154ae37f885eaa53142c5aa55278b32547a4c7c6eb131d54968399378aa470f5c2135521857e4452a77c1b129dd174e2cc85d2aa3f0f5c9bc551d8aaa1c72a8dc2bf05bd546637494e8aa2f0a241ae54ff8a5a53fc2995515899e14ba972c01300420ec2673c7010dfe339a67dc6ff19f532a626792e495c732a4337867115c532a6654867715f1333e66789d6aa27142c287851313a5544666e867115d9330e38086ff1985543e8748506aa1b2a443178c82999f14342888c8498ef333c28a8c76aa170b2c1845509979e14245d253bf857e1b6416e4b698dae2dca5a4c2a306912d165a28b4916d214245ab4b45968a4efc28a8b42968b2d142878b50aa0f2ec42878b9e93af27d44eb850913cd5416a7b8308aa071b545eec6d90dae2f72a80c6d9163953fe095944a96bf1c0437f8b5ea9fb28b43178b46a9f718945b854f986160c3404094f6a8971554a25505180fe02041864f7789b250b27bacf7520a2160c7bb4f758afe15f47ba54f785960b3401154ed861a) (q (ReplayFast.packedGroup 6 0x3d8606384050976482c02f4ec588da511a75ec2812515390e6d58faf1fa6081c6eb4dab9c86083c1048daa9c873e5410a8db49b4b0c3c0b983089ad335a46d28d5f041a35726d2c20f042e390a6b4ce532cfe35a2643d5a9190d26ce0ba8537028926c64d889b293333d849918da4932f26644cb4a558d920c043344999830a060c52a49979332062c4cb4d859d8a57d46c2820b1d7959ce0708140abeb5c0c1068d70ab9713bc1f289d098870c7cae54c0b9776302c18a8c42a98b288ca508a56a8b319dc12e543987de0f8c6f35279807e01b285ec46f0a6a59ca738c0f328b244524d3c66f298925ee26c9438922b39c448a89a70c3625ec2cc80af003207ec1eb80b1015e020c04086150c261b9c85e4e7d80fe57d4035497b9ce222e4312897a934f250cb838e7091cf070c9ae48e381e6445246ec8e311ba239c218808300fa01fc93c8e7d134e3c1273ec08300fa01fc93c8e7c91873bfc46157078c5e22e2b82c6d511053fae7f593b4904f10c433788270a595c0e10782171d594bbe36692eea217442c29957018632220a981c08301024c0aab4d0bd0ccd5576160955ca6c7186c1fa93629ce355a44c5491f923e39c2742ce2b1dee053c7424e7b829e38b2711ce231cf55bfe6fd85b91c0d5bf62ec83ccadf71fe4b4b56b18dce1684b5856f989be15129a2d34505ad5bde31581cf27de4492b7ac021003e0b3ab5cc5992d715bce37f866f10bd559633695648b4b1b9c2d256f184c60a34187817301715aae31596aaaddf5bbc11b9504addf008c09f94f8a7534ea413656ed8b36007c11d82cd20021d0418784a1027e111ab75c08101061d029eec3ad27b95ba611d96e7812609bab72c57324755b8e16180e905a95b861c691c0adbf128495656ddab2e2daab6dc50108412d961198308956b1b6470a946c945728ac5b281cd15694846025921107695b662f596d505b552a6a5c94a915ed5b5e35b82d2adab1ce44285667acce017ab69c7ef103948f691e962aada311b424a84c4a38f471ca2456b78cea5adab67c3bb0a0d5b3691e8062ad971fbc3f250a38906428cb1556c9884a109cb63c4771d21532e2c9890aa93b031ca6553cd8cda5272825c6d92095335e66b93cd1a11331e2878cc698ff31fc9e68c6e998f145466356c58a16144c4f956c399aa187466d5627806a589a8a2c0cd22895b06acf941d07ae191ab5fc5a10cc923560e788d4aab71b7caad56bda38a570a424c2bf0dbe07bca6e85e910921ec2b5dc5a10d161992a2dc31520de0d24110945aad73595430c56b783a64ce2b5ad6ad0c315ace11b830ead631a2c307516f802645bab57c13510d95ab614b92faad57073c99c412d894e04b2b54c68b28e15a9e37485770e394bae19286d90c4a58549759124ad4b129c24f8deeabc705d4af156a38dce1a2c30856a189be0de2b0ac1ef2c29597606282172cb94cfe2ab933ead3f151c0a1530986ce10d49848392a44b133c2ca838d26da10c4912569d864a0b1417c45438a860c3ab4dc04901f13bf611d830d06121b1407093b70cd13876b4d8efd1c395a6e0a88e1c9c3305440a58e18a76312449d8569981760182b4bc15f01961d6ab4ac6990d3a129c38e5693852a091a992c6df03de5842895d06f062a44aa82fd05f1f5e40341028fd2a0bf417c10982091f81417e7cf820d1f294176afe871c9fd74c947844fe38d9e217a780cf011fd641742f290669e033c047f185dd1fd93c062f085df20bd3886710814f029638ca710ce2102a23c0273dce7b1c115a0eb418dfcad230054036568f9cf205347464e7b9d1e053473d56839ce605347434e1d9c5e052c70e4efd829e3bf2517d6892d062aa250dca9d145e074c50d568d839607345b65689ad0a5a2454d568bad162c640e58acaad17073c0e68aacad1318745505687864a24aab42c6250c563462b41cd210c4234aab40c62d1a414dae017825326d602324b3c967017159fe1058e48acfb085c032567b8056017ab3cc01d01f159de00d83b2aceb4b6c11f5673893e4bfab38c525028559be96d8794acdb1bb4323566b8be61b22b33d6670e8559a6141883aaccf208428e5665804e017ab31c0b50989539624a94e4acbf0044b2f5661858a0beab24c04b00460e7cb24514584f645149dd565f803e0eca5f6c021003e2fb2b2ec2750559596e0d281f2acb300f42e781e2acaf166431a85d0acab06dc14881faaca758d410080df1d813c8e79183c70012002c0f3410d87d60432b28c6710d05526ea4d8682ac9f01441705369a6be4da2b26c61d0bd5581614c8200a707065c2b696050b1d4ce699c86a927054ce699c86f0ac97120425b564980960792b23c42b0cf208843334899909e2262b22c6cb279d543e861950eac87012cae9452fa21614ba467c6cd119d5906a7c80db00452e7e36e8b9eac7f17942ef9030ac7b2a8cb1dc66f14dd387e36e8e1f10cd58e6a2a86632c6f347465cc673197100de1b380370e5948660279218ac6b44e40ff56338bfe0f0ab18c48f262558be2419312ac5b020414880b8ac5712241b483c4ac53036c9db562786ca0f94b12c4ef0721588e24a846d0126005422356218b361992a8ec3132a39587e0628060ac3b1fa41c9561b8b424002b0cc0f3126952aea5584f6ac2f0b0417d5615858a0b72b09c3e920b14326864936cac23) (ReplayFast.packedGroup 6 0x486ab98c49f1c1d5cbe97e82152e5b46fc6fd572b89020d9c21a5729882a3842989d2411bf2032c20d8e072e12120c405918326255a46209969121255c9e1f0840107be0dac703529d922a17842ef8e09253a384ab87ce13016e0f5c1ed970eacb7081cb2d4a0d84d6092c1088a0c855309d412582a8ae4b042c08457239bf2160c2808e0f090a05842b2572182ca05846fb8df9138a5946b288d54a41b1214906571f8c92091a13cc15f04f220eab8ec07904fe461ab8dc11d1c055c6613b827d1c025c5e9198dfea56709dc2418053019a129c2508e0f1c1601ec9598df902c25c568c3918307d658aa959c07b0906014c1f5962b2306461c0b292b2ae270f1c2f08e10aca30fac70080cd042200ac030873d0fde59446fe8d392e2559461f58e01019a084401580610e8a1ebc39e87ef2ca21764b8897139c261284b158e0aae23380410880cd04f6080c154824b1bfd594690f8e0b09424a2c709551386a2380aa72c3571c054d4e38692caa5fb031c03052f5819a12ea959c9c51bed4a2e1f78491079549fe89e8dfaa4db0a0497a526b86d20d9c7048e0721bb103c93c468180f24d4a319c07900f637fc7058495250d090e12183e124a1090e12180c91bf249247014243a15e384414284910bca48748c688610d06192434387ad053e3c8c156815b0642381412186331c1e437424c8369250e1a04705521d841a08141058e111bf635548fa90af1c1947d62f28491019a34e46aa8e03249237e4b8483eb1bb6202a8c6c5e50922460c8d083c700164c4269cc0cd050a082c438c3ef27611a067008dff04fa1a046aa80c527620fa4703885588d25392340cdff04fa06a42f281f30f1242bc70887f907e24b4a318c205049621c225bc09b0bbe08348c487890fae18c432984b71c15090e13b820d0bbe18c4324863303e61e2440887f90926090c34381610ab637e425d83cb1c1a382420995128c67177c10682770346001c00581a91bfe0a4c120824704920c141548df70f5a460c9388e090c66383c2498165231918ce251817b250d18c618985df122a09dc7618681090e124c7068e0f0c6206a46ff829323e918c62ef820d04ee34e495981f30f12215431986310daa19d438942438bbe083413b918d00f201dc0038dff1bee4acc0f98305052609243c482430fae1924341518d84ee01440f391bd210e068c0d48833049237fc341926d0f2a192418094b28263177c098928a896f08340ad80a7096e3e1624e85df041a09dc9438dff03524624959878922be092c3eb873d1bf61a0c324944708d2381c6f8926b1aa912de2ef80a702b609dc70680091c1212741b984b71eb238149438dff23121e2440887d72aea1a0c228864908913d660b381631c1e15046fb44b786e6127484e844f08a2192425b8ec31066203a69dc5011c1d04c600080070261214e03d84810ea11f4606682ab80ae380a004c27b019a120c02983ed1eb2214c9dd8217041a084c6aa8e031bfa37ec924913f1bf238140af82ab24e20d8c00483690eb6428490e8e0b0fae160422887d11c1e1924a9642ab9eb2214c9dd82131bf6085c6aa8e03249237e41068dfd227e38140af80cd04f60aac124848300a61fdc8c18833230e1f4403c86490f3637fa429c853042e08341098d551c0637f46fd9249227e37e41a38e0490a73d642ee83ed04f6033424180531a7234ec154918d078e1fdc8c188531066202c31886330fa21a1cb2884bb29461f1444a88571f0a461c190855b2265463613d80cd1eb20aa42ee83ed0906014c00483cb0fee460c42988331016461c31986872ca212ec190855b11113d662ee83ed09061eb46edd1830795374e0bb8dd3021200441f583f307e238346aa92fd1c21374e701811f05ef0fcc6aa405780ae37e4256811d01b637dc0b191a91c09015e0ae816102be37dc7078e0509f6140c02b96ad1bf9015e2808f591bfe3824aeb811f1aaa0fcc085807f00ae45fc709405780ae4b4c0028dd280af12442f281a900f20a1402890dd078e082c10387f123061fe47008dfb0e8e015c8c382f7021604746ed805f1bf2381c012815d02c2057c6fb8e0f1c0a01fc06d850309f60d44862927f231a008a02bc0c300ae37e49af80cf09590bdeaeb8df702ba0bdc6fc486390c63844b7dc2091bf64a147014863a01e10544318e08a01f5934038486388f2381c03c828500a217942488365248237e4701900f023e381403883e1083a0f1cb7d8e0c89670a1c243870d02ce15f434388630ff620c440385630966149422884471dc55c3e143848707be14042ec8e0f0e1a059c34392cb1062218ab26c11f1c05544e08d8070a90717941b28491079943ae87596168bdf17d42f74c6d881a4dfa233c67708cd30465a4926729b9278637f8c1093af275c63695130a3614544f04ae78cea19cc5734e1da892520cb26495b9c3a256a617cbd918b20c546104bef939e2e441928bee939f0c7c18c8b82939313e427f9138937b26c44e489ce936326c44de4bf397e630bab26c5932c992ace28286c89347268c07580ed1565268e4d180f313413046380870318213b8eb878ee308b23832b87c45d08a6382ab86c2f504615c2e1b29270ae13120c2c183eb0975479e05d91e6ae0f010407f570388a64c8c329967f90121ff421a55f5809203fa991c4532c954a2e142820f0ea1))))) (q (q (q (ReplayFast.packedGroup 6 0x43bc6fd81a50e5200ac6aa847907d65c4a052c2851c26128470584a51c120da42538e0f2272383413e8dff04ee38041418e050152029405180a104e6033c00e870b0d220904123826105e60c146fd8df7034a14a497c875f0eca1ca441a802b0ac635542c09092a2730a14709818109365c6232fc7150cbe1b2264bc4a10cba4b42640c10b0226380c8d48df898f305940b38df71c0a31e4085937a98f300b4398c57d090a3d822afc04f0afa1214853883b100e224c90d8451213a149492941bb9392383c0dd857d1c2606dc6ff80210026157c1ef963307c2381c398928309be141489c4731890e12ac7058ee32436194c1b3967e8abf384c6ff828100f2429c24e83d31c1619ac329855f00da35522afc57d090e013c2028c812252151c64b8c790976157c398520d82c24832a83c5df050a083c0f9878910221f5cb66535f8c7e28bc7085321890e0a1c8c3529f80a237fc03c873d055620ea94ec73d0fde1cfc1f092b90822105c7028e091c0e0a0c1b28f851bfe06a49af80cf253a0a3c70984910bca0f1a94ecf851bfe4ae4702873d2346060415a824923ca08a417981411bed3e161448f84a50b082cb0f52479016223a90dd0a70956382c77184810969485e9238e10a41f37f40d28e0926221e243fc948324f2381a807c41d201d46c614791b0a3bf08141068dfb215e384289fc36509220f942ec83c70ff21d1c01691851bf244fc6fe8995243a380289fc36509220f942ec83c70ff21d1c8c1805323be380406282111bf644fc702965500ae5c746ff51df87ca00b48c291df1bf14616061811300bd26560c089951c051d563aa81671c0a364ea8992b68eab124414080791b261d542f282088eab01e4140849100a6429c3aa4d9380a6429c3ad87f924351c5e1f191848c230a04a83409d8bb20274104d39b1bf902762ec8483214e014c0c085e51c26129c147869d0e2e19247029233017237fc03f81a9013a37da0c0c6111c1a0604242970c8303364c3088e0d214e5cfc0b58df9041237f4028815b050649343bc81791c1e160490781810321483e0598345068e0ae4700418182f2060470750a7818e032c90b5093a48237e2259c02d1c0d06060c084b31c2518461048dfd0c2235549078e112df618446aa8e03214e483c70882091bfa05dc942811f1c0a37ec0348283034a005484981f2a14f1e243fc90a7241e38443088d55041237f41f084130832382470385e12725424e2ec85e121263822853c6111aaa01b400a801124a2483c70890792dfe02b4b3190a71535483e3088d55083a02d426491738a9e598a791c10b00e11dd608f80708c23364c3088e11041237f40ad80b3050605c40bc816b1bee383c6fc807701864a743ba8e0122e63c8c3b9929e9e4708246fe805102b64b3c41d8e0b0926123c7098e0908220dcc9bf4775a53a05ac6fc80c302f2383c0ad8347253e05ac6fc80c302e237dc03b81791c1e08246fe828300a2056c3ba8773231620ecb9b848f1c264c8470446118c22030c9074611ae6a08246fe820f02b6184470485e107ea3c8c1418d928c234a743088e0b00f65cd41048dfd041e05e4707840900ca467c9668d9382ee3812308c2091bfa083cb9a815b0c220f842058e07005a5cec709974104fa09dc6ff8e010cc20f5c6c95741a53a08246fe805102b6459cb9fc07702e237dab9dc20f050a04c2308c373041237f4107861b016a476486885d92e76381c016840100c21cf48af91891bfe1844968573da5b6091a308c5a10cc21842b9dc0b52e715cd61048dfd041e02d40bc8e0f0916382cb9a83e10802381cb9cc46909895cd6b9b8e13013e05e4707848f1c125cd439e929d00c95cde249970cae6b468c0bb8e0526425c360bc8e0ea64302a41048dfd016a122c705837302e237dc96893210c9237fc0d4970ca143101c850526f8192031490bcdf9248235523acc27b0559082610487591aa9082694e973502d637e406181711bee05dc70282090166017439e874523461ebc0fd9655034606bc6ff8dfb24de08a490b8e00ae6b02cc015927eac9b17fc0fe50a1890a4862761cdff1bf63804135824b14111d6605981fb002604140344209816608240fd80130e6b59340344209816608041048e111aaa013c0ad85d90bf217fc7098e09092205dc0b8817902d638146fb8e0f1bf20a1c386807701861d62104cec31aa90606059810b253a35540348013030207ec6fe4181a53a35549208df902e237dc03b810b00d200f46fd815b0506069439a8e11041242840c081e6a1434a746aa810b00d200f46fd92411bf205c46fb82830e6a3844104805100ee01c41f0857f0aaa056c05a80ad0bb2178470484131c1a163c28290a1132e380482e909e896705c46fb81791c1e05ac6fc81771c0a0a1c39a8e110e1a124c0898d55021615fc0ad80b5016601c403483e10026005401f8e070aca38242098e0d096617642ef81fd1bf91596b1885652e6720c43fa473582263554085936f1c0e01c420a841d1c1238340658734a53b044c907c16b1bf13e1613082b49d87483c10a81af1bf512de48a80b9250e09cc14b828d1bfe37f4700807903524a740f980c5262a1e2425b87d7080e3b0c70686531f0a382ab66c285041e11fc2518497093a1a1c7078e0d1c16101c06388530ab612ea1e5c5dd07ea5b341e5521b8bb2) (q (ReplayFast.packedGroup 6 0x3b0c0528e030352028c0f985e11c22492c6aa80b7003e00748c587e7045208c4124864903c2113c2d685cd1c16381c1b4843107d200b41c9424384161cd46aa40a58152016470982991bfa014406d8df70536381414a8dff05ea06a41478e0124de10e405b80770146033c00f87832342462c3ae9187046204e424486490485016621c80a901b637dc03b80df01ba028c0528e0105120a2c6ff8dfd0ac61e0c02c85d92312218c6aa820f1c2217f42fd8e088bfb37f4028849123d2429c06189951c1901662b1878301520294700828b1bfa014406d8df7051a38141448dff05ea06a406e8311087201dc051875f23d217f470485e52622218c7018d55018601646fc811d138517f605480a51c020a2c6fe80510872036c6fb80770146158c3af91e9214e38341468e05051237fc17a80dd062219e405b801f07be140479984111c1e384438685df1849158e06d8df701520294700828d1c0a0a246ff82f5051637f40d48439016e028c067801f23161d7411881390c92194c121c525089e382a052c0df01ba00741218dfd014a382430181fe814b090c6fe926f0ac6355400e80dd01be17f406d8df701ba037c051801d014a07fa2fec2171c2207fc2fe966a8ac7004439a42438022090c105921d041a355490b8e08848749bc21c80a9016e036c6fb80770146007c2b18e0f092618246aa82431c121d442ec85df2e520f7a3a8d2411bf2014493791bd0f5e1a046ff82930c1b22347024243a4de17949a78dfb23ea090c70646098872014406d8df700ee028c8c39183237a45343048e090bca4c6498846098872036c6fb8077014602a405b80df01ba007c2b383e1219e102470845678ea24864b9d85d9005a38441e18e068ac71d7c028926f087202a406d8df700ee028c8de87af229a158c70285671aaa49044468df88acf10e402880db1bee01dc05191870a0238241f9918c8ac70a4c6ff81a92622183221cc0a9016e036c6fb80a3002e026c0b2815d02c6383c6fc8e0522fe49049dc82971c2635547008dfd0416140470483f3276102a600b81810172159c70280a91bfa014406d8df700ee0374051801708fe18242b184390ec238243b28e132562129c2508a851c191d9690e8e011c060c3c7f34761887202a46fe86090ac637fc0d4847f0ace381402880db1bee01dc05180cf094612742528e0f1c16384c0b285290ca61d6c3b0880105e6222c9358d550416380c7f38e00887302a46fe86090ac637fc2b38e0501b637dc06f87651c12128c24e84a51c1e15147058e1302ca14a43298439150d1d963b28e0d015237f430485631bfe11fc02880db1bee01dc05187991c26129c2508a859c1e382c0b297148f3306a423f80db1bee028c98885e50f121a043fc81650f32383c1b4849f1c151d9630485631bfe11fc2b38e05015237f406d8df70146005c24b92b1093238247098e0f0bca059434046098ace38140548dfd01b6037c85386091c1a384c24b8499092a38242a28765150a355406280c31c0226564ca8df8950b37dc8538e0d092a382c24c8e0f0a52125c7098a85201e184a542cdfd214e383424b8e090bca2a123b2d21d1b2638022b1c2ab08fe159c70280a91bfa014406d8df700ee028c92691bd230e1d6c8b1914d230620042b18e130eca127424a8e091c1a17943cc800b26224874700951305711e6623f83eb078d1d9606d8df700ee028c23f80a91bfa014492691630eb620042b18e13230e460c2b38e05019e00747058439048e0bcc97c8e0f094638242f283691ba60f1a21cce0b1c2611fc03b80a300a21d6c4009187233e46f44198649217e10e42948e0f094638242f28682887311fc00f8011087210dc1b4836708a2382470383b307c2103c2068d551c22320410780648ac711fc067801d094a129c2508e091c1e382c29492f906d2158a2b3c0a91bfa014406d8df700ee037405180cf003a0c4c0b185670c121e648b18ab308fe129425384a10eb638247078e0b100214a497c836905ea1d9421c4ab3802e060405c4831992e2aca3ccc5670c12036c6fb8163015237f402880770146005c0c0924d08fe02e2304c0170302429c05c849b1c19159e06d8df7015237f400b81811c26182485380b91c1a125c24c84951c12383c70585290acd1d9632486051bfd159e96a97330acd182670980db1bee058c0548dfd00a201dc05186090ebe49348c388312306040c3b28e0929064b4c70383e12be20bda3b2c0db1bee058c00f801703021404707870d0ace4b2c29285291c1a382c76a95572139182637585d91c26036c6fb8163062602a46fe805100ee037c06e80a3019e007c008801d0d9216842cc86051bfe0c440d482f50c1208a411882490ca6382c3af924d0d02458c09c81e10a4a37ec86181cd1c1e1c843868c208ebf124c2488e0f0c1b1404704460980ee028c06787992316458c8f48139092212342928e0921d2382a302c30b048d180e302860d0d91158e21c82f32e3d02960528e130922176403b86eb0d9217cc70883f505561caa051c0a304e602a600e81fa814b180c30440a384e6005c0c080b91bfa0a0c7028273030202941a182851c26128470584a51c120da42538e0f2272383413e8dff04ee38041418e050152028c05080cf003e004400b82f329ee0c146fb852925f21d7c3b29183100210e49c086491c0e) (ReplayFast.packedGroup 6 0x37fc1e68e07078610e605b82b8879b194c255848d005a0fec77193090b5a1902188c2091bfa0594708809d0fe6384c14281810822383418892330a0237fc70780790abd0c46251849d1c1e382c03d855e813b08246fe85d902ca38443b28d55013a3adc15a8e13016e09cc14485e51bfe38241e18e07005a0c441ef91d906c6382c1e684b31c190f3624687651aaa429c1fd97028623059470887651aaa0f842088e0d214e121c94f82e3a30a10e204ec2091bfa059470882b106223834171809d1c120f346ff807904fa34ec2afc40d1c0e0f843b28d5518f2157a1e6c18107a648ca04ec2e307c205941048dfd05620c4470690a7049217643b28d550bca120c04e8e131c1e0f349af87351bfe4cd41308e0b1bf6081c015923d00c11cd670790a70eca3554027807904fa06a4a898e052786059c34c91bd0c9247421e6ce0d09060f84853824902ca38443b28d550b5a0cac6fd85cd04c2381c6ff836500f2544c702937125990b8e0b282091bfa0ac41888e0d0492176470887651aaa191432085ad05c638242f283ef013a384c1958dfb04c2544c9e1909f0d3212843a0432b840e069401592fd03ae1dfc3a242e382ca38442ec8645041237f41888e0d0302476417184a306561294709432b9c1e382c240807b214e0d143b28d55009e19e414294712a2638143868167237a1f5419581ef15550b8e17180b886231764708818101be384c2f28e09092e491420882e380360f7a104c5d9273505960b285d90412059448a81810bbe17847098e09051e4a620b2c7651aaa059410782152e5a37f20b2c7351c261d946aa818105c637f40b292331bfe0f348c4915f0e7a214c3b284091aa90b8e4e487351c2624543b28d5500b2060491683dd1c120fd41718e0d092a382c1b483110ff21d1c8df8dfb00565c9403142e3a14e0b8cb9649c993920822171c7651aaa0fd4015847f05c5272639a8e130eca35540c0828502ca48cc6ff83cd2312457c39e89c91c12124454249c98eca3554b9387651aaa214e03283c182160f020b2c285122a1d946aa8181016e11fc4e48a851c124914251849d1c1a383c705840710a6541c0b28167035237dc7028dff060a4afc0d28dfa950b0fd439249c98eca0f3239ac91503020a3c05c8181122a46c470687651aaa128470584a51c12487c3fc8747080e429c39a8dfd2e5e1d946aa802b2e591cd63b28d5500b206041078734938700fc034499580460dac1b98e071c160fe499148639c023e146fd4831856a09243084799ae62382a3bac4a11e551d9670180590302047c08447639c1237f43b28dfb0ec6384c69c80091aaa3844989920e8ecb09dc02990a708fe47d470984a1094e382c707807b06d20fac8ad8059030205846fc92411aaa58ac3fc87470e691d8e14f92b32ca11d8614f8e130942382c2538e0f07d60da403d8053214e11fc0d781b71bf637fc13a972122b51d7e700926f094a12747098e0b03fa06bc0db8dfb1bfe084c95041bb837659323aec9c903fd1d46105926f00b206048cf8735ae4a0192319c27b24de0fcc9cb8dfd243a4ec2306c3f307fe38247038497078518262cd85d48ac700ac93780610e7a468c2b146039bfe057cb8e4563830209ec93993b11bfe58b46fe44c986ee175206fc49b1c2206043a88e111c06158c70087350eba355413b80510c0637e4937849b0302044c30480650e861d143bc87af01be105c703802d0992223470280b90c1a01fc0ae8df68c1b126c0c080b90c6602a48b344c98536183206fd26f0936060426488ab0af602e414d8e0502be037a3aec41d0ee91cd624d81810e6a37f410591df1aa91d466fe8735853217e4974460987fe0fcc7038e090bee0f0a301c059095917f61b58c6c8ac7384424d8563096617e46fe900f1aaa17641f084171c0e00b470190a5257237e4702918505061cf494e915f2cb637ea2b1c28f1c22126c0c092e91bfa380c8528df9056a12cc1f0841d082e355470380c3022600b402f929d246609ba259c4c5089f153c2644439a9ca37e21e6cd55018637e4b8d83c180b2060408440a38cf2060414b80a31bfe0f0470485ff03fa00640dd92451c19028e24682030fde17642ff80a31c110f0614b83690fde468c2468653078249cc6fd96fd25ad0f0624683690fde3804b7e939a872705246fb431187ea49c2121c1812c5a37fc3a287af0e7a1fec0278915017248b414c82971c02384c702926f042e123478c875906423af2114c161259d07ce2bf80df868e0642067c46b098d02a602c8019001e006c04189151c1638442448e090bee104498340a5a43e382a051c3690799016605180cf003e036c06e80df1bee01dc054843900b2384c147829b052a0a647008e051bfe37f493782f500a2029470485011c1e20c470592f909164562052c0a900b2384c14c8dfd014a0a546ff81a9014600441478e01048607cc2f08e1100a2036c6fb829b1c0a0bd493780dd062210e403b80df019e0074761839302721d8c8b191f3249a08a424782491c1e078428191948727004405480591c260a646fe828f1c02090c14a8dff014a380c0d480a303e6492c6aa805124de10e406d8df700ee14941c9873f23d2122424183c11c163834942908f09650e4e29280a900b2384c147829b01ba036c14a83111bee38146ff82f50022380414c8dfd0486))) (q (ReplayFast.packedGroup 6 0x15e4118937d0a4a002c4458e0a815709cc14c8e13052e38143b28d5524de12442498e091c1e10442058e111c0e37c43a287af111a0ab46fc8345077901863b28d5524de0f8402c86490ca6382c42a8e07005a01843a287af014b223470184ad1bf1028e015821100c21d143d782a8813b006c1488dff0532384c02b926f0eca355404e8e11042e028c6fd80ab0552192432987ad1c16467c42a8df11c0d028e02b809d1c221d946aa821700b206bc05196431c0e100453140a3835e015c3b28d55042e006c1488dff0532384c13980b7015e01647058653048637c4703804b00460dac1b88e090cd60fd4530409d80360a446ff82991c26015c04e8e090bfe3b548ec83771c1619ac32993971bfe0a7c3b28d551bf609ac10880a2813b006c1488dff00f20a5c70282991c2609cc02b926f0eca35540278491013a0294705885506da11a484786492c420ecc7ac804b237a37ec8f99272814b006c1488dff0532384c329809d016e015c3b28d55033e02946fd82f70ac5067e3b28d55042237ec052c1af24e902763b28d551c0e0fa404e801b052237fc02b829f272e28346fd409d80360a647098491052202dc02b926f0eca35542ec85f303f2029470587551c0e00b41b283e9013a399a052ce131bfe0a7c3b28d550856194c335809d14c20fa470392751bf609ac051c24b142d02763b28d55042237ec7019275227e381a00dc0570eca35540c0809d1c1a45d4705801b1c1207dc051401b813a38340c084970172006c48a8e110bfe104476a40a3813a383402b87651aaa06040518e0f093258b405c8dff122a037c7098653014a0f842b18dfb25ae4c0c45940a58eca35541f988aa81471d946aa83f3091201ec04e8e0d00ae49bc3b28d55014a384406f8e1304f6028c39592190bb200ac96b8dfa81471d946aa80590302059c70280a302121cf40858064814b015c93787651aaa060448a80b90936384c2ee827b0556421204ec057053e060404e8e11122a02e4052875f1c1200243b081fc814b1d946aa8e11080e015c10b80a51c120f5453140a58bb211fc3b28d55080e015c10b926f0302002470984a709421a347078e0b243e1fdc8c187f90f5e202c3a392f5111e59f42bd8df90216067c1a2965d055e37fc124879a813b015c3b28d55013a382405285d90bf2384c13d8165037607de108927e837749bc3b28d5504120094002802d005621fc7038dfb0fee17340d787af240a07820b2c7651aaa1cf43f7928a814b02747048057053e1d946aa818125ae37ec015821104121d143d7971103fa1d84974409d8bfe06ec2ff8181094a4ba202bce0102ca384405280571bfa17fc9cd40578516383470081810c06015c24384811c26382c14780830171015e3018e031c02060402b8e13051e1fcc05c806b06a2414202bce0105c637fc13e828b1c1a429c3b28d55009e015c03c875b106a180c0528181013a382c04180b9051a381428093531c1d0276700809d05c637fc13e828b1c1a429c3b28d55009e015c03c9187234207dc8de91f30eb61f5c0d483c70ca60a343448231064a381202bce030516383485380568c070b8c6ff81a904fa1d946aa8e03051638348538e01014a013c05b847f093a12947058e1300ae0f1e03c91bd23e620c2171c7651aaa0b8c103886285c70a2c70690a71c02029404e81811c060f1c91982e308fe12742528dfb1c16384c0d2807b050a015c0f343c79c060a2c70690a71c02029404e81651c221d946aa804f030237fc03c827d231246848a68603078e02e423f805723790f1e6ff808311620f1c70546039bfe01e485387651aaa013c147828d1c26381402b9320878f17c42fb866b1c26194c45942e39f0a3802145ce0102ca38440528497082212ca052c09d02ca384470480a50516037c70986030966105c70383650eca355420b8e07005a0f8424883c70ff21d1c17146038efe0594708828b014a38243b28d550c22382c3aa8e0707d238240b28e11014a0a2c3088e0b0eaa381c1b280df1c26124404e87651aaa013c1e391831b261cd415c8e051bf20a2406186028eab105cb9c4735851606049538e028c2338240b2828b01be384c248809d06d20bdc1e387f123160ae415d8289049237fc0d4861085ef1d9417b428b814a0604b8b8e09013a1d946aa8e0d0e6a382c853828b0eaa37f2145c0a503020a2c4b3477fa3aa37f23aac27d055641d239ace091c1a120c3b28d5507de429c052809d009e1cd43aa8dff0572380c1468e0500ae376cb8e4755830248ca39ac0a50302020c9168dfd1c121cd47958e128e6b120c3b28d5507de429c04e804f00b20604142877f040e37ec701835706a237e4702815f1f0a37fc94f971d23060f1c002972500bd029670480b7057248a423f809d02ca1d946aa87351bfa53946fc80c30faa38343aa8e13094e12840528e0f1c16460c03d92cd2a2638123aac7651aaa0a143bf82071bf6380c1308dff00ae1d5483a87988fab1d946aa94e51bf2030c23f80b70162013c0c080df2486125489c8e131c1e382c0b0807b22f91dfe3b28d55214e21c2052c7651aaa037c25080a51c191cd69148311acaa46fc137420987de4bf204ec2091bfa02743f98e130bca382418887351c1a125c2594735813a4f2c0b28e11013a1fcc70982091bfa179470485d90622476470587651aaa) (q (ReplayFast.packedGroup 6 0x4db214cc6af21050a4611082f8851724ec2e0424fab124bc46744243803e005407c423181da03ac5aa42178106127c961406180c2394c720824b1c9d08260758b7883f332943398cec83ef05a40cd41f5999a19920f9d4670b2e216a0f8c5a10b3618f20f3c67728c506ee33b808b28c906a612d919305a5067e35e90b28303431ca6a4165863e2d2209bca951a1504c611d866881bf10fc33440ab9b223c5c1038f0e815312140b3883a814f0a6c96240a381aa050a04ec9b1137a0c7c19289be80c301847fb824f1f510186129824d1f390166065831680af0d9c94b40258a7e4ad464c401b8d321a8425086688013098c96040038036000c706809d00c2382402b80091bfa09dc3b28d55041649bc02c8181014e37fc04080a31c0e00b41fd802524321cf43a2807b000e457c41687af1c1607c424e92870172381414a8e131c064eec256831f2e45028e0538dff0102000c706809d00c2382402b80091bfa09dc3b28d5524de013c0c0836b0146461c03d8e0b093a4a1c05c8e05052a384cb8780611c1201ec705849d001237f41e189790bbe3842051c0a71bfe02040018e0d00c238240c080a301520f7c94380b91c0a0a54b8740a98eca3554027805724de00246fe827700c2382424e8e0b0416128c70792cf0f520ab41a280b7030202a470280ab0e160d02055c057001237f413b926f0eca3554027809d00c2382424e8e0b00f61d6c41a80031c1a128c9658e0e8153015c0048dfd04ee49bc3b28d55009e02740308e09093a382c03d875b106a128c70780031c1a12949a98e12814f000c706809d00c2382402b80091bfa09dc3b28d55041649bc027818100f206a434092d9230e17648f98833233e0094703836b0146476498283df1c16384c05b8653228a08c4342834506323efc70240a38eca355402b80091bfa0f843a84025805a0fec97e4003813a01847048057001237f413b87651aaa082c937804f0302125c00180df122a02e414a8dff00f200948c38681233e17646f890991c0d009600180611c12125c0c080df122a02e414d80a68007018470487651aaa015c0048dfd041649bc05485d92132381c01680030ffe467c1e0805c8007028c0308e09092e02a42ec83df06c600947058e130302000c05392871bfe194c04e9239086902a60128e0b1c26018470484970302028c00180a7250e37fc32980091bfa06a404e805704ee1d946aa820b00b246243c1918b0ffa08c417984c508a210dc29281370725000e0128e0b00f6000c02b80091bfa09dc93780251c1601ec3b28d55013a384c0308e09092e082c2b380a91c2217643064003813a015c0048dfd04ee1d946aa820b24de013c02c818103ce000cb92916681530094705807b1c2601847048497013a015c0048dfd04ee1d946aa820b24de013c0c085df096e381405389311e3207d418f87a90eb1029e0538e0481470094705807b1c2601847048497013a015c0048dfd04ee1d946aa820b24de06041f084110ea2159c70887ad10c2177c25b87590d0e0c8470240259c2602740308e0900ae00246fe82770eca3554105926f0146381401291d907c210447088131014f14040b38e0e804b018470483d7001206040308e0922ea015c14f8e1301460a741b98083092e016486884fd0a024b6c3908023004a028c70280611c12027402b926f001237f413b85011c1e1c340b387651aaa082c02783c1117a459a051c0611c12125c04e87651aaa015c0048dfd0416060494384b71bfe384420891d90bb21d548c48e0722be00b439e83ff2509027602c81810212029c0308e090eca355402b80091bfa49bc08585011c1e12142498e0d1c26037c054840925621d4470287771c0604740f98df880c302740048dfd00c23834051805704ee1d946aa820b24de0fcc39240a5892a1d52051c5e501450276244809d1c15028e2f080df1c2502760308e0d0eca35540c0917507e601847068057001237f413b87651aaa082c93793b11c26037c14a85e11bfe46243c4915f0ff21cf41e48005250901861dd8057001237f43b28d550416060469c87631c2601846ff8081275501860048dfd00f2120c3b28d5507de015c13b820b24de013c772801b80ae49bc155400980ae49bc3b28d55009e006c13982990522384c6ff807900c23834243809d1c120fbc00480a31c2237ec0d780a50bb249d43e887171c0d02963b28d5500ae49bc00d82911bfe0184706809d1c120fbc05193971bf5027604e80611c1a006c1488dff0532384c05b87651aaa0294b1985ff1c0e47641e68e0a814b027402b80611c1a1d946aa8e11042e101c531409d80360a64709805700c2383424382911bfe01e414b8e0504e602bc93787651aaa0f840518dfb035e02740558e09014a38440b28e0f07ae1d720b2c7651aaa013c02c8167214220ec0128807132902ae05585d9272d02ae0048e1102ca06ea04ec7651aaa015c00d8273052237fc0308e0d00f2085c70880a51c12067c04e40a58bfe157c3ae8e0e813b1d9403083bb0841018600d82911bfe0a64709805724de1d946aa809d07c2028c6fd8061042e38447018411082e3824703913f0c65018613982991c260a446ff82971c0a018405b8059015607dc3d480a483ef01e493787651aaa013c0c091a30fc61fec41d82790d0a059c0b18df90e160c9c7078df70b16) (ReplayFast.packedGroup 6 0x538c9f6521fa1f60b8290ec59f035e17421dcd1c10772564a70bc03b00d928aea548a2a923f385c48f521ba436053c0a68e92a437000c0a58e389d0b01fc9ea4e179d0a05440a58e16a42f39740a88f6ea41f483cac78c8b0c5e2a6a907cc992d022aa2903cd132822332a902c08b000547d68fa855126820eca8fad341076947ce38c83429f2700f47c9806c9c4b01d403d8e24a3bf1b2429ec53d093e0de28e2c663238908a62c08228a3ab194c55951d185462c228b0c32517e13e4e9cb8f9322c24e5a8e4cc6f09ed458601e9160a38b4f1c13644e78d92139627384e500453e4e7c981af235300f40f185992cb145860d791609f27106c7c951a798aa561462f4f93a4b206bc9cb840f007a078c2e593789f07121c25d4f559f263e0c2f28f54a343166c706ce0d0f11464e9c795f50ba9463623d8e90a31304c42509000a2fb010c0f15175ac0233528afcc330316320a8adc5a9047219928acc23b04d9453636880f326b9451604093ac84531204065822924bd0c0e0b983032ce544fe24d84b2a2730d6405383609fef164c0e78ff6a243445c26c866925b654f463751178b4e16a4637510586620c22877d48514622aee0e681cf157543a601f83b6a18701ac05c50a7846203cc4d650a58e3604b438e50a18d620b52849ca3b148a142c51c50858faa34d25a4cb49246a58aa841d1c5043d420611d962085c719d415181cd05c541d633a867315c9414e0e793370c4252f2807c4a125fd3fde31085c09fcf070c3da4fbfa72a0e843224fa98db6155c88e4b37862a1d663ac834a8ff704d43fd96010afe54543d84b298e021c0c5944723862a1c8c9924b23966e04d45914f9d823a06827ccc6cd27993d660ba81449e9324d488b8dfa8f8f0c543e38dfa9e7b0c545e24f33abbe0ae2795c6d922613c66365934697f3310c5fc45f3863217ca5adc16d2d4d2d3e5ad850b169d3c5e00796769e1f1b5c31286f09dcb03cc5db4ee38c6e4d02761ccdd0cde328275ec6452729399e1bf86089cc7165caad4e5387421822727c4a1088d390618a8902913705b429f46ad905620a43e7889b0d5909ae03e826a9c3b19bc5a64e13803e005407f4e1197fa19cc60e4e0f849e44c23fdc13501e61fea706c68f1bdd382e63195329c1304d4a9b90d68a5f14bcb3045f3826a17ca703cb0d01e62e025abd0f32be9279e2aa9006935f26bc07680eb16ad26be4f380f3135d3816591886b161d380e249827b02c2061c8434e018e060c548c84de38632378a356c6ad2bc137fe36b8e1c841308245014dfd8f920bfa6fdc3152cc137e6a188b789bef062cae649bf839e26fa6f8c0f325cd01a603484248ff757fc3fd4de3863e2e126edcc071ba703cc5974d998baa10342e84d95a7a61daa6c9cbd50cda2f7a13fc28304fe3ef26c8d3bd1a253556249926c9a77052cae64d3990d62c72617d46919b12fbe5f78c2e9a171b04363973c992f15d47314c81864a503263cc32510cd31be07a80f7004531b68289104886f034c21b4c3781965c221f6c3ed2871235631588d4984b121caba4b4989124cea559c4532e551dd60418774952f1684b514a9581765992542c0272d31285e37e945c941b1bf4a5249e9866e53aa4e4c3e326e526fe336932c937b0dcca4f46b18d9e1ac20dbc1b72a1519463368650936319d49d249958666550a4b3c6630cd212949d5496383be47c40f149318d961b445b142a788160a9a467c047225922f624a97389167150486148b1852a19847cc43e787ce5c2a455c8ab07e60fac1f28de4915722ac1ff83f71bd122ae82984051bc1223614b8200911729ec3158cd290ff1f0416e48718dd21c74a39850706665552431c6df2c290c1e183943b29ed21860c58fea90b703dc1d284f690a716648a3484d8dd60f5ca12483587ae1bac26c85069063164caad47fb81e6054a3fbc13519fd1f56695867b1a5d097e045908104bd1f460e581cd16d51eb63458dee8f531b343678c6e8f4f037416747998cee217a3c4c6690cc61e0e14a86a08eff01e48d347779d4a4e3a1bad6f506e91d96069959c8ec7080414b8308838308f40e0476186621a2c887475fa8f6489a3aec6e123ed180e301871c8eb3448416e47558db21d4636591c88e8b0cc430194e88e6b070c836472b839e16fa148c77b0cca0c4c14847258e060b144374717909a556a2dfc6d110261c2442187bb0b7d1a2633a81d3107e1ecc2dfd6d70b7d16462c886a912c61992343d0c105d11a16ab58c73070e32822fcc5f92c091a06373856f0c671a5438c46118742175a306c61d0dae465a301c35b06b204b438d45f3a266159e44a87c9104a560417d4057891a015a2b1cde508ae378a017c027005e00c46d6455f8dce1c7229fd2070e39027e3f8873f078a027c02f44b7a13a0f5421044378232039cb538108872b0c541928c36842b08542dc806326620e521eac495088d0f36245857f0ac10f262bf811313d10f1e027820b04ee459a1e0c7330d5e16f21dec23b2dda510a1c9d6152daa556a1b1c04101250c9e334826f09424c02012c025064e18a454b4327ab223482190c1cf05160b6218bc317064236641038f48864308441028d96862f3cf46ca820b1e75078600e801103c10bde01e806e85c71e9c2df42af847609ba156c66d119d0aae368908a85530cc4aac429d871a)))) (q (q (ReplayFast.packedGroup 6 0x1bf437f8d30a7ab5b14ab68ccaa7a72d345ba843116c14f3653193c78a1e29f29dec62516094eee3128d2ca74b00849d253ada75a4e029d8cf730bad4eb631293ab9a1a142c66d53a5803e00549b85381a70229f2838d07114314e062858a90a6fb02dc26346238c46298c3128c908c4718bc3118aa094e729cc50e537b9a6219bc65e52078a2a481a9b9c2610e8107d610181f4a6e3245430d8f7326bf41342e74ccd87464d7a0fec1fd199a44424f8c183031627c29b6d46104d94d7e30d95ef122a173c361859f23914d4e48a861b0bae17441d6904ca68f1b14aec85d0a67702d40ce53358cde10c4a354c518ce6217a52bcc510c4a295a60dc70318354cc645096f8a65b0e94214803b09ed4c8e14f8c9e98b32a043158cd880d30044794806894bf297c3158c58993f09a48be826c9117327c445425f8cee097a8eed04324ce477234bc6970d2a02e2990c6fd1105347e37e86ff1a3d306e37f8c1aa6335a24989c3d72d614c4666a850b1a0d2e9e9078ba6a61313842d14ba797460ee45d388750f66322c5a382bf05a6073c5315307a9ee25ea2b3c3252bee155c09a8566a5fb111433149039206326297cc5570e2537e62ab8fea9207483c4814c43864a04d443585b710d9240e48183b917ee2e8c64d8325174e21d43e496610a92310a435c13510d5310e09a8c7a920732646398bf71886322c5d1832525f237e40798902a5f32fdc6218ba3058a1b545a392e381e644c2621c3b9193521ae3e2919b10d52fe62958874974f1bc489286d9174d2fae346868f01710e565fc8b8917f20e545f54bf997f20c546218ba6a04b09b4862917c9ff31b34485460d857e183274ac37f01ca4672632d2e30a651d863748ff887732e8c1dc902518ca1d7464589d51d2a320c0c28b4701d624dc3dc876f02a643042a492cb0c3631ec53181352aca2fdc3b08c92a4c70b34ace4c6598ca0ddc64c92631745453eb4a871a98cb0ee42a88c64a04b30cc8a7934d0c360ee41bb8c8b168e298c812872aa2bf0dfc8ce514f968e3264645915f0772483cb5b8ae125fa320c983914f25d232445d186d725f22ad2983d6ab14c54bf61bb92f1204a1d4297cc1c323a60a7c9bb515fa2be30ca912c4d90b45457e74a83b917ee457c912854918f5489609a87c7174540962a892249cb31b9c345872098cb4be49128c649caf15d405c4b498a522d226f6c3552149359697e8d6508ae114c72b4d65a04a117472c45638ac637b4229845d1ac94bf672d903508b2409a38fc5710d3a1c7a319c6e90aea18ca0a4d5d52d4e052291acbed07653fde15c82689d2b15341dc47d38dd20bb43a247ab8fa6050c16687aa927724ec7fb49a9839a4e7415188470f2248d23d4c6792ab50ee663983b90f520ddc6458b4701e626a474a914f244a152c9748c7b1922133ca408ba2935303cc1bb8733220224d45d140ed81e603b44d4527d8b4e54fa931d20f0ea948963398c68a29f19b46494e958cea2b821dcc3b90a9631cc1dc8573244a42b4912926311fe4f0c8a784cb075e0d4c07e8e951905498e91283b90ae64f0c37081770a7d4896639914f282232628a7c547077144ee373868120b93cb60e78593057e51fc9fa4c7589f259d2123c2472d260a4c38d47578b421d5a1dccc731e5a31d41dc854f2a6a320a796cc7317ee31ec6198b4701e604d47a48ba298eb31cc64c83b90a9e50421dccc69077231ea638c0dd23550ee66458c7518e231ccaa783b898e331c464943b9871a10c49129545077131d66348c7318e24aa43d4837717ee322c63d8c931932165421884cf071a4f344d38f7b0dde498a638cc7518e24b2c37096a90b42038c0ba927d0d9131d663a853d0f5a4b2c638cc710c8e3226b58909d0f5931c6634802525f232246384c8d826a022c0ab453d8d7e0de429e913a9913009497c87a919160e341bb94cb192131d663a8c890b421eb484e914e991331a46398c8d18eb31d437385a10d161eb438d909d2d6931d6634802525f23224638cc7118ea1b5c97e4c898c7a00941d78c89071a3cb463d813517ed322697c80251911453e370868b286e5ab48874c8d98f61ea42678bf7191632442c98377269a186c5d1829d058a1b7c8a74c8986ee323464493018dae1d4297ec3770ea14be63398c8aa5ab08eca578130a59f025496f80430c110dde37e8c9b06ee1bfc6494a558c8a46021bbd2d50ae64b54967927709be1ba49c896e50e3a4764982837714a94bd62e386c8a5d31a2cb0d52e7866e1a4c38d52d98ada49da96ac70118f549de3459276a5a715cc9e152cf8e062fda966c6e70abe1c64189867905f21adc32b52cb8c824d32962c3050289158e2b18d60a58736e42f28de09f030fa47f04ead86ca0e4274ec673253d1936337864c9aeb3ab46ba82071d3935a61f48f80933326640a88d68a56b120c1e252b38a4a111a953c3152bce41ba950c5e51f454a7e38087329e570afc795529d8b260c824b6c67112d94326339859321914a6618a834aa52f1684945c68b28294a1611e830e8e8b0cc48288744a50757f430143ed87da37d4b099060a4ff1b5c36c8a3e9bd71b1436086c70c2a5534ab94d0b8cc619a414a9674910f0a4c68543ed910e0fb46f5526f8f825842935c3a10b9d497e0e18610a49b1ac416a86b30d724ffa925c63b0de948d6310906ca45b) (q (ReplayFast.packedGroup 6 0x531c442880509562b345d68bdf0116118c218854917890bae55382ea96ff1b2c5bf902b156e2d345b58c2116a940ae36587090f76221440c82bf28da40ac0e985b9227739c45764b7f97aa1b2c5668b7f18422eb2822d10715fd0bae7b886ed24ca0afc03494c7205618aca5d8a1880d3137448a806905d612fc82295fd132e16342c3960306b9411626e904505d6186c2a684c127ea4074a1b942508ea0afc471943888eb11d4521504589ba0bac25f8069122a4114afe8e5ea08b0bac2a68aa709ba0bac26092a90dda49947b882bf205618ac4718a7ca057238c66a4f7197aa3d6e3158a42932f12fcafe913b0ae2581c83e42eb89ba186c175901d275a333426c8551234a067c3b2861387a6131a175c6ed08c20bac3098a2e85d71374230855126fa1bb48db82eb145d184e2a88633098d1186988862b27010bae1eb86eb0c364de430986c325f506de24c849b23e501a60db854d036e154437681b709ba186c9be806918c64e2c66681ff28620bac0d0899705723d2c7ad820d133e14645484069a6fa06dc03484ab1ee21bb487092a90d961ba42a48cf30e662214880880520561874acb8d2717b633d4a3684310b721182815c6cb10be1f6c6838c55223e0c4c8a7501b922a186c6f593849ee306dc682c4dd106a126426341b780d212ac26e8d05098206dc2dad409275906de0db84dd27ca4c442da866d1e4333742858d109a0b01a46828e7b922a297a682c6ed05d201a4255861b26fa0ae46828c6303f6137430d93810c4a417c643841923524eaa682c6ed09ba28bc95493e50b692d9672f90452251297e72f92b122511a7e5e3850b176516d637784dd0d96557c98885b50d3e2946a948b668d3f1ccc8809521057e51b42d7873b099a13aca398c41199615549fd45b596fe142c5e6413799a6142c682406989ba01a409b84c10aa24eb223ac62517b506de9d5861d262104de034869909ba1bb430d8137145e50c41748c6303fe1534666937d0342265c15c8f711e963d6c106922e826f01a4a1293ad0a8e01a4a1b86ed145e186c63186cb122a33ec38487bb026e0dfc2e785d70d8a16740e181db11de0b64a3680231c0e041c08195d723fd04de26e86ed00d228bc30d81372d2210642e78587281d04de376806909ba186c5178c6303fe0ba42c6813701fa06dcb6395d712b506de34c902b1b9e3f24107922e826f245430d81291cf64e3c9d8406980d2154426e80690c36136437583d70a9a4df48db956280d31bb417484dd0c360f5c80e8aa700d212f42608b65067a294409b847514be406c2da931080d3186c26e901d07ae1bac79081b7097e01a4ace86c30d3e4de20dbc61b09ba06dc80ec3d718c61664a928e1a9e43137408583d70dda0ba42ec83e10d96186c9328aa7255206dc2bd84bf16ca0cf452888850e12217c80e88190f7621d4790841920364e4c3fa88210a3a13bca3a94349e430f5cac696c91e5257d42a3888b9caa051c763814f1e4106de26e83d70c364df444591b726f6184cabd81b703f539ee069812896cb186c6f58b65240639ea5b2c9150c3655ec5b280b8a8fb0afc5c25467ac322f32a2bc1770e394dee1eb810526f52f4636c86d717a1511600f80112a0a53e4119813b01714dee6f58177260f575c1854e7baae6184cb2a8da491172a9c26e813714be222c2859457151e18ac6824cf38e021bfc675861d19e5386671185e11c0b5a0c70c8e7b1df1293638186ff1499333e2858c0496471b64a3e4a599646381252bca570c3a18ac52c4bb59792142c5da4c59803e1386270959c97eb245430d83d709be37aca228bf498430e348834a5f94a2186c62c88890cf215544264a5197de30843158a5f14a20c545234c598d961b544418c21999e18ac5f74137826e142c62c4a5194a218ac61051c5a976152467d4be38dfa1bfc5f14e1b8dd6386a817c7bb1a8e1c226f4c9150c3613641eb885b18cf37ac5fac1030b452e8615f80f3071a4282553c6fd0dfe2a9c68f4b7faade2eca26ec4dd0c452b7e9b6826893830afc47144dd922a2fd456f8c670c361664af793dd0a9a4c1c5fa8adf18ce166430d8c632bde24549ee84dd0046270437395aa9383319ca7e861b0b3217440e18bf5238a40bc1bb86cb16fe51b43dd870926f6186c56f8c670b3217440e194fd28da1ec483b902f0db22fd49ee8c63122a57bc01184dd238a1bac08189c1064a1524388950f0cf237a25bfc37717422c445cc8b7f0cde23ba633d02f174f1bb45d34adf95be40bca3383770d961c243dd8c67038651b45a34c678c361bb49a08ba695bf40bc5d14add98ce2b743378ade98cf19c433b8c66a9031f1483b93b5063e15fc8c8502f97ea15348175363a5e256629a1c7f718591eae0ba87aaa38b1664a06502f8a2a54321f8c3f11bb137a6acf91bf28c247126f0d363268637841fc8de887eb56fc6ea83f5205d51ee36a871097eb2fd463994fd17ea324c5d182bf06ee238ca08866f278f153c6344bf58c5e4f1a4e0cbf50a322702a35c1c306fe174aa34c0fd0005519e649867115c1518e3d887bd21e951761c28caea887074c5cf543bac421d043488446a87329f43128cda93e338745ba4997932e18944f85437a9f628b2a18ca5b0c4a316aa12d4250c4a58f2a12cd270cde32d2a06c3a90b9d4ffe0e185d69a531bf437f8d28a7eb) (ReplayFast.packedGroup 6 0x21d43d992c4a5c7165c33d955a88c31b6401b86f110ea1ecc23086ff0a9a1d5498e8e1ca35b143c5a34c3b857e4b8a5a0c8412dc1118637f8461006e32dc3aa44618dfe00dc5a084610ea92d0601b86ff0eaa19bc65586ff187600dc36c86f110ea1ecc3aa866f0a2a46b49bc8b41156a24d48e981c301ca0a7c8ce937b9d2209c29bcd1a501ca24d470e4c3b8db200dc61d47a98b2e1ea28d6c6ff23594da637f8ec30ea94cb60e1945aa63b586476152ef8dda1912338c671156d4b7670e8750a54b3e949528c6ea0970c546fd814b20954b1659d9619188130ee37f8c3b0ea14a96165823725070c3c6d280a2a4bf3dcc2ea52578db21bfc3a8522f960e2752903c6ff0cda1d52901c2371bd135560f58d54a3e7073ca3651c78b3225ea8e2cf8b12d5407631b901ca38309bca138270955f5284a6281cd155d46de8e08bd4a14f43fca164231a14e08c44f24c3b8cde30ea8d6c03725521d5272bc5771cad31263378bac958719c43378ac28907165c24149cba866272c62451a9802e51128b3c6d12de544ee37689029f0703347c142998d4e0a62086c0cb0219438631b95269c3718dc70d50b382e64b120cfc63b033d323e1dc8c8e9c4b01dc71248878602221a822c6d1238d406e36892dc864f0c9c33243c18d9a0f021c9c6df07253e6e02791669ef71204b81478780a21e1a10ac02b04290f1e06283c683e719ec0f943cb89220f2a73dc07d2de127a605989e89ce319d4a5b42ad8dfe0ab214cc70505310f360b083cc84f3032413c405982c201622b2c48f0ac9120e368947e821b120c0864e51a0a25902477c70311dd26f637289bc9c9b4144b774de9a0a25412682c6eb07ae1364ace4cf38d2a4a0a5fac0370ea12dfe3769206960f143c28d89e494bf1d545e344e1803e0f6c270496d86720cdc952489b91361c72473c3d70dd613643b2919c8f371dec2ba95fc8e770cc48a746ef9846187460e460f949e18ac60e45b5a7762aaa133c267012916be5378625196913769de8a1889af1544954424b976e144c4dd406999aa18ac53e403789ae50dc034854d09ae00dc2d78b54806f137426b86ed24ca502401b861b169a548c80e8e1b2af22fd46de8ab70f36495c7c994c927a6022c7268f9b049639422d7c5131359135e034854d09ae01a4a1c84752c321eec2d7854f284916be03486cb0b6a1c222cac0f31a86238a26bc06909ba16542cc94090c36135c15f85b50b5e1b2c76187090f7651b40e185d08b5f16bc47145b58a8e557a2d7d409203a32da26bc4dd0b2a5024365861b176e2f7c5d686ff0cde46b426b45959ee216543158aa314fa1bfc33689c08b2b3dc415f806919aa346c37f88e30a9e4aa2175c3310abd01a601b84dd00d20bac1d1859509ba186c20f83d7286d1656175855100d2137417583a30b2a509430d85af0c1e2c1a2d7c4750b2b01a417584dd0c36239a175ca5100d213742da82eb27591186761850b1a2219bc65542eba7aa01a401b84dd0d96186cabc837f270240745fa8cb72abe22148228819039644ea034c6ed24ca118403485510dda43849548f21057e1b64b4286cb0b5e187469386ff0b2a5bcc39995210e761efc880854901d203bca368cf503920baa2d7c6ed21c24aa479082bf0db21b2c68c8d1b0b2e1bfcb7987c50f7e215c2a48ced086219542ef82e080d311842a892a908c213740348f710b5e4fd49f2955e8b5f0afc36c86cb0e665484880946d0b5e1cec26e80e5099a13dc30d8037265a18ac07583d72036040c4cf42eb8862134c7bd92ef05c20a049b4406988c2137468385191bd227e201bc0370a9a25b4a1b803700d212ac26e861b05d60e8c2a485512abe1b2c65b8b07110a2b345d68bdf178a2014045931c85d701a4377896d006e0bac36594c71e4215443748549057e4df4679885f229e1efc18982de92db00dc2a88d05006d239e2cc90b28c1f1524aaf403789ba00dc2608a5109ba00dc260806909ba186c473904524be118226bd14d28d639c2231cb170a162c5201bc2eb122a297c4738a5116fe01a465b82eb09561374365861b0f8a41143de81c30c1e2b9436c82bf2756593c15f8cb70e121eec44288052c325b8c6508aed19ba255c04581c7220e25b423183670862135c01b460f8b321b9c2e9840b0c1e126c2634b7f9cf62dfa790cbd50c3a2f6a73dce7b05d52dfe0348cb709562dfc473c6ff1e410bae473855105d6137447384c10b69411679086cb208a1c243dd946d15c94116a88902b8a16536a583c6cb2055239e1758b070a9233ec0348cb709561b2c4738ab7169a4f4c9d048e7a7ea13741d186cb0c3646942eb80e511cd40ae38482bf0f764ffc1694c21832e04a2583c4dd00d22c1c9fa8cb709561b2c4428805184240ac55b8b4d0116118c2a393d2a05732dc36593f50e121eec44288050f8a1ef42bd959907c20afca90946d2c9e08c4b0c96e315da255c650851d038e441c0458821006e118a610c805196e12ac5668bad17be022c23184310a8e2f12583cae514a24fd465b86cb0e121eecb0c8aed29aa4e02572cbcd154f142c5db42eb954e15441754aa785d601a455394c709561b2c442880515ca2adc5a6808b08c615249e94ae580d2531c3658aa7110a201417584ab18425484072854922be531c365902b238a2c1c572955115e940ae8228cae9843))) (q (ReplayFast.packedGroup 6 0x4a664ee867313f147be366943ca36f575c8f7830aa3331ba43489570981f1c043818c0ea2a71c043818c12a1c7338c2858d14a17710f43345089a0ea2bfc33b8caea0af19d469050339db206b2815d45d19a9404e21e874097c33bfc7fe486b90d62f826e5cdcb07fe10148094dcb9b960fdc6e35029a852007c226502793f20e244f24d3381164c6a552cd331aad2a2e5458aa49bcf1bac87187649bcb379c20483fd080637925c4d35526b22e22811d12909362d927fec5a11ff926664cc8d849d1b4a3cae84e799c46355c1f48e2100063a340a68e789ffb219498480229dc34bfc3c44ed79dae3b6c1f48ee09d1f0fec1f790109afb35f46c04e8d9d1a0fa47474fe58b4225ea7d9cd6f040a35c26f3cde707fe0fdc6fa4de79bce101482c4e05816a454a533ca91095e29ba532ca652c8a299a699c91f040e38124f9cfb313e533e6b2a85f92c4121ae4f08d331a3a30a44358cf89b9f373c6da4fe180960eca435c6cd10d52d465a88c929f6712bc4ee4f819b760f946dc4dbf9f0236fc1ff8fe09f0310141fb8db89bc31b143324dd1a70e358a6e7cfcb07de3f3a6e1c01b0cc9359e14a823e9ac7199433380831e6935860f78e049a77472c8b2835c987f11aca84428587fe0fcc811427d84fa0a141418ffc87c730fc1f14cc9839a36b2625c26129dd3116909819a87c70f8c6df4b119622320a1f1cdb907c636ea61fcc3f07f60fbc7ee4c3f9f023f92618c029004e000a5decd611ace0f8c6b14b9d9b8e0f8c6e44b99818606421f6cde107d92e269aa935095bb0ffc1f98dc304223eca1fccadd1712101c1fc8dce9713375c1fd902887eb0fd45c44b8fa6ae37541f58dd09713375c81d83ef20612a2e538843115152dfe31a90ba96a34fcc64d4aef84462bba58bc4af19752c465fb8c9b1746159c63d4af9816e4662579c28f0d392bae8198fd50bc2410256ed03b1baa10048134ad98f16087a561d41116fe31ca556c13519d92a9e1088f9a934f57a469d90d68d5719ccb22415582aa2f7c0aa86ab006e153c37f8c4926c61d42402d6ab21251aae0aa8bcd02aa2a9c2a886ab02aa2b92355c03702aa2b6437f880515861d443558aeb134e03942a491a5233a0dfc5568b990a2a2ea2556c6ff0d962c445648bbd0862079a4d3c6cb110a1dbc78c8b1716262b745564805806e055456c8af9100a2ea428a91a5173120162a486ff0d9619bc442875115e6201435591a5233a0dfc5888bbd0862523c4d34b118dfe1b2c3378885100a14548448b9c95f31bfc0728c4915e71d4478c86d7162e2c6c28a901d16212bae37f8b8f17162c3c28a866f1e322e2407291a495bb062ca464ad982aa2b6437f803715ba1a7c2318f990e563c642778a3895bb055437f8ad90d96204c4218037236e0dfc8ce80e51e322c7256cc66d0cde2eaa0aac15516ea00dc55a8add03961b6415f913115b22b8e0798a7a95b3153456c4add82aa2dd415f80370db22d448988ad901e640aa56cc15516a230c45ba86d9006e1bc443b82bf2262039443a87b328da070c56c8af315ba095457185512c32474c6644ae3806e474c5714add95f2142c57585511ba6145456e4af382aa2d445ba86d9006e1bc443a87b30eaa2bcca6a8c3f2c3229ea61fc6d902aa00dc37888750f662dd45a8875515e653543808a878a922a1a579caf915e6142c2a48aea95b31b2c56c8c4b0a1630fc2a895e5253e15246224c318db200dc37888750f662d440aa8b751862415cb0c854d19a5415e01b86d90de221d43d996b72c3240ae2a68aea986305545a88b75006e1b6437888750f6630c481596190aa2334a815c0372d6e2be4285855115d53a2e37883c190ea21dc41f83c099cf01f47454b5196a2055436c803716ea0afc2a893f92261330e2aa949698a71c0c3aa4b518db200dc37888750f6605545ba8b5118a6586476186d9006e1bc443a87b316ea58643aa85471985314e2a68b51806e05545ba86d90de221d43d98c53263a055401b8b750db21bc443a87b3126a03948ce8d110db22d4401b815516ea2ad40e191d3053e4dea629c15516ea1b6401b86f110ea1ecc6298c310db200dc37888750f6605545ba893501ca2ad40e18dd30a921d541bb851519cd374e1d185d50d8613da618c15525521b6401b86f110ea1ecc5ba893501ca30c4629d61919b930c636c80370de221d441f88770a9246741bf8755078233aa5a8cb5102aa1b6401b8b75057e44c4079854d187d2d460aa8c4b16a21b6401b8b75057e142c8988c3f01ca469428a8c3098731ad42784b5182aa30e462981550ce61b645ba82bf006e44c43a880f329e2152461f44618e061d420aac4610a9e11840aa8b5102aa1b6437f803720561d425a8c5510db200dc37f95110ea1055601b92c520ae11842a7855102aa2d4452886d90de221f43f088750f921ecc55a89350386516c6e94b518db21bc443e87e116a24a64603415582aa15449d0ca5118771b6461d41558aa21b64378887d0fc221d43b48ccb16aa062c55a911f23a6070c189829f04e20214047815502560c2ca7c86c5073a175282bd0570db200dc37888750f66495cb0c938ca0af118401b85510dfe415c3aa529983164a625a8c6d90de221f43f088750f922d44601932d15694e4e040807d04dd4e169d98db4a6f3070c55a52c588c200dc2a886d90de2) (q (ReplayFast.packedGroup 6 0x14545d1851506ee1b2c36c86f110ea2b843cc8d46940b15345028ea10bde2f3436c86f110ea1ecca6a8a2514d12b0637888750f665374359875094e71b5c36c8bc894d329a428a83770eaa2b02534cac90eaa1c042a48af0944b5114a6a8afa940b1534548851514c527d6898934b05822e12445d58300d64e0a3bed1ad16a917ee5e68515174517be5b38515168d0e56a95887486575a749a1907483af064ca5841c1826a2d8204ec5ad0dda05542cd8609272a0704124809d08a20ea41d082e919f211e42fd854b09ce0cf41ca8fab1f8e37342f781a50056075c3be874b10f23954b639021080a0caa2fdc609272a0e842cd854b064e08d432287ad08e214fe15c827089cf08ec19343018ae202e204ec1c1049205549ca86090b365bac2d686ed07620c0419e84e705d233e429f840d082e106c1d38b812dce27d411c85131ee6040c04e453f85d20ec419e92e516ae43cc1ca82cf0c8a1bac7fe86c9008a137c44544e78382055430493950b365bac37693dd073e5b9c11c80230746191406e91c68603055430481c1076214fc0aa8609060207042cd96eb27ea08e47b984e589c60e72180c1550c1207041d8853f060205521d8d6e9008a0aba1cec0dd28590c069ca86ed0c8a166ca4641c182aa18249ca859b17f629a4180839d075610fc99e85f50382137c68541c18b365baca7b81c109cd0c060aa8bfb272a33e4534830105761bb417486370c120dfcb758ea10bf64b948798a051a2e00fc1d884e525fa0dac33c941f0a8e15549ed8c76940b300450286a7144917ee2a48a68860352dc37384df0ae617ec72c8301292d29a65fd8155272a0aec67c86ed05d218dc3048a6910a629cc9e64a818dd64fb2534cbfb02aa4e5415d8cf90dda0ba431b86090b363a845c7928b14d229ce93c8d1694d33004b228aaa83830b2c0e04a6583962ad2502c6ed0de221d43d98815140a5914532850f15012896b228a72940b29a450280f31ffd28165128677140929a6507867714d12fee5fd81550c12350469b8ebc9a8f31a428a8caa9a830e842a78ac29a6f055430492df272a3a842d686ed07c2105c20d82e919f20aec6bc8c0124fe1d446a78d471a82352c69b8d5104a60caa75ec6ed1d7a05525fdc155272a18243768bfaa0eb3edc17f82c516392e3e2fb909d217d2e066e68fc720423eac5c7832a872b2e041ca4b07a45e2c1c2898c7283834e5467c81c09e5f1c0c30d8325110619e46808a2e9d631bf436587090e721b545258a3d064a0b1416f4a15a0ea2852750c61b272a00da539ca4714e61d526bcd3950c12106c15d8d1694db3ac46bc82071d41285650a867714d917beaf58faa884717bc79783ed87da108c1dc52c584720c9a8e8d1d115513a3e9628e8f26a2539a60ac5a10d165b02302d5d1051218125ffcbff08623052454c08100fa02bc45454bd81025b9aa50d4a10ba114f629e8740a96f1a2cb1054b1add6337a9bed37d0571277e4f6843113bd508ea1185069b773e5c6dd82051b9147468e88c5ea95f32c467784311a3917ee2d0868b152e17eca0a54a98c362a5cb4454a1a7c21912a4fd09d07aa0fb42118ba6a92f5aecb378e5899bf1a4c34880b895df395c82e485990b2217c36786a519be2bbc32b42678086099aa47c5a1291b1b9c34594730f5a427430c5455a8aa58daa17d42f1535091e96d8246a9070cccb03547f976a1d42a3ac5a10d165b04a39c68b28d75954b5f545d8442515e2158740a88b2b3433b8baca87b081416e54298dce1a2ca1487aca86f07348f74ca18ce632827dfcfbf0c1143261c690c8a86719cc5d647c783161f1aa18c18b0eb150be3398a6e9ba307fc67c921c9803286433b8a6e97f70e8c3224ad58e021c0c56a429d8de21d4443a87010d5e1c0c607883f18020a745fd41e183c23742a14c5350e31509e20f9425892a131a38fc61b1fae00da059c0b3016a0cd438f51dfa77a2c2282cc99525790cee34596bf24ee550411a833aa02b1b9c2d0927723be1eb2747d0591a0d2e7680a8e8f17394a0e11d9282a823137ca1653ff9a5e19b469053fb8756175291bc6cd246d4fe633486630d264af29fad43b06da1d02853c4e3214d3886710968f00050cee2b8833aa7cb39849f253f3871a3e62071d5d501c61c829f8c6650cce169c22353e5a3561c729eac14502e605d438e53bd8cee32ea9ddc0d300454ec6b748041055d184e30984289967341c3398caa95cf2b9c65952fd9ac6020479a92fd00454dee35491eea6b3129c3c453578cea2c129aac675026a2bd29a8d0590cea142c5764bb58dae1b645da453f8ae61ba4a2b853e9ef319cc3844d018b42547a65cd455197132ce6598677160506fe37e87011a01028e94181bf0145367e36694ca814752cc9a880a29ad3367c7bc83fb1ad14d4605982411b494c7664a8c6b086231f2963c89d258d4c6e42f87090fb61f3ca2d4341861236941a05309a3b23b6433152c5a0ae2c2282cc67515f53b8605a8ee0856f577c15b5055816e50ba577ccdf15de302235fcce327e233721bec6bf0d7a0df266bc7550d3d302e6058d20998f1aa4441487f8dba1c4443f889698ff31fc6638cd6989f52c4627905907d64152627c3f707ca4182605c67319752e36b618ce097032fcc28789f598162e3418c831f1701060e0c28183189d27364fa818b1399) (ReplayFast.packedGroup 6 0x30743aa82c111c62eca510c691143b01acafe4a13a25201a2504c23b1dfa4e9a4e0d6b714311aae355809d1412422450e96ab2d6e284c50386d90a1627042a48a0e943b2b045164a098d56027417c908914422874b5b8a0918a6281a510c09d21120be45fe8a2118a6287a5fec09d21121aac560cab71467073430a4a1d813a4224b5586aa94230afc1608a3293835adc3a8870114211df60e58afe8d57027435586d917a91aae54d8b6b21122b0457f460d97a21d4217cd58300d31aac0348629013a183451886d5006e1df437686cb138244ec5fe8c770c1d01a604e86ab05f200dc30d86ed145e483c50e8d070a1601a24e0c91504765ba400a8a2f0b42586c8c48d3717d64a3c09e830c85f31aac3be809d0a9a28c437e82f90c563dc453e942f13810be630686ab0efa02746808c8105f250ba640c0370dda483c36a86cb183a31de7978f7085f31b5401b854d0c9209243128c1d18ee3dc466a82c10f620c9407990770f7a466c89982f9277e355464041eb83d649b2680c60d0d5600dc30d809d0dda0abc1d88dbd145e563490746ab9a021aac3be8d0b2d562aaa685c67319793406355809d1a45235660c88d51521299604e93108d571df404e8a651a1634043558d3097fb19cc5fe942e9a634494439907710ea20943e49645255232cc708854903f22ab499f8fb72c8e425a685ca65224a21d43d9877d0c1a02746858d312c8934de0989189088d34c6a1791f32865342e36a86fd013a342c3a8809d255234561d893b12339342e36a86fd0ea2539c6594a658a9a29943be809d1a2a342c11896f69a2b027436a86fd0ea24a642898cd494cb1df404e8a650a9a340668086ab8d56342c5fec8d517f9340689288750f66591463bd1751c212996306809d1a1631dc04e86ed26ee5ba41d893b1055e0ac40098015007207ec53286471a01342ea1796449a034ddc04e8e430a8e0d44a4f92d498ef1b5437e8bbba5521d42573c6d917751df63be8b7a94f72a3c2858a7a8efb0274376926515ce1df261dcb1d064a2cba610cb4d16ea1b2cb794ae78d562d32532cc210a8e12dc1a892d48efb02745b5461585324dec3a843278a920c9a306c09d0c1a1df430a8a31aafa348a30ac6fd142a1854376926529763dc230ad0890dda186c01b920f0c2a28761eb8deb1fc9185637692650d961bf43e290770e121eec36a86ed006e1684907861b0dd60f5c6808deb0c2a19e4b2a871106260c24758943529aa57047034a15ab422bfa3bec09d0d961df450a93cf14391df63be8a65157602745738299294621d45184ae795760a64573875515a129963be809d16de2f645328b0294631bc4b5b93c0943b287454f96b7146112e613d84b88efb591404e90888c1b027484486ed145e1df4b228b0b16f62aac6918d2d0fa218325fdc29b06b92f76b7a92f69797072c7cf4bc98cee32925e1c4d923912ea6807962097033e5c6dd8dae96bf1bc48928bdc964f175420d85d0962303648c94a878c8a1742539c04d004527c6365970491f719dc585477dac8a2f9a17fc2c505fd0c9e051929f16c1092e374914e83e719bc69840a3956e19dc5a6409d81460274750832703e62edc5ef8c490a1659145e68be7121e4e0c12541f381460c9c75081f326d233720f9c6d9064e3a840f986f110ea1eccb0c89f083e7028c539877d14e628b41938b7511f61b6404e8ea10a8e3b8c9e98b7103de07cc5bd88ed0a264e0c4d64a739d4230ea534c1970b1d26e6267864a91f7028c75093a08d6315cca8c439581e63c62193c3951d4218240518b1d176e4e54193863717b61b5c079837f0d6227d41d894448d633c6435894be8c9703cc3259618872b1b643048327074e166cb7580a31d421bc443a87b30f920e5452882bf0ba653742fd83b12dce27d46ed822104725a747b9961909ca338a1cacea10db21bc443a87c90f664e543048327082e0e9cb7580a3013a0e5415f85d329ba17ec1d896e70a8e27d411082311bb6065c7db969d2556163c3fb83130ade15c4b0688fa872b3a8436c86f110ea1f249ca83270c6e18241d38cf916e228b40f7839507625b9c2a38b2f04422d8409a9074872b2d349678ab70cee022c69e8750865714ac5934327864e028c5d1850f176d0c9e0518ac31d421b6437888750f921bb49ca86450c12028c87992e50b360e544dc83b10a8e0b3c1939015044227d41958dda93730e5475086d90de221d43d980a30ba653542fdd61915d9174eb0c8a7c872b1df4051c5fb0746174c304854d1d4229cc1ca851901461754361859d0b3e29a44dd40a39d4215342fd83a30c1229cc2e98549072a14645e18cb713720e8c30485d51ba61b142ce859f014601ac63749b9a60226e2539c6d90bf60e8c75086f110ea1ecc53986d9074615243048ea116ea2d7c96e4a738baa1b0ca554a6990b652f48e445d38c6e174a502c7010dfe2a1a1cac6cb175229cc5e583950de117ee2a685fb0a9a351c7508a050dda3c0c1d696e714d215345888b810a2a0ddc3aa4b819d421b6437888750dda2e02588cea10db21bc443a8a050dda3c0c1d696e701020e7c534854d0cde2e0428a85491926166c11c823b09b2008c1ce8b1097031f248b382211a224e5411d864518325a749558d1506262bc6345877a94d315342f743958cde0e52512c54d152128162a68ea1140a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2942397c5a10d165aec1eb96552829118e29584628e5b1aa4a428ab488c710bc23196b726a25aac99c94b90a16283a231cab7085e071c33a84630db21d44380854b169d1bbe33a8ab68d535adc56846158d9a217c7b18b2903a62b522ddcfb923124a3a2d9c8d50ace293a258c4b10a5715440e344b1885e449443a87b315ca29448f985d288cf152c0e3442f8a9e071e2d681c6885b08ecb0d868f06810c6e00f8142838f0c6c31581c714dd0c6e18d800d03862ad400681c328664ce218eca4b0c290c6e0e38b4c853b152454441c7838e0a7418d81c70ce600340e186cb1ee228c437e91b8863749840e341e7858251f20e3c673001a070c30a400d801a03a404e8cae82e721d443e87b30f921f844d340ef913a5082074c5b302e61aa437785bb0a56003404e86cb01d234545ea8c1d0e064c6a074c52b001a027407780e915fd03be006809d0316341a074c08b0d96533407280ef01d22f540458d0712e625d42a4919d19da0dfc380929f03ce119ca2f9101085e10b4258831d063651b40e391568b7714ac3548173001a02748448d1519662f542dd8c1c8ddf02740068b6a8d5315340b9c1730b6701a40aa41738b6605cc04e800d0d522dac5ea8cd5057e245447186fd0e0628c472f912925b21bbc19c8cde8d531aa496c854717a21bc43a888750e021ecc5ae8bbf2c323302354d64519b228dc5b741738a5619dc0b985b28b77062c89145b3801a29920b9c00d013a16cc5258cd517aa03cc7208c1d0a8e05ca2d9c00d013a2bfa0b9c1732dd21b1400a8d368a5701a404e800d18a912461b191c087030e342784173add2434c7dc801102e65a7a19dcfb9225e4dda14cc0f305b216ec7ff41d581163c72006c29903aa0034315806902aa0cec36c86f110ea21f43d987e123e60e042489377053e1fcc3968348892318ac5588a3b14650e0604e86cb149614aa19dcb1328665aaa193c52521390a660ea800d00d22e2c36c862b166a38548f941d58ce6003431586a9071a1854b2296ab00d2055404e86ed05d2075436c87550de2354c14c863f09220c9c168d2e906750a66339862b00d2055453d8abb1a2a2d620ead64500d2055404e86ed16425a2c58a8d15161a1c0c3a89475164504e611095ba801b29bc03481550c920274339800d0c3a07245218aa1053204e20e4c6ed234d04e655588b7116a242a006c72f0ce61e1c99c81c903aa59143548a21071a0e1c1c085b305a2003436c87550de21c0438188730f7a593c09c87af0a92153454147af94ee151c53a400d83aa01a40aa8a47147215242a6948f001a28fa3c3c0690e5e055451a80690ce65adc3aa8a9914161c0c5298d1514911cbe33986a9071a287c51387550e021524514472d8626583a09cc6d90de221f43f088750f661da4b7191d31f16447c397872d063a0c6c3d79163027245c47c344918e022944159c54916c100360e496b700d2055436b9449208a21d443d887d0ed2213c3f0892101d23e2c88f87871bfe17a4029849105660032490c7030e022b245d88d151499242e36586fd142e0c7c845817f030e27c4444827b09262482354c6cb1d161aa4353890a953319cc5d0432790ee1b2c1938b5494f71b2c59993c117f21bc2305c60b084d293660685491805292e5fe8b6a948336f47488420947719d43398ab0946f03cc510cf190d4e1acc8984a1389ca0422418c621106128462d68cb88b4f169c85d419f833e492a502c7011885210637e94808d571bfc99a45bd8da24502230d121233910063738cf28783032c906432b86ce3dea183c6d11e590be605b91a0852301fc183421588020852034c09d00d20a4414ec6ed006e28bc14cd47329510a4635580690dda0274365829d052250bc14c8a2d05f2284419587330eaa1d4488a88410d52424c072915f0b790cae3818a4e85f31bb41988a09065628ec520850b1f3228e41bf82f8865750bc36c86f110ea0cac502875486571b2ca958a7a853302745468a3d0a161d5453c87030dfe292c68a8a98852301a4355829d05220cac0e78299078250cc2df43c180d21aac14e82910656073c55a432b963a01a4355829d05220cac2308b2d17fa1d52195c46100d21aac14e82910dda02741e08a2122b645941958c1516450f0619586d326922c8a195cbfd0d961bc443a83c10656152459487508783142c5a5838d0781118604e80690d560cc450492a9053a0a44b55809d00d21aac1988a0916ea1bfc954875516390be619890510dd2546426c96a70ef61d1425384f72c1a470c1764291813a0be498882912552306c3a887550da62f445e385150a32520c26c83b9136e5cf442d96e6852302745b582f926221b2c2a48c0f08c230743a8870905822f443e7868b0b420a42230c09d16d60be4988854908c125deb06826888c325dc5ea8e11155a436c18996a719be1dea17cc33114124aa45ea92571a350a76034809d05f250bc2309583053a29342a686cb0eaa1ccc5ef8a37168228e214ed42f2b06153414e92d924fd1186a178a3d2b061b642308a4a85f301a404e8ac105f2284c97886f110ea073c3d990431c225aaa509cac105f2284c5968b750a9a314a295c52b1649314e62986d916264fcc58a4c5397fa1d42509c06914260be45108e5e97fb19cc5a6429d8a8e0a72560ca13013a01a45b595830a9a397c51092a91836) (ReplayFast.packedGroup 6 0x9c255ecae929122d4a55dc04b008a4702558c0370daa1d42557cde51daa2e222c8d0d30d8a04c209cc6b702721642556c74105f24af254bc3a30c1112f61d086090b3650243c48741097a47b423e493b89b20e7c1d6922c8ea724ec99b43418a96166c840823b27be169c6f494f70536434c6d283410ea6568a541c1c311dd29ee368935c94ef18842c985ea94eb0f5c37587648a0744f470d44fb89f6140c86244ff89fe13e48624a65a2de49d252cc48108a6224a52bc5511d2105b60b6816f2785294e57682a3188129366ec83eb1bb928fe56e8a3f07ca371a524d295221d291e146910e947f36ec7d14a3b911a581488743ef9aae283c1f78e229473126ca384a3789361a8251ac3a90bad28ce2a8809c93073f2c2478fd092a32544337898294632a6c1518afe94531a34b104a2793e2282a507d21b1e0e486c7138e7e941718248e04a0586aa2b7a4fac01303b60eac04786092bf127c62cf81d90ba926862528a40932743142f948278b2e209a4c8c59b1b85259e24e896692db1bf43808cf0835f06bc0fa46ad8d9a31420e0c3190aae070409a86ac9243440c0ac490b8476327a46ac2a3156d22d645a916b143122d60e681d31459201633a8a188b6f16dc4c881cf13411fde09a8b628f0f04d4b0b44419dae35f21e7c44107320f3a396c6cd2191199e2a883b309ed18a62c992368c2b19d40e991ee8bf7344c58b8c988be74b6cb7345b783a6264a2d9c5ad155d14aeb658eac896350fc5ba426b810209aa233d3590cc510f621e802288c745541ad442f83d2233a1a6c1cf16e907a601093e6839319d4a1b41c1826a32a20b9ce490bca3992077c1730b5a10bc07781550dda07240e092e9145d07060f481c1038e10bc0aa81730392152c30d834d072b5aecb2a8a96869b1874582839519e907260b985ad085e03bc0aa81c70392119c0e081e9069a1aa40e18b9f14610d361a68b0b19fe0e5638094ba869b16b4a218a1483d305cc37685ad24c907260b985ad085e0722077c0ef038205cc31485ad2276071c217815503d21cbc30e86ed0b5a295c611854b19ea04d47a480f30aa22e320f4c0ef03821b640b9842f02aa071c36681e90b420d342a58c17072a0c5423187f71bf621b43e785b70e11118e31586cd140a2a221cac5ad0c1d0d363668bf118c228141928c47267a037c33c822122a107a60b981c70a9616ca0e0cf5b02e503be0b9861b085e05540e38b1d0db203bcacb8b3b165e070454b87cb03d249ba077c1c7085e05cc30d86290b5a44ec58e86d902aa03bcacb8b3b165e07045bd8b61062a1f3c2f9889d0aaa1c4433c884c81df10fcacb8b3b03822dec6f787cf0cf203ba0b9c1c7085e05540b98463069a0e5455a81c308761b6437888750f665adc2a885fa88c70e5436c86f110ea1f241a68f2b01e610bc0e38463209615446ed44638aa231021a6c3950db210bc378887d10ea071c0aa86cd08c6152c1a68f6d16c10d363f085ad0cea2cec55b823b0a9e0d345b34463885e0e540e386d90de221d43e481c183822cea1cac42f163a5adc0b98155038e118c25893390386119c21d8ac70e020e54295443b84760abc04785a700fa53dc6f48da512da337c21d86668a575adc2a88ac4896310bcb5b81c702aa2b349748bdb289221d43d98815053212c2231cb1d038e118c9b18bcd0a1612c2231c1e7038e14ac8984173885e05540e3817308c618543c38ab503861aa43964787885e05540b984630c2a1b6421786f110e61ef415f964f2d6e21f43f0907710ea1ecc0aa81c7156a47cc0e186a915b623349da95872842380c78446a984764ddc15785a700fa023ca7b8de920aa39ea30acb7b0db21bc443e87e110e641dc2d686151676561ca10829f0cf24ddc8ac915b22f9185636c86f110ea1bf4a518ab688c72f9c0e3842f02e62c74b5b8b9302aa449443a887d0f661f8456684630a5703cc258c551176d118e16a82d904ef0af40e1833a82e710bc2318249096205cc36c82bf156a3cac37881cf10ea21cc43e87c920ee1ef43f0852b209630b436c964f2b0e508478493b521ea032413b849302fe2494843452b8db21bc443987bd17e2318415f86d9064a0b7a0b9c4b102e644945f341738a562e140b98be68a5710bc5c944b1885e071c9e086f110ea1f2458e84b10383152c59781c11bf512c62a584b088c710bc23186f110ea21f43d987c90fc21854b5b86a91e562b6cb0c904b0a562b4a354cad1157e269c55e4615885e118c37888750f92071c58e854b09622cbc6fd93550c29174e157833b011e53da1a6c18b069a0d3c16593228963296459f434184760d02231c6d50db21aa49e0442f88c600dc314861b038e16b45d3854f085e154498984b0885f071c2a8842e8b67187436695971a5a2f6c67a8a05184510be0e38463006e10bc48a854f096216842a585b3047646249479407061916ce37685ad0c562b9487192650b662a22258c61d275510be231842f0b5a186c01b862926320ee2217c1c7085e154487184630c561bb436685ad0dfa4d4457287332202174c9324463838e154423192070f0e10bc231866d0dda2012231c52b08c61e1c2588bdf0db22ad49a581cf15c512c625887af085e22d436c8ae4916b10bc37889f510ea376c3d99043039e174c57244b18962071c2a790e28f5f0cc45044787885e)) (q (ReplayFast.packedGroup 6 0xfeca9186fb145e3f4a1fdc12d0aa2270c153cfcf00163f242a4841f213a3f3422989d90b0615f47a58fd102de066a14ac9f90c3a280a144d49d08a60d9c995873e825b1544265812d05123f341f08fc906ce13a40058e691c8a00c422c83910fca1fb43f787472c562a547e584131b690a262a89424825b1544a12812d083236d42a882a71f963f3400580a904830d8c72241f7ada6147a096c5510995043e1b3839081530fcc019c36909124cbc54a400b821e3d2c054800b1f9e043c7a5812d0b163f4408590911f923c8c20e84131fa63f2cb1887f10fce43e491f8eaf00663e52096c10f216a3d2a005c00b0216452c005810f1e9604b47578041021605ac858854d0335058e22b8b48825b04446da400b80163f240878f4b0216270c054cdb502222e22046c89f085d002e085800b07c20fec0388db48017391422e837f0956043c7a5800b011a02a411681f68153043c7a5812d1b6a117408580a9049206343a78811112615ec0b5819a8153042c0878f4b045a3f1c0968db5009e117406080750482202440387fd056a09cc144828f107602a47de8fd502c63f448ea8f152c523f32120c8930af631120fbcfc700fe020404190511e2a3ef423e82f5123102360058db51f8239140fb845d0e961ffc4058879011a3094124824d1f2a3f547de81b111620a541208fcd0c925caa0fbcdb50216467c5428d1702223abc02380f901a63aba005ce4508ba00c48b4800f007a00ec7ca8eaf17463f4c2dc81f71f82417c046936b0e96002cb0e41f788ba00c40878f4b025a07dc3f484ef072d07de22e80c1021e3d2c085880b096a053c2bd81f71e292e8e0858071082a4dd47e5412d890e12147ea812d1fa1043e089810f1b690f0622b84b484eb09d41e04b89a5263aba13cc04f04f22e225d0c4811f9901662be8fd08003013c4058807233e0164000805e821f043c8e78eae973f0ffc20483f31f923f4c2fe8fca81ab053478a80d526cd2e2e90e9072845f1b84a38822f0e352e26403936096bb3bec9ce4b4383863a824e8c3352d4d03b607689d101d62d0a5accce118be2de45f293eb1a252d3e9ec8b788d431a84a58869c969758043d8910923363dfca2e8fb68b7b133c07985bc968f577c56f4b418d9e493259fccc71ff10a467dc823b2c1e4b5477e85a70d820c34250905d213e0a4259cc23b2c1e4b5477e93c50942427c56f4b35847626420f5c2dd2d3a15640f54b338dba0c9497c492181d624dc0c28920908b0b5c42287b90b862cb640c8c3896530884a2b8532964b18fc51790409603163c9a68b01215a1b8458acb150a0d2c8e8198de4962b138c2564a638dbe1b6c5f44a4d97e6298c5264b01a6fe3fa400f84ac95c30f94b1887f51042148255cc0132cf12a7603c8e4694c710141f9904694372f944eac0ef17a923ee3a888fb1979210650d88412d1a52d455c494391560dda420ca9d2d1a2c021bbc377168d1bde38494930ea10dde37b8c9913aa00340e18377156a2e8a1bbc8410dee32644ea800d038631a4365894306ee186c01b8ba3174e51b4af7910114c6320c399867715c22b1cada96ed0a922fdc6448c7b0ace326a531c54d10831bdc64c8c730a16320c531861b006e2e8c5d38fd706fe151c4204a638dee32644ea800d038603cc16c87bb10fa142c641912519364bc437849d58dee32642a88c730a16153c64149b9a836435a420c9b918f516ee2cd93df0476400409890131bd253dcb6f85bb08591bde59185510dee27545928c830a1a31ca37bca63174623fc6198b2519061bdc64d8b1519161b3463486731081298e5d188ff1866298c5a38b2519062c5464586f71936073cab385570a9631ea592cb1519160ddc860861b14c62d1c3958673278d2c8e6348b15191619cc5d18a63168e47cc3dd86cd06ee1c22273c59b0476182427380df0761219e36e82dd2b6e219a58acfe9162a4e8c6488ba314c607bc4ea8b470dee326c49b86dd057e487a58acb1515c24e8c6488b4717460afc37b8c9b05ca298c61995af0f7e1ce43e087b30f9222743ee82d32842070c33c8b5128b642045fb4b2183963e2258acb4717464e8c64886f719361b7453182bf03de2c8237bcb470dee430240ac33114121c6ca748af321360d7237bc6e1102a2fdc37b8c330e8a0b944ea8a6317460afc1dc861b0c6a32445918ae1162a24da591c1ef0dbe0afc590d21f29a92c5e3de82e08def2e8c1dc86f715c24d3430d86351922298c589c1ef15d11bde1a28b130d0e1bda589c81517ee0ee45898c7317460afc370861b0c6a32445319619162b1b7c0f787b70f62213c3de82dd06261c6c50486791cc6324a589cba3057e20545fb86e107724d34531861b0c6a32440f786df15d22b842a489e9161a1534189943119052c36504914e95d3535415196bc902b2e8c1dc934d0c6a324430d8a63168e1b8440a89d511fe30cc99283150f7e1f04adc87b30f921f745708ae3a65a410a40ac3b9102a1edc3d8884f0f7a218c189871b0e3a19e42bb8e632962324a40ac0eb21ad0a6640a87b305323f8a56ac0eb030a44d2569c32510c528c65188c5495a32bd41518a889593356c6af82051ab9269e3f087bb0f9e269a563c1db03b2008a562cc3100bd1e9e0d987a695831b242e493988bbf177c1068aa08b6716cca628b3903962b5a55fc26f2796) (q (ReplayFast.packedGroup 6 0x1cfc8cf87e707221164722807d22fe3f5454e815d1e2a036c730405780023abc7e880571faa1e140524057800205a47e8817b012e1264943817d00ae497403f807d12b5015e02e8fcd1f7a194c7e48fc103ee10748578f9524e61e74400923900ad07de7de828100ba3f343298fc91fa60ff40fb8fcb08260dda0fbc3e70bba526a0b4c0011d5e025c086d6c7014b0544722409780023abc0058fcf0b06025c6da80291ec1025e08a8e451f9e160c0658fd100ba3f340008eaf01c202947e580971f92114c08681f6812f3f3c7e881151c8a01f48bf8fd501c2032c2c180a51f9601747e6836902d23f4c20d809683ef114cb13416982d249c204bc115012d05a68c1880b186d029603e917f1faa05ec02e8fcd0946029405c928704e60a347de8fc11f06203c19588331f921a0c1b5840f1eb903861f580d18a023f2a052c05d0f0a05ec9438e28812f4ecc722405d819e391402e80e11e2a0004757814b01a1017604b8fd1019e39142158db500ba09e40628fcf1f8211b405282671f960fcc0008eaf00165b1c0068fc909de07dcb184097819e3914239809681a31d347a54097819e391404b80011d5e05a47e4803501c23c540688077019e391400582490482005401c80432a5a36d47ca8649009e0ffc0a58f4b042e09cc11a8fbd034e08ac3cb919f0e52527402f83651f9e02947e54241819e024c7224169819e05a472240e1819e391404182411fa2127c2a0817501724edc0a2801d0022007c070809111663ee4119917f051a444464f410d8fd2202c0864241819e391421582411f9e09e42be848500023abc0058dbd08a211c47e4803509de0fdc1b684b510161fa440f839701de148a1b6c2411f9e10ac13c80cb138a3d2a13ccdb5018e0172120c53b019e588c72240cf819e04547a540fb829e3c52067c42b0482033c7e880fb2c523c52126c0011d5e002c08d806f007e3f248ce95ca84830004757814f138a3c52067cdb501760172052c0011d5e11b4762909d0a925b44205841108263f247e98fd71b6a13bc0628fc104ce3e546d585b914f101767e680011d5e36d4014800b00ba1cc47e7405d892a033c6da805d098211a404dc16f1f9101762bd80011d5e36d4014800b0136017439e8743105a208405292811f9102962bd8db5211e14942aa808300023abc014800b014a22f47e9840b1f96260c1e585611faa059c9588fc6813736d412080a5117a321c721840b04ce3f2c722809b01f63c52120c57b00023abc014800b1f920ffc2779666838f48f402f416988e23a4205fc525211d026e24784950af6020c000800b010a04547a581691d0a09cc05f809b02ce3f1c14993b901b63ef47e0824d02820bcc9468db507e62b1439e91a30fde3c7c8f240bf80ea125404181c7017602fc6da8fc1236248cc9dc8fd51f8e1c342b28fc906da423c42a84690a92588487441c7891e014c8c3925323061494b18908f1f91045600081511d5d03ee000814f1d5d0356a4e920b14b1000600081c70a9a034c06a8fc901f636d41ff8114838f03547e480010af6002c3a188210a9a03ec6da83ff0a4200042a680d3271e05c62a7800c825b125c20890ce822b002c096410f805a461206ac0d32bea1534000406588e23f34240800b07c2103c2068db51fa6031c031880b100e467c41d806504e60fecad4406388a211c45d084b4800b42742834001800200142358001284a001600280631c8900160028fd3122a043c8e78115038e10946da8fc91f9a0d9c00083e100162a5405d84590e7a479c99987e3049216b42dc8f95008e42c49c38f4b1f7a053412680571e2a3f047ea8171051e4912002d1cf1b6a3f3400081c707c2002c2088fcb000a018e020810f242900ce6da800b00c62a546438e43231e3912002c0331c8900060878fcf04823f2402480010b06107a000c2411f92043c0008049216100068e78fcf1e96032c0008fd104823f240e383e1001636d40028e45152a1d1c0bc881101aa3f3424083c0800b032c005807d22da0d8c22884711f9a01ec24084b5101620248cf87fd230a59ec0028f95086a463c1328e291f8245fc13c8fc6800309047e48049021e000420fd0b11e9500067e7857d038e0f848e78db5111e0584065800b10162034000919f0ef22a54032967b173239141508f95231e3f02120cfcf0016107c7e8857d090a473c6da949d0e8e20441208892883f0dfc0e391cf2db50906228845d04810fee8e68e42854f0afca318934838f045470b8fc91b6a05be1ff8376825b2a54b838e4482433a447224115821e034cafa410f825a3f3c08783f709ea3f22087c12d1f9e04847e5810f09d2002c2808fd10afa274c28e8115103e491c7a54121825a3f3c090858325263d2a090c12d1f9e0fac08784e90016274c28e811710424c5c6da410f825a04840878fcb0aa20f847e784e900160d8c72281c71f92106c6da9317104214742c1857d1e963f440b781150335071eb17803108ba14aa087c55107c23f3c274800b082a10346da8fc90a9200b4a4e909d06c61cfc7e68d650fce043a090c3e1025a3f3c274800b1fa6245415385510df60d8c72283fb07a231bc20f88210e862a546da840f024215247a58583199a071a20fc00b0a3a147c2be800d09fe3f421fdc117084d071e6de909d1aca32b40e38ca6854f04b42a882a70746) (ReplayFast.packedGroup 6 0x2b1c96f8f73036206cc2e5840f1f26386c33c809f014a05dc14d86a10036473c9469199272244144458cb70292278402b8d2b1c32278465b8859109634bc5548e6317c9029691f811f013e00cc04d8f73036606c47c98679074643041cd83a1158e172c2078e1b015234ac05286e9272250b429e871d099a15546978cbb104e33f2052c1b1014902a60d981b1061202949c8942d1cbe14f44f08cb700ad029600d8699016e577c89c409f9f26026c91f83a1073600cc56392df1ee606c42078e1b007a430401a95bd201e0414174840f272212849568de9239e4a340a0895a806b0aec0aa82e91a56474401a900d0bc2402204dc09b003259643628fa500d5026e019803d26bd025e36b8a6280cb32dc36b8bf480c73d5477a81511cd900e601c803480bf3fc483585e520c1016665d805908ae2f947258aa880b33fcc2f0906280af00dca3f4039ac7e2baa019c103247d002e7fa905b1cda419c0f78459175d0006000845100663f24032803908163f3c02e80571f99000600580351b6a00e41f080011d5e00a403280331f92102c7e780c700be1d1c408805d2c963f32019c03907c2000475780351b6a00a4032805d1f9a002c27782891f9e104402c873f006501660008eaf09de002c01a8db500ba3f341b38065007200a41f082891f9e10447e982151f2a1f9c1c8845108b251847224039806a36d404d80591f9e01747e68065007217f47ea848d006a36d420280971fa215f403140978a02019202cc065092e4d9201cc0591f9e019484c84971fa624541b580011d5e00d46da802900723d2c02e8fcd00f6002c0b58501081249547e886fb04e6122c04b8fc702ce027c8d88fc1190e03147cd409f9f8e3f4403290d11faa567c390870d0b3232740778c8e812f019424b8fd3122a00d401c8f4b00ba4ac48dd93b92b3e38a464385a114c101667e980011d5e00d46da802900ca01747e6800b0902031c203805f0e8e20442808059097500d603290dd013e3f3c032805d1f9a0004757800b1f9200d41b383f708a613bc1c887e50fd61f8c4108ab30c92025c20a8fd3006e147a04fc0650826025e01c8f4b00023abc08d90b5261a151c722940701f501967e580391e9601747e680011d5e002c0328fcf012e42d46da8dcf0052031c0e3409780ca3f3c01c8f4b1f9601747e6857b012e3f7c72280c108ae428c1f0824c812f01947e7805d1f9a3f2c2448db51b9e018a032c0391e96163401c8f4b00ba3f347e5836900023abc00590b51b6a00a405483f31c8a58ac04f96c70fea1f9c7e488212c4e13bc228851f28c203a2031c05d1f9a0004757800b0052031c06a805f1f921d1c40884b508a2015e22b81208073045472280651f9200e42288e908073045472280630072013c9c240398072015c7e780cb00ba3f34245816100f600047578097230e47a48c5814b1e2a030c0328fc906d6045472280651f920114048824900fa036ca0388a1004639341798305034647947de4097822a39140328fc9008a018c03e8273014a030c05e8fd504f6025c7e040c380ae3f3c7e583eb00ba3f341b4918300ae4ad47e740bd86d63b642fe84a50dd6180405c84fd0d92041c8fa94f703660b3a052c05700723f3c2c080cb00ba3f3440590b8812f045472280651f9201141408fbd08f64b22032c06300ae045472280391f9e160402e8fcd001603549c240638072015c7e78581019601747e6848b00023abc1f080631f9200d41b38453096a202c3f4962480c7018c7e58057022a391401c8fcf0b02058402e8fcd00f6103c6da804f00ca3a42031c3e100ae045472280391f9e1604065805d1f9a0da404b8fc9256a460c4058062812f01747e683690072015c7e785810196122c22984b51016460c95a405780023abc0a58f1500ae1494a03405780ae3f2401c80011d5e13bc2bf800b012e207405283e10a39029604b881d00023abc02e8fcd0072015c7e4848b09de15fc1b3800b079a147441783e50ffa3f2c21984972471025e02e8fcd007220b41e640578002043475740399fa201747e680390912034201ccfd10072015c0708fce80af025c7ea8039173e36d402b90791f91015e01c8fd107ca034201cc0971faa015c7e3815f1fa201747e6807b00023abc01c8db50052030c0ae80a48073025c7ea80571f8e3f4405e810f0072057613f81792289043e7e8805301a102f67e880cb017a03247e78e451f8201f40bc91b080733f4404b8fd5094e015c7e3815f00ba3f3403d80011d5e002c8c3883b0fd21dcc08a8e4500fa00e40a580931e2a11440ba80b9051e3f041a381910af6160c0368fcf211a10647e596271f910296027815c812f025c08a8e44812f025c7e48fd1014a0f840708fcf093211dc08740a580ae3f1c143815f00ba3f3403d80011d5e02946da804f0052030c0aed1432309029604b8fc900ae3f1c1438fd10a023f2c02980a51f9e126423b8419021f161c26140a580ba3f3403d80cb0b065a5c408806380c63a4204bc0571f8e0a1c0af805d1f9a01ec0008eaf09de025c6da81511c8a029408784511b79043e02e8fcd06ce0004757803507221f943f184330a4a052ca038f14814b0f849d94097809e0ffc0619143021d015e7e8817d00ba3f340008eaf02f6025c24c92871f7a05a47e4803509de0d9c02b8db50252013c1ff80c3021e)))) (q (q (ReplayFast.packedGroup 6 0x50bc5378a9b0d9a10bc2138a7c885f176415f831f0dba1bf4366872d0556217c44185df0f7e0b72213d45f1449107e1bd93ec82730c6409c44198d961bda209c6d91f120c7c0e18ea10e6d103e9cc814288170afca1093b5141a43d42498161269d101e2cd96eb0262590c1a096ec87fb343c5e742918b2e1932117c313044f0a4459c4225826a442c17e415f8d165aec9748235045d030e34586e7273e030a044d37725ce0ae2043c4310cde04d489a90eb21ae057c3db87b10f722174884919b0ede41fc2988fb702ae1ad426984d5044a089c04480870caa124c8ab43fb8b3600541d693dd2876182495e93f9016e111a1f8d6f524f9085e10b87ac87cf1534273855107ce0e8c1d68645099617ecb7385d104661af439d90850d320bb481e43e78baa3c0c36291b723490f3607484e6879736441e58c5f29a62de21e5cc5f1b221c0438186b30dfe33f46158d2f16f2152c1a78b590fb634543d994508783420c82143978a22332a1b6c1cf05461a2456c4369870e19cc31681cf0b8a47ca1afcd350632317a1a3d14701390cae1d1871e863b15b4a3842fb9062488c71a42b387364fb213ad52f16fa09d459e970116610a3600c800f12820772143c0f316810a0633d92e31132508213fc9df140109e6aee85d084eb2dd433d8b7c84e7093484a8ed484cf0c2418682cd2d3d09665ff8c28849b3b5484c84c8848316742ea422b815e02c435142158cee1cca0fbc1f708120fcc82441f787e2377a0fac1351695071e197835c83775a2c50f8a0703a628f20d1d0ef153e2c0c0e58b6e80cf16dc03341919456062c2d94189a51e0c220c0c8411f5d05ce0ca94830d0202e20b4c25905ad05765f5961a822f26bca344115963a07bc51640c38d16520c93b86e7018503ee3768fbf0139033e02e8b2f021a2d8458e8a2d026a033c18980fa819f017459782c5022e04540678b55021a2d84267852f05f615543e592770f82218c5b840fb822a397c07d4117806e2dd402e8b2f019e2d540868b61099e1b2c08b81352a021bc443a88251efe193c3928b1c822f0454067810d16c21c043a892f114a104560868b610e022dec08b811516ea19c4558411581c6017408b80cf16aa143c1bb8121155a10ac08a411796f628b4071805d165e033c5aa850f06ee2c7480e92eb16e104565bd805d165e04345b080cf16aa04d47bf882b0f9e34e202ec10d01c623b408a8b750b36045c0989189200219e402e8b7b0b760ef41bc92ff213a1b0438f93db0aaa141a02ec11701c604545ba84e7145a07642cd81310dda4ba45b881f5163a07bc02e87af05d1045e07d811516ea038c0678b5511da143c1bb8121022e050672f919906720cdc05c41219ca6027208bcb7b0daa045c59d80cf16aa143c07d810d16c21c040e181210ea2153c0514121956e04345b0870101c61b2c47488eb0e3e153c58e837f169a028c18f91070376097c50b82751111045e07d8ab701c604545ba810d16c21c04365854f2b0605c45a680a316f6070c0dd964504421c7c5d48740822b033c528864902aa1924086854f27a638740678b5516c2133c38086cb0f8a4424a7f8ab116f504362a380fb819e2942074c59b026207640ed96ed088a008a071c0ef16d5033e2a8800d0386038c067831d16d5033e159810d0b36154400680e901f60ddc9c581af145a15345b88f0f10ea1da41d181d916ce1bb447691a501ca04545bd86e91eee043c3c98b3b08c2500458e82e903de033a08ac0fb06ee04340748a2d0a9a4e2c5b88f0f10e61ef483b8b67267e19e48408b2f15a62c72087c6e91eee03641678331167104362a88a2d01f60ddc9c58b711e1e308443a40fb8a9a14545b340e98a9a17bc0748701056503a62a8800d212a3a9455b80e3169a1b2c476879910ea13648d288cf27161ba45b440e381de2dac38f83a329f903862a78b6681ab235451640d18212037485340cb83de0002061d4b718ea1d5a05ecea71d76081c6c14005ad420012054c6d103010296151809b863e4c9a033c9a51356072c4cd40658136019c0328a9b16d62bfc0e58ab517a9019604d8067116a019455b809f956a2b32032c0670136027c45a81df0576029459d88d500c90296033809b2d6d027e4e08a2c8137019ca1581df142a49941748f71013619d4a3781d3205d026e15d8a3117962a6a033c2bb23a2077c420806585d23e7a031c5bf09610186a6d8d1080bf1accaa940579b163c2c1058f0c806b080437392fa8037430400d8611013a00d4040807d04de00e648a807d01024b8403088d0806b006c01a80670ba2040c82640358036270c2eb401b9f26386c01e809b081e006c04080ad015e02c4b7581890d4225046738e7d006601ac7d290510d8e0af436083130a0e155401c89091c3e25f2019c0af0dd21cec035401b8136172c1cd83a30742103c91f80331f26386c8608f73158e06c400d866500ae00d402cc79b2475015e0d886650832103c0d9805700b200dc0e1806516ee2ad45f14059806e32dc69496452a0623ea02bc66525be00f402b91b31f26045ca9790851a5632dc9eb80591e021124914803514c6047c1af8313110634d202cc05900c5015e6958f930dd24e44a16844d1e02045c02f805701c6441401a405f807a46ca02bce1900be018c0b984571975006e04d83a321820e6c019923f0742) (q (ReplayFast.packedGroup 6 0x4487f93ec8acb1034ace4561a0022e122aecb3513224afc1b0917b06b115067c083ff07e63f7229ec0f316310a5614a89fe8a7735d47d9821104163a6202bc0571b1e08146c6452f851e291a295d11b20d9149e26c87648a472e146b08c228a4327dc6b089b68a3b1544532919c8a2708146d6450d8a1a031c0608d588a1b368c05d8e3888a738cc71c84531c6d13fe15f9567063e4ca4102886689b74dbc934919c89ab1c2491b87bb2dad134e8218c1889932b2c0778ace8987166c5a38990897750ac6588cef1a3a1aac69244b58ada2d6ca078a1289630afc87e8934895f164c30a44698db2117e880887728da2d0c378445b8b2647cc0e78621127910d631082a3039a2d72219cd7b080a3b6a217c0f30643073c16c8321165a1ee2213c5bb0f5e0d0216ace5727850abe339872a8557145c1cb40d98092090c07c94ad0b8e0362154c1c31465061e2cd940c82ff0a740d588ff1486054c50c8187145a05fc548899f01fa2484045855114dd054e0d5817f1522054c0c2899f11fe0a765548a4304ab28b40bf8a91030e03942858a7d1e5603bc28a842f1535054e516818701ca11a40d5818702fe2a440a98a7d053a03f20a9c2550aa21eec3dc81ab145a1b440068aa902a650bc38486fd0e061bfc5558a4f0f5e2a8a0a9c1ab030e03940bf8a910ede054c0958839033e15241bb8a8914ce04d485b8585149e512c5554255830e03940bf8a910f721dbc0a9812b02b220e43d891090356154453782550552116c22f85850a922a2409a85570a4e293ca7f8aaa8553070c88087bb145a1b4445c8709253e23bc37f8a89149e03a45514255830e011c0e18a2d285e078c47790f1149d06ae0bf8a91030e039452d818b05520aac12a8aa320e258ec15793c902b204ac04281ab0f661f6c1a7834b053e0c4c138830b0aa2035a157ca2d030e03943b5910108d109561548705145a296c12a899f02fe2a440c5818701ca22e42139117055e2864600880520362a6c0ac914727ee1daa157c2ab055205fc5488a5b031628b40c380e5055e4a0c15e8a4305aa4fa43dc829f0ede51dc8ac44278556061c0bf842708662aac21a92830aa6035c21d443594fa109c54484cf05521c140bf8a9114b6062c516818701ca28643bb880520362a6c7338f30886705fc5488a2d030e039452d94911485109e15582a9055e152c60042af8a960f34a1742ab945a296c0bf8a910316061c0728a4f21ae1ecc3ed834b062a290a154ca2d030e03941549419149d0aa60c380e5145a0aa455186ff08650aa6516818701ca05fc5488a5b031653040ac8085279204ac1548a190476434c157830d057a070cae742a9830e28b452d817f1522062c072808b203629bc380854b15110a7628588ff155106ae0c380e508d228b20c3c17f053a2aa451681871522290c0d580ef001a2a6c0e18ab50a2a10ba14ec29d030e28b40bf8a911172290c15585490aa2467447f90c1151229bc4cf818501d624dc49087b9010a022c3b78839143210d409584272a3243b415485770596583493a8270884f1c04516817f15222aac85b845f2a410aae0c3854915121c040bf8a9114b6062c5168a43053a1b4445c86e50aa2467437c8a6f05561a1c1bb84af084e2aac24a8555106e50bc255c5c712751256a4385fd28e1109e0bf8df915210a760c3829d084e2aa45278a4302fe2a445168ad5133e04d43e3856714b61d74555442782fe06ac5278187145a2a4428a8377234a0034a178a82835715440c3c17f030e4e045544187830e23fc0bf8a7d092a2a420c3c17f030e2aac53e8a2d152206ac52d4187884e29f40c38a5b2a924d3454d863914862a842c986df145a05fc548818b2c321ecc3ed834b06264b4c54484978e0216f20c3c6e1030e47dc4cf44958a1a267a234c9351485109e53e817f1522102e28483768357062c07994051485061e53e817f0a1a2a420bfc5471512102c52d8a43116e28b40c3817f1555061e516846908160ba42a38a890e022aa40aa80ef1536290c36c91290a9a4b64245817114fa2a8400081c30b7a176c55a417f884e1b4436e831f0dfa133c2de961901e61ec43d99405054e41dc0d587db02fe061c88e9421069215742f19314891b1b64a8d43cdadd60f32052c6dd014906267d28188891717e45c543cf89b60f3a0dbc0b5036d12269d281e881af035c9c74485819e2de223bd3ff10d511ce3d58f5888e300ac553446d90e248ea0dbc0b7036d11a62058a2d0a8e2a245218a5b0a9a153c53e8a6f0556133c230c3850c95115e07984cf026a3824a8e90ea881728b42138457081603cc2194385870a0dda22bc54d0a9e151c53e942f2c762a8c2cd8a89099e03cc6008a6f03ea293c69b83bd02621ebc52182bd06f62aac36e864b0c360e1489883770c762aa2219d5211485102e3808547151109561a2840b02164a8a129c25304aa533a205caa9145a03ac205843314f910d607594c28867290c0778f2b1536146c217c32b06ed109e2a68a7c8817144c55442aba4422a6c1558aab1ff62a842c98345285e1b9451682bf2aa6070c45a840b0e061bfc52780891545102e9108a9b05562aac7fd8aa1269a186ca17859314de1cb453e95211d2a3fe2155d221285e29bc54d86cd116e1bf418f8a2d084e1ab415591910f7e2254064840a884f28b418f86fd2442) (ReplayFast.packedGroup 6 0x214536821902b626b408a824505ea35ac0898e6e843339cc755821905ea271a0adc15b04c62f6c1928d2c84c7435c3dc876f03de2edc5ea902d039e0bd474d415b984607bc5c2404f9fd201ac172922101fa0f241a882b105aa1b94b2995d7009e148a08ad5a71655013e7f482e5244203f41e483510dca594caeb804f135a086408a815a84330cbc6b8415b96e65a1c58d40bb822a2dc2027cfe905ca03f4001922107920d4437296532bae430430d90d70f6e1e3c1e181cf04c6013c61880bb123e4e649f28109016a056c84f81cf21ae1edc3c7829f0432210c1248f8504fa0f7c5ed96871a590f7e0e78003244e07bc5f386730e9219f474b43c986ba03b48d542639ade087c9cc829f04c50f0eaeb80fd1aae575c07e8521065e34641d5c1ef17a90cbe0898e86848b35cc1038e9a8373000c12481b8844f02f40148fe924420b9407e8357044d08fe3398bd4844f12b492080ed803a4e640ff853a809b3fa401480bd24421b94026822707a208fc1a9905101da15f4256423f9fd20b9407e804d044e0f4c1e890c1081a105491086e5047e4144076835d0afa09141e1423f9fd20d44197832d128202e2113cfe924421b941728c5907560d444a0823f26ee089a1d5c6e51fd20b9482880ed075506e67118e211392283a026cfe9018e0b9407e92212182077c026835306a214ec8a5936f083a105400195d700cf077c711891f1c42283c9ba8066809b3fa4172930720a23fa491081df05ca03f406390c10dca01340dc43c3837208dc0048a72875731642be959d0d8e137ca03830a848b312c0dc423fa73246aa113c57d2355013636386c5059a0b2cace8415081a0f4429d93ed001201320dcd5d7061903b68288226818f080c0dc876280533fa417280e5048a3fa417282311fd20b9437280bd2182103420b841b244203b41f084e909b215441d294872bae58d401480c7022226b40e789f8818f031c1ab8e9100ae053c56440c78126039455240299fd20b9437680291b16053c7488d5a80530444014851f10421d0cae49185018e426c7a340ed81ca4e6411884d90aca467205ecfe905ca1b9437a80bd01ca03b411f8245a33a08c211fc5cd0c8103b60728fe905ca03b41188201a31a4672076c23f1fd208041a882e52bae03b4960830c81db3fa410082e5047e1b9437a824d0c823fa4172807101ca1b9437a92132452042400f84e30b6e0f7c07686c90b8e12cc455423f9fd208041a886e50dea0b94320826f047e09341e195f9141609142cd86c900220eac26f93e51dc204221e1cfe90dca1bd432082e5003a27c47308109016a0f0ca438230848b3fa437286f50c820d442c095f91416166c5f6847d004508feaeb823706161b1c36280dd2b3a175430e9200840309c47f482e507923fa417286e50dea08041ff823f2bae020400e8011003e0374a5993ed0b36190211fc0e5049a177c00e8011003e138c2db823f048a01bc4d180ed016e0f7c3648b810b360fcc1f292ed245633222efd5d7095a01c455243ff8dca1bd47f482e52bae0ffc12683c901ca1b9411885b789c6007c00885df2339093636380dd2dea0934ace43ff861e31c418642019fd20b9410040bd9fd20b9405e820183fe080400e8ec0845309a404840bd8dca1bd47f482e5017a0ffc2db86112b3a03741144611a31e138c7f482e5079116de1ff8fe905ca1b942f080710a7616dcace86c30dea19048c685d48b6f01f4372801109c6024c0488507020e0ac4921847b12850ffe7f482e50dca178403883ff0b6e0d5c2f7d5d7154916de7f483510b020b943728c590dea19042e4847d158e484c084447d89c656aa1ffcfe905ca1b942f080710a7611f42db85070d8e0ffa2dbcfe905ca16dc2f78ea51cc117be37286f50b9217347f482e518b225044f881db04da0d7456393ed052605ec27283428b6f1b9492d447d8dca3fa4172909b16290ffe37286f51fd20b9411484e3079312b4131d1ab06b908a6560959c817b3fa4172815900e202f20acc2431c0a0f7a05ec5ef23b20ffc37286f51fd20b948ce95d709fa14042a2861d0b6e11f404980850c2208a430a89ad0a9e0d448c7826314da02f418689c721ae1ee43b7815902ae0bd409a83c91ae511f67f486f50b6e0b9430e95d723b2151423e801d003e037436486410b92282c29d83511ca111f67f482e5021212b405a84b308fa163c2a945b785ca193408484ad016a0f7c2db83748c9b007c75283df245214ea114cfe905ca187411480908c3b004400a824d9b8a0422114cfe905ca1844aeb91d909fa14042a285ef233a014437286f50c2a0d448c782b104c64f0c05e8a6d0c82264412682832d2a163c2a984510452081c02d8b511d5108a66bf8d6d1b020aac11446158a760d7486280432356078c06e91948c2305ac94884ac8bdf1b9437a8fe905ca0f0c05a810909c6037497a922a87ff3fa417283ff0bde426430880d32d3518467f482e52be235c475c8601880a0dda2f7cfe905ca57c437285e11ae23ad42f1c3f306ed0ffe7f482e507fe01c42a083768bc3149c07e43ff80e20ddc6df8ed504863acc1ff8d708bbf1b242e386668bbb073c339838d1089176e0e780628b8b12b42dec0dd10c916e62d085f7213a198a2dbd213038d162e7fd851706ed14462888b548b070afc36f8b168b034144035457d803a))) (q (ReplayFast.packedGroup 6 0x3fa404683291c620c2c144439785d234ac6b28a7101962eba1c3c37d07a615342a884c686fb0e1c2a88259233a1524087839101ea13642a6885b020a501c08c90e7098e4df4058849b093248ec231850706fa0c2a1c3c259070e46721c8d539213a0e1e8e78420821f15242a8810f0473008413a410f84b2467426c885b070e091488b8551178608e480e8609021e130c11a8fb10ab908e612c919d09b2216c7d881e90471091600c96eb04890e1e71882590a92154426c838704ea47221c3c259233a473c12c854d0aa20f448ce9117079e131c210436785b2121211cc2591fd2467407a84d90a9a216c2a8860927624e4cb73911704722f0c167957707a254f431f942685ef1c243a887bb1e4251b4b6e42f58206501c01195d30b2201aa13ac5a904e9098e00c824484b31544748825907320e8c26c885b0a920ab49c98262855b078c0da82758472089a131d38905e909661d184d910b6154413a800d04b2000ca2a942b04c615244c58343003a1534b738221037a4b6c91286e905ee11dc84282ac852728bc6cf82f684c7098c1cc84d910b653e4726940684b3098c1cc84d910b60a4c90185490aa25324149827504c60e8c1bf84d910b617cc00686d30dca1ba437582591a550a4e13a8293068746348e0429389b2216c2a896e70466024c29f427584c60e641d184d910b609d48ed8de884eb0e8c26c885b1b621b9436985510a9227840e183a328560a4ca2a834284b35154a158bf305d209d480f8a8b295e1d4c12c43438dd61b9469586e907460dfc2a6832f8c520bde5eb8d0919de34945998c1e8527278401b8bba84c70e8c26c885b05261ba46d882930a920e641d184d910b6040ca0382f706620c2c00c82628617008ca7b96b285ef0a4c37484d910b6154412396e685270e640bb82f709b2216c2a893932dce0a4c1a1823705e90bde0bb83a309b2216c2a88549280e078c3c081b124622b7a17ac10300450bc6a1584bb0c3e31ac64e8c7d0d563252155c04b008e4672144c491002617ca13ec8750f6604b2131c1e3115109160f193928463020c21e42278cca393c334421987f20dda0e4c00d03420bc40ad80011eca3cfc6cd8f691c5e081c22c8a7083732abc1bb41a5916a2bfa0c1ca5d03162a4a0adc183139905662ce95b28267134c5b3412f98be5004689412d85a6121208ac04b007a1082089c6c724c503b62c98621039103668cc86e920ba01643498e56817b1ba426f85732dca4e44a74871d02ee0f441e993310a960424224865d073902ae37584e08123000c17640679be63fbc105901680b706cc0d8944121e10136947830a806359549cd8268805b05642f0400382fe000c0168fe905ca26b4018804d0a9a1442027d19d0096199a026cfe916ce0b942c589ac80631b8c37a863906ed00b600186e30dea18e47f482e5005a01c401886e30dea3fa4172804d01fa013c2a78fe905ca1b8c37a804d0c6a18e41bb805b055614244f1405b855627ba027c6350c720ddc1d7804f099640ac219404f8dc6138431c805b009e17142f88b1480b714042b584c50881013e2c796630212138c06e812d27f9013601886e30dea18d431c8fe905ca138426c85510a92013429384371bce16e44b682bd09ae4452026cfe90aa2136417295d70dea4674333851d22de597c02284ad1a762a92018c6e30dea18d431c8fe905ca138407292ed0aa2467426c84db0766597cace804b008a17fc2f885c50bdd00b60168002805f0ed40228270805b00bc0e78fe905ca1b8c27086f50c6a18e41bb802d09b2136c01880e50aa246742a686670996012c6d980eb13e500c61bb81cf0aa21534018838713ba145c655403189b600c444080d91b5900c628e8d6e805b073c7f482e501fa08c40168685075e35ec17b8ea2805b3fa4172861b06ee08c401685170a9e0e5a017c6e30dea18d431c861b1fd20b941bb805b13760da44ee8551046200b64f29027064100ae0e780298c421d7a004c3130961000e05e80290006154402683631fd202f40018029009a0ca494980bd0006154486086e51fd20b94014804d0a4e10342a4824307a6111c55c81ff0822105491088810a9a13a41f0802b001200b47a38f4308ba114a004cfe905ca02f41f09221000615342a886e50052013429390c1082a10342088ab903fe152412183d3088e00ac44084e9001200b60178e3b1ab638f471f802d006100be017814d1b163c4c0558f110063044c14440099c4a3cec2868f471dee3d0c18b8f451c561204018835106ce4c2c7a08391025e00243f2402b89d21bb4015804f01da0614033809081db2d9c0e78ca6812338946ce8d971b12368c6ac8da1006201440d2930b06ce04cc87b4067840e044c7a68e2d1df23d3c98785011ea5013e4d681cf13b500ae2b182070056013c0898fc32309013e7a68e2d08b23d3a026c55109b2488486086e51fd20b948ce840d08360e94b1a95d72b3a4e64076835701262a92004c0512cd1000e01480bd244243047f482e501fa089caeb800922964dbc20e8415000602f48608009082a10747f482e526de452caeb822701fa00a40dc400380ce000a004cfe905ca575c11380fd005202f491086e52ca600240ef853b242604240088091154900267f482e50dca00a407e96532bae089c026806b017a48841e4835105620b540278009231e) (q (ReplayFast.packedGroup 6 0x1be26c86e9002e01bc0198549029202340834149a18a16a4962410787e20bd2073c08d002e00cc1f8868b260616848ad84e5004501be005854d002e008401983f100de039c7bb808d0dd213642a8919d1326034c16740e78b3616842d481f1004a039c0358bc281cf0bbc0d08f6f017b056c07789ca811b15440058021002e00cc0098011059e01bc26c942d0b360ee40f8854d0996023414f80bd01ce003402582e907f1039e60583ca817b01bc01e8dbd157d0236005854d0066005c03784cb004213640098011059e50b40f8808d007a513a046c00b002e1364019801300220b3ca16859b077200840468107008a0bbc1fc408d8026003c010800b04e2072402582ef043101be00b80d90083003c1224033802e1ebc2a88549002e08ec374919914124fc49279407000a1642010c017000600842a891990a9200cc11d8a09249e4fc2019c0170aa2152411c800302be002c71892cb25460fec0818040802f136400b80030aa200842bb80330dd2091c56f87f31491016681282688067005c374854913d200cc82882d48067005c9a680030dd2016471884ab0065016602c80338066467202cc0170016154437480210aea15244f48f17255d00ce00b8437215900869a690ad092a4f0c073919c802f15240108155011a154400681c30a9a00cc0078017015a254407c819b11ba23bc493833120a100ce26c86e9004205542a8808d2052003401b854d001600cc0ed806f05da1d1430193d5048e0cd41998a0509960d84049960d00b2100472b84a50c8a40fc818903b206e0fd472e81631e4d02360c2808c806700842a8800d0dd2136486281e300421544155800c8043262c05e81850a9a1544010829f2bf60f2a010c033017a00842a4814909b2072437481050206008c1048e5701720f642834209866e08cc07541c9802a4f445e141858dd25464198857320a227a472b4149817a00cc0108551020e024a092c3db0c89041e03e8015008a2f0a010c6e900161364009802129c60b2c3338549254902f6019808d8dd2002c26c8551048e02f413790c5020e03dc07a808d00d60102083c6e9233a012c91a85cb0f4e3dda05ec55100b70d8c10040498aa22b7a020c023059e4134a9f40338a9a002c2a884cb09b2016c2a8800b020e152481480330026004416781490a9a010417685fb1e4a40d476680bd04fd0106a168015001e004c0248047008200ec50585ab08460162083c7d300b500ce176803281d737a418d830c8067016c2a8854d0dd2002c3a2854927aa03ac2fd84cb01263c94019814d1cb503ae5ad819a817b03ac3fb8b3080b7002c2a682ef0342056c2a88033899617ec7b5400b89b2002c01983a3074a016c3758d050a9a29d400e80172bae041c06e8ffd1ff602f4319818502aa04920c2d0ed2c1a091c64f412585de06840ad82091d1102f6019855100b620d4005854d09b229d42a48e911a0a041c2bc90d51ff6575c176895a80b702f413181c9030a03bc6958033074650ac1d2839906fe15442a68549037e09640e18125004609d402d8a11065d09662a4854d0392061407780bd00660e8c00585510526345412c4293837e34aca15837f18160a4a092c01d00660e8c1d281e2817b098c0928033074a0e642a884d90dd2264c01180d9024a061407781c9001602f4a79855114221ba41318d2b0b2600cc1cc83a306fe00742be8343038648da131c033074a0e8c1314259a10a1a641768b24830b152412c80330732002c2a88185047634dc36295d7061d061614a854d00660e8c005818513de26dc4fe89c70ace27aa0c2c033074609642a681c9074a0e642a88185055a003214ac12504b215340e480330746002c2a880bd0f5e303c14a8329030b34240c2831086530a54a158bd1001a070c1944295852a27ec94c860c86530bdc28c8cb286232db46778c1f01d644d2144c06b1cad0966019825909b2002c1d1812508da15dc068425980660e8c68f81c90aa24aa469080370c19063e8f88270824b15340c780ef031e072401983a306fe002c69582590e0204942a489ec84b315446058d2b048728bc6cf41258e0204942a48b62824b154401983a31816002c17783a507320dfc0758be50dfe1c0c2c989351a861edc3d9812510861f6c2e181c318be30ac69794f70675063e0e4800b00660e8ca1583a5073215441218b6d1816315c4fd8bd71a12063c15f8e01183e03ac893911506261c047268cee8487341c28c89f88393002c0acc0032545049600b80f8806746740058033021f011c8724033801600cc951800b11ce15448ce836304de080c2a680330a92090c08791cf096d043e1b19177039100ce2a8800d0016239c8ce854d00060d8c019863f22ee184c212403393e20f9c505400b8aa2136442d8259233a15240878391001625040198bc313e20494a308962824b0d8c138403387a205640f482711cd22902005c37d07ae0f4c1e884d910b615440498259233a1524087839101ea0c44144800315e6049400580370652254401988f519f61d42194c00d006e01645638cfb2a062eea005cd2b06522f0c02c89f1210a18fc517800b15510ca645d80cb122104961448003070e0df41eb83d104b2467409283510852160431f89f117850a2626c885b0aa2024c12c8311070e0df41eb83d1233a1524087839101ea05541cb86e52442) (ReplayFast.packedGroup 6 0x97433a897481d31e8407380210b360d1c0e180e883931ecc0e441bf91ae51b447941a980420676077821881d302f403a8079119a57140bf403391d61f249d7892501d200cc010800d0f661e840e1946d11ee06fc46040e98aa203a2019c0bd01d221f43f087b301ce01cc11d80330b4e174c073854b02f208ec0e182d3057a434c6d2840e8067039c3d980e9017a00840bc8345006505e627381c305a60af42a8816b879a0ef2074c7c901ce01cc074817902d62514122891b033a109c4aa416b81d22094010807700f63dfc0b581a90a9603bc4ae41a980ee1da403a902d11b505ae03d8077104a3dfc0bc87c9035216b407388db128e4ebc0b541a981ce166c0398427035105e6126817903860964113825b83861e8405e80210dda01d403c825b05460a7212cc7a1017a01d403c88c704b60a8c456424d8f4202f403a8975049a231c78e88ac849b25d43d080bd00ea01e411389b11e3a2292113c8bf00ee1da403a902c82f31da403b807502f21e8405e807500f2089c46f95c71159089e03d8077104a3dfc010809d0a96257a074c02108a206740748227013a25d2113c7b30f42070c0df81c9917e51b446040e988a207240e180e88393003401040e988a21ecc3b480e928da0722074c8250f92039c05e807300f22394469815b20de03a446b41f191be51b447c41bf80ea01e4a2c419d81de0082073c021017a0d140aa40bd804207c4010819d017a257c47580e71466255a0cec021037e05fc78789790b32067405e93630de200dc317871f06ee0e841cd822703ef595470d419d82fe06fc010896b0a2a3c3c1bb8979021b438492c8e1a81870e8c1bb40bd804224e407781bf02fe043448686d90de23c3c4bc8975004201dc03c80370c5e3a8438f837703860e849f1819d129e23340618677017a26320dfc1bf03ed09169d788de84332414a3688e4841323949d7892283ef00840f8c0ef12e906fe43a87b30ed206fa0e4c07700ea40b447c41bf91d62434010807700ea51b40e1809d0aa240b44ab415b80ee01ec0ad41a98f9201dc03c81a911a60bfc46b41a98f924ebc3d98769004201dc03a88f328da40b40e183471235068611d8427098505e645f902d118d056e46f8f7f11c102f601086fd0d9601d403c9464804302f449c815b004223320adc15b017a06aa0adc15b039623aa0adc2a300ee01d403c825b0f4a1dbc7c5815b205a02bc480854d11f1056e151807500f2096c3d2876f1f161e7c884807700f62d9c2a388e11efe153446f4149839605fa057c2bf00ea01e415181cb035100864c481490042056c05780bd00ee01ec03a817911c223645b388df099e062c6324179815e255c03b8075205a039c3b588fd22025862073c07700f601d40734163a75e041a0a4c14912d6056e0b1815b00ee01ec03a8f7f10561dc481688ea82c715344ab4149817a02bc4c4807300ee01ec03a816312ca24fc4788f8b03161dac3b3876f18ca440488481490fbe133c29889590aaa521c4899407124224d4a36834f114603940e1829f233a040c138836b008a0c2a0b1c07700f6058c7c587672212425c0adc95f015f02bc0ad88f102b6262405e854711b22d9c7c5818b0ede1f7c80292d282b702f403b8075121a056c2a4892d205a03cc6ca415b82f226240ad80bd00ee01ec7c5818b0ede1f7c1a58313278614dc29a927b1e0905e62a3890d00ee01d40d087b90ede40b40bc41a18a8e58640bc415b921a02bc05e893f02b6151c4b7415b9f161dac88096190a922562057c0bd127202bc0ad86fd00ee01e47c587670ee2466c17e854b129e066c0cec925079a25d20cdc6cd1ef105ae48b83cd129902be05e80af02b61bf40b5854b079a151c4a489690ce61b3403d80751026200c232838d02f31524665416b82d6151c60c416b80ee01e417e87cd0ede23ac03b8075205a15244ab415b82c6152c4c0815b0a8e25aa0adc6fd129e19bc03d80791f161db43b8885d02b5058e05e893882b7196c3528708829301dc03c919b029224bc4b282fd123905268cd910900ee01ec03c90970a66413c49441079bf6234a07bc1cb1159039e7bf8823205902f60018988815f151c49940338dda00ca046c24901071bb4032405b8102020c05780b12ad100ce019929305d2016c27a803280b70234019805b0016153405e80f70a920ddc07381070212132c6b24109987a062c65641078a9203dc0aa800d0472078a073d09d00da4d6a046c033001602347b5837701ce0fac7b340e79ed6039c1fb8f6481cf0daca56408d801601be2a684ca8067002c8ce965f0a92136402d854d00de02340a180170212041c99d8033281e141ca0f86c123fe039c48190552676047c1f78c3f0936198c0aa8bf30c8607da019d05526760dfc1b583dd213a0ecc025800d037e34ac4958bf325aa51541788032820f0ba48ce800b00b615340468f1701ce42a492a40e780164674b2f85490286256a046c1052bae05ac177895a80df05e42a480170a9a15e42519055235e0674005919d2cbe050caa390bd0aaa45bc78b805b1cc201bc1d9804b007e072400691cb011a1b148ff8a4d120502363319639283a0fbc6958c95193a4c748a4406f86e2198c0aa895b023e0fbc5d28c35193a218464240339b3e12ea00bc08d0066005c00580e700de0fc437484d9005a199c2cd824d1eed))))) (q (q (q (ReplayFast.packedGroup 6 0xbdc3458ceb006e0bfc48388c30ea90bfe345830b2906153c006915d06161a0437382ff0a9e4db400642ff85fe5832185d66d06220cc41ca80ef05ee303c1dc86ed006e0c2c26b8c7e86230ee437380ef05ee1c6c3458ceb006e157ca41830b1186395a185c51514bd0bfe2b8905c85ef15cc358830b0a9600340e182ff0a8e03bc93b8bd10dda152417b8a4b1966142c34f8b8d15690bde36582f70e06333c60c430b8a9603bc17f85470616152401b800d03862ad434f430b81de0bfc2a38b670a1615245a942ff8d625b942b993310a96027497987a72821026604c80ce85fb197c85f4165854614ac0b242f18b3a166c6318ac700462aec2eb418385e2060a17ac4792766289a178cd2b07fa07bc0c58b9484575bac115418f95be5a4c0098093031d0bbe2cd96ed04761d04705918085cb535493391e085ab15b4156cb0122510aae02394d6852b09e48f54293a7f6027213fc1db27be027213bc1df001909d6862957f221a13da12ec4190d4e1acc8cb41998dd25464a7683310d6227a42bb80118286522c00840878b3217542e886e708f209d412e80870e361c641a8819909e61404b5a4199962243cc0cc40878dce16642e882750baa11e49ea85f7227e09dc588808684ef1b9c2cc85d104ea175423c84f5010d09d61aa90a50e364e4c75b425d8dce16648a38b110baa153c2e89657290609741a8871d0b02395a131c515199509764eb84790251021e1f78376806b000c01a808684b743cc97282ce810f1b1454340358d8a175404386c7290600d412d869527261b04577425ba7261b14360871b0c321c644438335094625da043c7ad2852466423792fe800f001c0434259800e12e2126c00708e1091600383c6844f001c8ab4219800e4862104c0070e4d07de003875a83e3001c8de41c9800e421a0dfc699146e126c45e8e0c83570e340e786730bba1adc35c85c3282e0e020d4d19b221204d45948fb680634e5c018419d93e21824ae841758afe3d5a08dd16118c1041e0b685710b1d00260ac8cff02ea33b45448bc50012311c1728b7f020e33d2004c11b198a33fc5b08bc502ea33b4370934d2746186c67a8a890dbe07bc5748af5033a304c4f480f300122c320ced3250f7e1f043d987c90fba2b8a08dcbc502ea33b467f8b610dc247dc623934d27462a2430d8cf503de2ba408d417596c205d46748083178a2a241b4854f194905d60ba8cc50a12020a0bccad1188d05d65b08083178a2a241b485511949046e00b8af4810733fc0418cfd06ee046caa48cec8237046c67b866d2abe2d849a6861b0bb62a2208dc11b02e9017e382805e82eb2d8467a8a89178a47cc0f781638b061ec208dc639262503de04594028107020c1bb80f70662397c0778ced02c602740e18bc516c233a408d832b1569058e2a7855119d2046e2858cc481ef2d8407b80ef178a33b41d0871f0236153c674411b8a162ad41548cc481ef304c0348ca516c2070c82188ef0f7619bc43e8cf715121cbc7878cf48107020c07b8b61188e0ddc08d8c130a9a33140798e411789046e6528c1316c2058c0fc8677013a2bd40e1811b20861eec43e86f1065640749d6416391de070c04e8ced2d5606aa07bc0f702b504b628580f31c1d03de0418b6118260ddca0483a119ea1c7c36b86f110ea1ecc82181c302420552041c0f70106056c4b0842702a903de0ad808306ee502467a86d707421c7c378887516c21b2c07b94e12abe217a07bc3a10e3e04840e180f70aa23312041c12d06ee020c04e81c316c22bd45e28ca5057e2ad433b832b0e3e33141bf80f3214104b6096815b81de33b2096c09d03b2070c0aa84070e3e2d8455a8bc482371b6408d86371912055208dc6d71781041e51d80ca81ef03cc28582d9049e3852074d1d9217d01b61628b36807701b401d80712766046c90b8ed081cf0f941bb40bd8d324ab414d8b3515f102be2e8925f0c89028e31f86450b9a1082050d47f288a2ad4051409983ce04b203dcd2b17ae291458f9053170d01e69f0809c802305140a1801101d501d61bf95ec80e70cc411d93a72c1e0c340ba8cde80671884a26402191c609dc8a64007800e229c0108255000f01cc4c68021017a00cc43a890d0db21bc4317862b01ce3c3c4bc85a1000e22543ed942102ca19e48008665118a07dc465407381ce02f4010803310ea3c3c4bc800725d2017446680af1219001e49288eb00f202f4486906f0f964404010912b006621d436c86f10f7e58441068099000e0284039944928de4362039c079004202f4486906f0f9611a401988750db21bc489587bf2c220834457403380e6070c03a80330042003407380bd068a01de21d86a880671f2405e80770066041c46b403380e6070c01987c900424ebc47986d90de23a84077820880e703a403d80e700ea1ecc0f8807311a605e40d440738f6601ec0f8807301ce01d401980210db251b4378861b01de23942cd83cd2bde34da039c0e900ea1ecc07380bd068a00840398341033903a63e487b3017a01dc0b181be80f701ec2a38769238a02f203dc07b00ee20947bf84e90f66056ca3688fc80eb039c010807501d20724126825904b60862074c07501d2231c07b88de81d3039c01081c301d2086609081d38a1e0dda074c24d00eb03a403a88cd11d6074c4ba407581d21e8403a80790392) (q (ReplayFast.packedGroup 6 0x5062cd86e92dd605043a0819304f2107a0c9c6ed01ba191430d80a10b3601e40c7c1c30302033a0a0c0a12dd6166c3748141031e09e415985ce831f166c03c81c30dda186c2428181956a2b920a0c0dd0476166c37680fb0c8a0a5206ec0a10dd206042cc807b0d164c0ca5b90bf0282033cb5c837301ba08f4540829304f2070c30d818e81bb060403d868b0dd252dcb5c80dd03261e542808e58832706f427e85a481bb01ec345915b0302166413f908126060fc45f080dd0045063e3768ab5173506060508181024e0ee20c0c72f00f505ce165928482671bb49d68bb50de221d43d981330a16301c8218484828351cc70d41278a1e098a050c54f0142003403d81270032003cb7581e4824f01ec0a0812682d70ce405c41279cbe00440bb913681d7070c068d0431bb60b62050c0a100221bb403d82d101a228bc3768485156a070c0b840d193aa028606880a1019d0346068801100f60b4407d81c3156a033a068c07b0dd2166c58880110dda0ba416880fb2dd6151c30d80830e3e0bbc9fa93d504ca256c2c4889a8143004403d82d101f6070c05087bb10fa2f6c3768f0f05390286b75904305b20b4c70382bd0123109c0b54087a88a097203dc01102a9006e00d931e80c3006ca7a4035860e1c1422d401bab06006c01a8017033100d619887610aa5006e00d92772906085a012c4852d5e30aa00dc0a10006006c0128a2f006a0cc44468011181634ac03d8001008307bc0bf403580220d6401786e9008237b2017c1df0301009600180a10c7d006e1a9877b06a602440c9858119bd004637680110036153c2a6802f004a16240ca80352962166c93b8a55217d0096012801b0d0200bc2b684b30b1d0096012802f0022006c2a6854f05ee1bb43228061010e408cb05408786de166c7eb918127ea096c17e40619cbe006a012c0250022006c0b881db05ee0cc4828807306020d740598f8501d500be06880350036560c2b6802f2046163a01ac0250036153cac191291cbe4aec0c7401b81a200d40c28011004a006c030901d05ea4d02030c1850022009400d809d13ea4e4c37480610d86167c12382690562021c8a7401b806a0614008802503b2076c928801b00d6172427282cf2a7e008a01ac6e9030a0044012812702e600d40ec81db00d6021e19a83332c1a395c64b9422806b049c374818502e6009419a8011272658340db8c9705ee4f5401a86ed08423c0a01ac011013a009417b918d074209bc043803500c203ec2cf860482e7049c0c28011004a05cc04e826904e211ec0ce4173824e00944a080d9004a00440ed81d912820cd419986e9030a57441368edf192e15d4a1141278dd2061400880250dda1c7438d812712820d641ae82ed0326075c00b818f228a1a5c01b89f504da08a423d920903862ed40b98b9b156a2d120b9c03703861bb421484210b9213e4a1682bd04fa1bc2093c02505621ba438e81850511018637694a101390096012854f0aa22b0c0088025024e153c17b80d113c250242a8803728fe01842859510824f034437482f7066253a4a7684730e35034600880a1add60362012c0a101a21ba4093856f004a325c0db858f032e12d2093c0d1143a397c050c2f702e60344008809d20b24254a1d89e10386049c05094830a0505ce008809d0dd23a9422a84d9218a0aacb2484f6824f32dc01b86ed04ba2d12050c09d038600dc05040d180220274ac186e906621c6ca74874520a20bdc376847321da43c436382cd0aa6592417690952391026637680988107186c9358622804b1c74253871a802300440c2806b01b1004637480d101de0bdc01280370e1600441f080830e02049c00586e902e6453c18980ef17a200dc17b870b07c2020c380947f0de24e346c98873057e1ef416f4173816e0bdc199877b15e626540778bd1006e1c2c1f080830e0205cc005947f271a364c9bc826882e700dca63875081a300940598b6501624e0c0684025830a0044012802f80d615b44cb81730b1d009617b802501de0cd437380370e1600441f080830e0200bc093d4c704ea335a017c63301de520c01b82f70e160f84041870100161a7c36c8751118602e2012d6a70dce1c6c01288c90d2d0096a63803705ee1c2c00883e101061c0437687551435004617b801105fe00941988a090dd227a439d4025804a03bc17f86ed2252005c63f4025802259b4012800d005e49440f493051fc20fb2017c49b09890096012849b089d00960088025260a1ba41ba4025805e004437680252cda0ee4376822305da049c591402f80220bfcb36828f06160c4434e84a506361544125835d0e2a0ee46278bed293200ba125c6ed004a0ee4111835104950c6e147801106221a74252830b2cda0ee4006925103590c4634882ff13a20a3c46480b886170a3c188917306150a3e1478bfa8623126c861430b8dda132c2a880ef18fd0bfe17f80ef05ee33b40679583183a1ba42a6845719a90bfe07786ed18fe1ba413ac4d904ea0bae2a8800c844700ec1fa401185fe0c2ca4182f706221a2c111833105d631b42b8801084470bdc07783110d1633ac01b82ff298e0c2c18d832904461d545c14329806e1d545ef42238d96204c42e87090f9e088c2b692cc86371bb43aa84c8862344a418542ff861644a418582ff06031a04a41833105d6414418042ff81de) (ReplayFast.packedGroup 6 0x2f545d68bdb1726164c01982a305c6554c41e8fa108b21ae48848ae10a5905ce3e88003269a186ca6a87b70f1e05cc518906d1a3105cea6a87b70f46210c001939d196a075462d416da1122adc5828acd08b62bfa094ce5f05aa4d340538129225217dc1398640825342b495c856d06ee050c083934d28e217e4094817e828742b4001814302da0c8a0a1d34d2c1610742c38a390965041e05381df2a920b5408380a7269a077caa483770b9a4e8c84a8ea50a8e42bc76a854d0a9e1634b3181430eee39e2083c0a70086153c04a40a7a25215b4053849b00061b8438e96091c624aba053c107035a227c0b9856d28e212942c786e1014e1c720d6d54905a905ce0b9817b020e012c9a685cd03d2153c2a683b682f722ac210837682e7041c856934d249242bcb054107820e14bc00182b8820f09c4134854f04d605cc083817b0ade51c44d082ac82f702e4943956082e71b842c3871d256251c20aac2090fe104a62a08b81147e2b741f28512824b151c00440f58016136494440dd80fa1634094407d960e003e0f892510a9a003c071837702f6146c28a89ad01ba26d2007c55103e2070c0718377001e01f41cf85cd0a9a132c09280f5006e055428a81ad16ce511c0b98229080a299c123829f18960d441e08de91831091e26c828d0206141489642298b9a00dc6fa906504523fc20b9d1bf02e508a601b85cd0a9213d40048eed0452082c80c809306ae39ac0a88f8e845329ac2188a8e82e74874b2a8adf03b9055607181f100fa17342a680f5006e132c0aa40f581ea038a0aac3771bae101481d412581c6055407ad6eb0a9a132c0f8807d0b9a0e7c2e5800f06ee06b498480f509b205ca07ad0d10c0e127485f407d8a9a038c3768377099601f40aa8fd7115615242dc864480fb01f437684cb06ee379409288aa80fb132c00781f101c61bb41bb84d9233a03d46f2807d08aa077432281b30b4501f62a488ab213a2b1c03e828d1cfa359428a894a801f038c009800f002a0eb45e142238106449457386f083f353540bf41f181c602740f8885325de28d20f8c37701c602742a7812683a7152c00441cd8a9200220e4c0c9039105c6b0c8cd481c7038c077837702e2073400681c30a2a2f1c0c78ab4839b05c41bb8551024d05c60b881c30a9a038c07786ed06ee143c5d9920f15690676174803a831f0ddc0bdc62f02fd02f6b7580bd02f605e688880b882e71b24a7b87a682a7122ca35412d8dfa063a061c2bf063e1ed202ecc1102fd004602985ea8013030c67e8bc500ba2d8400882bf00121bf4471854d198900460968173002205e4623800916c22f1457a8b2102fd04b60618cfd00ba153c0fc805d025a15349d18bc5198a00245b0815319ea03cc0f782a682e7030c67e415b87120dda061c011188e05cc0ad8b610186020c67f8bc515a2104a0b9c05d02b600440aa96eb16c2030c0418cff0dfa15ec12786cb198a05cc5e280f30b763904609412d8022311a061c54d00bb004402e8ce9188e2d84609818b018633f42858cc5025a070c519815a825b0b0479e87b481872d8460982c10022311c0c586d122a600246fb8319033a55743ed87b501ca03cc3e481c3198a56ec8ce822104a2154457a81f9075a5b9a02ecce900ba00245e2805d00221b746238b6102fe062c18f82bf0eb21ed40f781cf19ea4e8c676405d978a07340088cfd013633a402e812d0a161c7c31780c3198907365e2825519f90046001801102b633f2008c00319fa2d840018931002233fc37e86d5039a05ce00681c3178a117c55a873302e605fc317862506ee407467a41cd96c22f14096871f07520e840e98cc4825b0afc06e812d1989069e0c594d083370734aed417d8d9a19cc0cd908b1ff2432c39c86b7287905ce5e48af481bf16a400e823d059605cc06f9440813703bc62a809b0106154404d8083002e09da04dc0ef1a46055407786ed0446026c0d393b51fd6218444a889702fa1ecc3e487c1145e28c468381f12d7e091c9278efd04aa1b6410696110c1d07c6110823b20de30720d3c24b02aa03bc0d3822301360c7c1148f090192192436c86ed145e28c4b0d825512e6183c10682a1058a07c2125c0ef063e088c1148f0902fa529c2aa867928f622543d98d07048f1bb4907858f098200340e1946d24c908a618f86d90fb254ec114409b8db24ca404d86790453155430d86ed145e21349074223834e0c7c0aa86d90de20cfc448887310fa1ef43f0834904f6124c18f86491e120584064868303cf1f5c0fb805105b5069e18f85d90db21bb451782550de207bc43987bd05b502363858bef0dda121460e81e7011a069a0f8c87f0eb2219c249868302c220cc0f841a797aa31540aa81a70bb25a2210cc0c902c207220d3c6d50c9234642d081a704324aac3e587c10919086632482210cca19e4a05863110fd069e36a932723ba44ac9948493034e49b210bc53d17650796242817f116a1df20b3c16707e6123c10c41d7956a2dba0decd1b0cf6348a0dbc2352bbe09b20cec3192321064e02d81a0831f1b3442f87bf22f105063c6873481bb0aa455a40a1934e4b1a041c07b010603bc66a8083014203bc06780dd0267142c0798bc7151a514c68140838142037404180fb038604ca041c141047a588434886e90e82538c05080dd2d42166c07d8083031d))) (q (ReplayFast.packedGroup 6 0x3be0028d1281d700145e740e3800a34d206ec005197d03460028be8819f0014672409f800a30aa04ec0051811026e0028ace81330014538408d800a2912043c00514fd020e0028ce080f7153c03cc0052bf50186176806080b300146974037800a2f92007c005161100360de8d18800b0164007808302fe01641bb862f006e01e42cd8005010e00340d786ed0c8a02348c0807b217e0be40ce8a371645016601b805900f202642a68083010e001426182210326033c04d87b10f76466c43e8b5f0b6a11d4b4e90de813703ac006409980b2002c046c087001a070c03c80cf006e016400280830326023404c8b5f10ea1ecc82181d4813300149d6408d806e016400280790106064c043800d0386033ca1c808316be21d440d8c06810f00dc03c808d02420164b7585510106166c213926b0c36070c0678005010d023600286ed0c8a05fc1bb862f006e01e40678059000a4e540c381c30106064c043cb5f10ea1ecc068407980b203bc071800b00f2033c00286ed145e3cac5108bb3047e04cc2a78baa80f303bc02c80e30016085c067800502fe01e42a7800d03865a1455a407981de0164071800b042e026c00288c9019e04cc09b4069885612f202cc0cf000a05fc077805903be003403480790c4a33442a7813280f305fc03c81cb00d201640ef800d000a03bc376863f19aa35242a78e8f229901e602c80ef15fd01a602c81df05d501660bf8059039601a40418551001e0cac55a808680d30014a818079031e01a42da4079800a540c0bf805903962ad45af8be710ea01a43d985511dca0b62034c6fd02fe01640e580050d9601a455a845f042a16ba034c00508ea5114b224059800a016400681c309ba027a02cc037000a05fc07d8b050aa2070c787816d27dd00ee1518b92800b00ec00280788077153c01d80ef00d1001601b80052c3608ec2d08131231200ec07186eb011a01f4b5082cd00b20f5c375959d020a1dd2046c54f006e00142a580090b4200ec07780e30016586c33c809901be02744c7861b185e4f6c2ab8d06800b00ec07780050a9e01a62a89310800b00dc046800500d2168437584df0f4e1b22002c08d00d200dc01d80e31dfe16843768239013a1bac1eb898f2d82186c33c868d0d1e037483d93db06261554002866924aa57ca06ec037007603bc071808d0b4208e404e898f0c3601a40e18099025102762d0965503f61a3c332408d807602640778bef013a19e40d6808d067d027637580370b421994b2a803b01c60f5c30c4099806e020c1ca855128e64a5c2a485b880fb1b248c4813106f204c411d854280f309dc01dc07906ee003c0938079006e07c40a985a1007601ec03e95df056a49442e6854f04c2151cb108b8f227e05ea03ec03703e216840a98079001e05fc01d807b0b9a01f40cb80830132153c2a3835d171e037434685f516224db41bb91ed24a2131404e40dd86ee42fcb10908123da2be42239251098a384c04ec4411ad20f8c5ce815104162ef204cc03703e216840a98079001e00ec03d8ea5212a1ddc04c91ed23d600f42a781f10362173403e819706ee027485f854706ba2e3c1ea90b307dd02760cb85f71ace071cb4f8e78813300dc0f890950e8228a42a78547088d01ee01b800f00fa065c03d8fd702fe153c8c08b570e8247b493c899880f7153c8c093732b7900ee0bf807906ee18bc01b81530b421bb4174807b00763ccc643407b80f2003c1bb803702fe18bc287822310f61e3c43a87b30dda0ba40f881c30b42173479980992c4217dc142935b043e4ecc03d8a5281331734007837702fe18bc287822310ea1ecc37682e9038606c48f6807b23d621a4529803d01ba372a03dc03722b2026201bc037001e002c03d810d2a06050c01b8551013a070c65b81f2821b050c01b800f0aa2043404e40378dda12140a1817103ae07c40e18037030107c677181f080f31664086807883af00dc03d817116be21d43d981d7019e142ca3341f3806e1d4412e8b7683af00dc03d8b5f10f6213c0bf86bf176e33747318cda83ab142c60c41718a9e151c0a1809d038605c403d86ed19f632f4242817100f607cc01b841882e300dc89288750f66050c2a7809d038615340b880371d8659120b8c6ed06ce03cc242414382e209dc2a8803701de0754b22814283ab531c0b8c17103aa03bc0a1417180f603bc68f8037224a21d40b881d501de334c5ba87b32c32364c7f141d58016038a0b8c0ef006e449443a86ed17aa121407787b322ce05c42a88cae835b03bc691418f8e3e0e840c741739e6609a20a6c23b01be327a09cd0770271050e0418d22826f29e40418c2f0daa3344787862525d621ec4398ab5180a213c3de8abd25c6444c11781368253075c5ec4107820e406ca67410784ae50043b5876f22021f7c16c8253069d029e07990ea806744a40a18377269a00cc0ac85f9014e000c15d8129020e42b42a386e10ada2c541569407023e47ec0bf8b81062e0fcc564814d00ad050e0948033269a42b437084170ada2c54b05412980664d342fe831c806742b400182e70252050c019416d956e03cc5764143a69a1044856811d2c1500ce0948ffb014e4d3431d810b0286041c2a3857b02f61304004817f1476000c15d8b8102da000c01980bb16e22dac21a8b3a80671f44001908905764d3430d86ed02e6) (q (ReplayFast.packedGroup 6 0x1a440a881d5004a027c0b58a08804b071c0ea81c30dd201e43a0842b090a009412c871d256e2b7a012d0430f62442417986e90102155438e83130049020609a853080ff075401b817f01521212017ca2f0c7e0bb4017407b94f613bc1584073806a07ea030c40b010501360718137006e04b4242402b88621b4437f929f110a1f14880882910ae195432c86b50d6e088483f82d30256070c18691e31fed009e26581d7056640d200fc02b0a9e0bac013812500c201eca30804d2dd6166c2c381b720fa007c0398192809b009c03082eb00fe02fc48a802b00f607640ed93710a9e5184026812509120ad42c381fd046a4eec45082e2809b0264166804c80ff009c01581250a9e09cc030807b28c2076c17582b50b9a10442a6858d0b0e020402686c101ae565403f94e904560b8a026cfa50312013413093a8810301842c3854d00f6186c0928027015a034c9c7407b85d6018401580270a9e161c03d85d70baa1044a07407b80f64e4c1d3841707363a44b738c6304e247047b980812c1a04eca7c407ba72a105c30440618056049401382eb0a9e021c2a680a3016209a41108061046a01ec30490bf07364aca03dc02b024a153c15a807b03f601642cb8701046a06b40578657026621748fe40b18146021c9c9854d024a009c2a782b52c1a02c457980b3015e049a058c02b010e028c092802705d6166c304801f0ae242f43c440af80b209cc0d684311dd21244009801d01fd028e013802b010e4e4c04c854f251e0b3c8d480a32dce369400986c5015d028e01580872726009c04c82cf251e46a41ad8237015e1b14af18a6905d902660ca928f017208cc1334087804e00ac2a782b500c208d4043854d01fa02640c981ad05da3b4a04cc08700c200ac24280270a9e0ad4051858f006e0264176825d08c5028e175854d01fa009c0ca909b028a0492043c06100561214013854f056a065c534854d024a021c01b809983860afc16b8099098602f495f835c810f1554092802b0a9e009c11a81fb032600c402c8273035a049c4138431099e3fb404381ef021902660d6805903f61edc42e8291024d018603081972c150186374802705d6153c40a856d03f9009e175854f097e15ac534806100560ad42b580a305d612fc534923f0a9a03f4092854f28c2045c05b92d7004e016423f82490af606b434c8eef1d7e361c0588edd0b9a0e6c05f826f041e3ba42188098816311740c691d71125028e17584bf0a9e29a4051806180c207f2051c02705d612fc015854f0d32028c2ce812504de088a051c4bf0baa36641cd84a904de0492013c2eb097e00ac2a782b50a9a166c8c480b1016a07f453480a3098617545938203074e3a442c7827106ae08b408080011d9e3b347648d771d3e3b1c08b82070182009c1418166816b15bc24f8466814700ac2cd80b105d612fc05140b1816a02c44b342eb83f6191415480be814729a491f80a32b3505e656380ae815b00ac2a780bf0c8a07f415a8235028a007c02c81ad04e60b54774401f832a02b4015854f03fa08d42cd84c3217e456c959801f015e3e140bb835c828b00ac2a781fd046a0ad40a2817905c706b41398e831de614a4774417980b605e211ac6990f06130a0fec2b5024a1534374806b0e321c7414d833520fa051453482ed01fa39d476785291d96128414e40bf8056153c15a80bf024a1ba40fe82350e3a53a438c8335028a0bac250837b256508d62b680be83fb15b4015854d0dd22c44a74806b01a60bc205fc02b18c6153c15a82e30a9a4e540fe81930986049495f8235017e1e0c51b8661016a129c0a282eb14d203f2175cee71de214a474040bf824a3f5c2a682b5217e02fc85e8a6901fa270c6c2817e85c7153c15a81ad0d3215340928ef500b2384c137906705ab10c4093402b8a9e00140e3817f03f60ad4015848485a3061ca9042cf81720cb4a8b8266856b15340018208856740e42948f2485631b3426a42ad800a073c24240fba20e03ea155cbdb05530a240bf42a18bc63e5a14ecbdd25650a561f083c485270efc1bb428f87d20dda146c40306ed0a263138376850b18b41bb427f87160dda13ec40906ed09de292855284eb14942bc42738a4a112a137c525089905162928144828f14940a340098a8a0022136c43f001109ae2218008827b04f40044265888a0022131c539001109762b4800884b714dc00442598a6a002209fc13f0011095e26f8008849b1734532408181023a32066c0cd04990956974842c84a71b3474e4091add60242128c6df2225057677f815c82a7054c6e8424d890e0962062c0c50499093eb7584268497066ca51878a848f2c8c1bb423f8dbe125a11cc62105f508be2b980088453518468a4129add60bba084c109232204a2111c3d30951041e0c58106800b00146904183800a060a012c005004900be002802e843f0014501412f800a04ba084c0050211085e002835e842b00141e54039800a00e208bc005022d08260028b4e83f7001469541f3800a4f620f8c0052779075e00285fa83ab00148ef41c7800a302a0dec00520ad06be00291d0835b0014842419d800a1f520c7c0052a5d061e00294de830300149ff4171800a254a0a8c0051315050e0028986826f001462f4133800a328a094c0051879049e0028cba82430014656410d800a2ee207dc00515f9) (ReplayFast.packedGroup 6 0x1dc33281c70cf24c8406780d11532037201cc015005a4adc8ac4015805a4b54b07865d007e08ec18482cb059a583c96a84a1061a00e409e8015011e08c200ac093002a4aca01cc23b06120b34b0792d509420c340ae9671213e09b456f402f805e00e4022404784ca53da022c6c5007f45640db82b880731544114402f84763ee46d2958b009100b60138181009a0012013c02709d200b401782bd0d821b14588848505d21652016c0e302a2121401c805904760684b5f8081026e19e40e1802c807313a4242864900f207cc09b80372922153c077402f8122063c24280f300f900b688c8036804f002c041401b890a002c0f98083001e00dc00d8137126a1ee43b7802701de041c07b870103a6049a013c00f00ca54842a781f08037003c00d80650a9e01fa00dc0370016054424281f3126a4404017802701b2003c0de8485003600dc00581f3126a1ec488480ef0106038c016900b00d2102a013c6d12a424a7c37e802701c500be01b800b090a07cc0cc818f05a100b60e981d4804f08bca8c4017857e1b743ac400b807e009c005920f007e005c1768551005a00bc025803f002e1534013800b0996075c1d9903b015618f2017c017005a043c8ce4017801600b401384d903d2013c0168027001607a444f803f005e191c00b800518de06d40d981b112f649440dc837f1f32016433281bf048d00be01381df005b00b401f800b0a9a15440eb402d8aa200b4005806e805b00fc013802d055a05fa016c027001600fc04e4027801600fc013854d0aa2132c0eb8039008a46740e683ad073e00b49ca85d100c60164137810320ca41342188170805b01ac0138045233a0e7c1d681cd007200fc005854d0aa2075c265802f002e076408281032ce200b4ae98f3920d214a4832402f80d6011c013919d075a073401c803f001615342a881d709964b7c7358ea503ba00bc0a3814f1e7101ae0358039001600fc15481fb268e471a035c915004e01148ce839f02062b1a023c027007e00e4005854d0aa2075c2658eed008e4944031c04502064d4a022c03f05da0112023cd8104fa3bb2022c03f043e002c013854d0aa2075c2658ecd008a04446ea4045801601c201cc027007217348ce4039807e002c02280391e05011601f8551024d00e62e38039007e002c0e685510a9a054401b80ef090a0114007801701c619142b386eb1276027a022c1d70996022c0a48e3e807300fc0058a571e0500b627d90cd04e9009e00584f5004e175412086c50d7a167c2cc803900d631bc0164039a36e3e945e140279f6a011c06984f50aa207342a6800b007e473c07c84cb020a05ecb3883270a02009a017c01d059643c40d88da52ce1002e01f802f01ca002c0e684850da200e416c89350136072c04640398e0200fc005855103aa431a017c1cd09b246748d2800b0aa200fc01c802f0dd6341441a957f0b7a42f42d082ed03ca016416a8fac80730734380919d0016154401f837f234a075402281df0072018c002824303f5018e8ce83a509b20f5c6334045839a1c0401f919d06fe4694002800b0aa2075430d81e5219500fe26c86e5012a028c8608fe9233a15440e68159007e002c31c83a5083603d496f96350206041408e9671154a05fa01fd0c1012a190404a80a30aa24674b2f8fe902b207342a684cb020a047c08e9671007e005c96f80ae807f028c7f4815909b200fc08f8105283e15342a884cb2182467412681cd012a000c13a96a50872080426b827100c500fe051854d0aa2132c04a919d218209340e684d9000617f41b583270cce37bc01f804509ae02b455f80638e02186c15d80b100c628c47d386011b5102c62d98a2b034606ec0c88df8815b028c8ce90c10a021252051c15902323fa204ac15909b215440cf86e50a9a07347f490c10996047405183ad073e173427a8103020a047cb3880ad012a02be6ab8601141d02b69c989930045028e7f48119233902763238fba80cb1c04092401b824e1b44007801b00ca05fc15d81af03964b3c0458d3f04bd006e0bf800f0396075409386d1013a027c01b94d50f6e1eec3d18d33053e006ca3c80e2813b003c0e581d511dd026638c869520b901d60418209090a049c0128287071a001403a808780b21bfc03ed521006d01d609b848500ea0264075807d259e166c04e8701039a021a04ec18b00fa1b4401287090fc206bc1a7409980ea01f436880250132073438094a50386182454b837f03ae027418980a30316279c41b40a381f6048204ed45f01f6042204cc07d259e166c043c6e91622028a03ec02500fa1c0c1608a83010208847be88e3010604d40e6407d80ea166cb75801704ee01f4b7684e702620994563407d80ea005c13b86e90b36306404c818b04ae08bca1687190e3a002415e83130cc23f9c0404075890a021c2a686e9024a0094056870127ae1c243dd807500fa03cc04e407d8b3601f4a9884e680eb4f5c3808733102e1c243dd859b222a0b6415e81c300fa182403a809c815b12142cd854d0dd22c4496780a3824e07cc902800e810f1214092854d015100960e381d500f2121401282210476027c04380a3024a02a60fa808281471ba4242827701460c4c117871c814708244dc40999366098c38e83030d91021e00b81d4804b01e40ea81c7004a02062cd8172804b071c03c96210d26)))) (q (q (ReplayFast.packedGroup 6 0x30ec5bd407f81ce05bc6e440779b8e178c808403b82f61734018403380ee01fa001c003007500ae001802a805f000c017400180660002049c00302e5017e02f80008123000c08d408f8002000c0af408d8006562a045c0031461022600191f8810f28ec000408580063cca041cffb000102069a6800080ff1bd4000407d8de6000203cc6e5000101de371800080eb000c620407380060cf2038c00318a901be0018c5c80d7000c62d40698c6a0002033c639000101960018b9080c7000c5c9406180060aea02dc63b0001016637c8000809f000c56b404d80062b6a025c003189901260018b968087000c630403780062fc2013d221000100260048043004e003c00f8045023e00dc012803990c22c7201bc0030ab2156c2aa857b001e3e740858f75006e00e400187f31f2100de2058f912c0a17e430540098006010c013870b001e05dc34d958b052e46d400f80092bae036c085811f2ce2096c01b855b0ab200e62bf8f5f1d263d446d180f1048900de0018f8d00ce00e2004c0010006003c38591b5067a1a6c14d829720aa05dc943958b0626012437280090aaa140418782bd0226387c08f8b0f006e287a004c00104ae00244de830f1bc24b42024c57b0e16155c13a8f371f1a052c77540458006011201bc18b006d011e00180468087000c021804782160116173800e8087003c08c89ac8073062c51140379ea2368c1058f5e804f009c5b34031a1820002013cb1d000200c49d18027003e1b3c37e86dd004a153c525871319864642018cb7100062cec0bf8003001e007c3678027163a153c5a6803116ea1c2c37e81ef006e00e430d868680731cb45b540378006166c0a98fd9067a064c15b88d51f89009e0138b1c80631aac092402d82b63e62013c31f004b000c59d402380164842010c00100061b84044401f803e3354001800102fe48843728c41176e2d540108ce30066332c0c582e515da008c18983150e3a1c6caac8c070aaa3bf466e8025038651b43db87b9109e20e42c2828d27461ea466d40258002595c57980272d29008e001800118820afc1a587b50fba070c3e0965704a2336a010c003176e0afc620831f00424464a6c820510fd00860018bb718820afc18f8c1115da1c2c33c802119b61afc0f795af2c42064c00b82a70f7e0884603814b1bf900869d18000803f007c6658001024a1c04860861b16aa153c0bf8ca10e55007e00f80031882062c00180011882338c5aa8bb702fe4d3417282bf039e186c57686510f6a337418983151412301a00fc0031882062c3668bb71fd6285c2ab81d3194100560ad8320801f3fa400040079f322dd2001c0030001001636687090f8a3fe43e781388003002c0008005000e06140714005890a027c0418703000a37c2003c6fd090a00140114001890a001c00281f32832530404f80150002153c10a812f053e02148ac8086800f12140f9800528320082002c00503aa001c09280ef0106102c002802501c600dc36e8007024a03bc03c8649038e05440bf800f074e00b404f8325003e3b8c0fd848503de0824258401f864a0b1436e82490386121416987b120ee1ef48cd8c790e2209440f5400f80f2071c012860912e2070c0fd8193090a027c16082d321f62b4a003c485000a003c003809e801f020c2678005024e071c03c802500b604a40d080370c6e1184242400780f202a40e34005800a153c0034005801e0014041803702fe007c0718485010600c426781d2806305fc01b800f000a47cc3dc88190f620afc36e80830e0a1c1c35d85b1041213c200fc66d00b2074c3978485099e01ca00dc135014d003e242800f010607cc0e984cf0036027c09a8e09014e15541899007042d006e04181d3099e006c0f98705049e153c02c80ef006e24d43d8840b2812120c0fd401b8036061c04f80a903a5003e04184850412007c00d800f030e027c16081d3099e04d40d487670f6205a40ab401f890a020c00f86e903a6061422b809e803f12140418031049e007c04f40318a9e00c4a04800680630164071854f01de082424280830d3206740fd803702fe00c4b0c81ef01961ec475f82ed20ee048c0ba9494803f07d40e9400780c203ba000c17f006e007c00084850016020c0a886e9000e15ec13b9601045e1ec438e80990f7a0c4c12881fa803f121400080250e061b4438487e10f8a466c09b801f001e000424282c1004a1c0c4c281c328b600da00fc001090a0b040128703130a4a9c01b4007801601d40778e5f0626049c092848500020ad4003800f0f0e400c6464007824e03bc09284850286000415a801f0072001c02c403f870a57b201cc2b5024a0bcc373868b0d022bc42d083131372088414e866a80030004010c01b013d0006000800b00b2009424286ff004500060008701013e002c01284850f5e1b4438487e1026e00840414001824a00e404f92e9047600c4517863f0f5e0ba400081831ede42ac56f4039813e5bac2cd809102624ba4b7682cb04ca05e2012c02500f2054406c402d8b3602440238130804f08cc1344023806e0824a904015805a08ec00a8023012e07ecb5f868f0d35008e01c8027005a00bc11d805b000a00fc9bb8adf0086037c2d394f70046434c12a813f03f6164c2428037047e020a01fc039002a41541898027005a00bc11d80050d9a39ec8c784850d8a) (q (ReplayFast.packedGroup 6 0x1b7c010c18b00420a7c0a6806d165d008658e80310c360094391834f165e1f740a080208067002c5aa402f801600bc0ad801e805f16b401886410c362dec0478006803b2dec04a8b71163a02ec5978003058a21fa00dc00b003d00660198124802f133c1124015808634b45898b0a802318842c98392801b0044006401380060292008cde32b59003e1428014801b02440314009839e446418f8003057e47cc0e784ff0f62030c7c484930f7a058413d80c921ea079c10689bf0d05000e004800d0026016c5ea867b17be018c0bf80110e1619e458e81cf002e2e140078acd00c2077c00192a10869003e8ad823b001e583a00bc1cf20a64774a19802f0035004e0088013001a002433d85d90cf200645ef817f19f2166c00b80850541006694d800c802319e42ec867b0012003400c861b0dfa05fc0088bd48027003430d80090cf6176433c8013003205fc5ea8b1d00c61bf40e7836d159a002c5db872d175a00bc2df401980b603a45ef401382fe007400c800d001219ec2ec80130c82070c5ef92790c11004e00c81c3001a002433d870b0026018c5ef8cf9163a072c56684e700e62e1418c804080270064004867b002600640e180090bb21c2c33c803b00ca06ec8ad808d03fe01cc4e78040807700640e180090e16073c0dd85d90cf2456c04681ff00e60254020401d80320034004805b02fe2f540e78b1c80330034004867b0cf2007400c805b17be00ec01e81e122b6078a01dc009001a007400c805b17aa164c33d8bdf00c605fc30d867900760dfc2e088470f22066c566915b24e900ee004800d003a006402d8bd50b2605fc2ec93970c364b0c00580630dfa2edc1c68bad04962b3401791ee803319e42ec867b0012003400bd25100c605fc3208bdf0b921734b1082211f0a06c400b801903b60a8c566401d808e003430d80090cf6176433c89bb008a016c0bf8063163a2f7c5ea836d159a456c0ff801d007501162ec864117be33e43048479007501066ec85e51b6d00ee6d385e51b5d004e1a68bd2801b00240bf800b00260a240068bb717aa056c58e80f32539003600680090cf619e45ef96210b364e54110941304f2005e0e18b1d03ba56c42b04013804e05fc00b86210025005e0048bd4802705fc00486fd002303b45668b1d055e1cac0178bac801b018c004c009001a0092004c00d0cf6176433c831f001209245ba8011012e05fc05d806105520d244d481650fba2dac0e1878d1ba242fc10e91d905410046004800d004e05fc4d48b6a8013003433d867900122dd418f8ab722b6004c5b5801102fd004e18f85d90e1616b40bf80bb03fe18847ed8079121601ca004c00d0cf619e4004817f063e2dd45b58011ac42166c55b822120022cbc4318e772d3900260bf85930c360c7c36d81ef0012014cb6c400983de0c7c00482da801f01e464f40098d9a164c008801305920b1c0f7800f0c360c7c006867b0cfa19fc36d85d90f7e1f0c39c87c1107e213c44e87dd14ee4ed41a4834b07761554152816103ee1dfc3fc800b0a0e095c1298fa9019a002400b8293044e074413f85c0802f186c14a841d082e0d942e082111b72080c6e040138db61bf443787bf2b5d00462c9800f063e19f433f86db099a1ae400881ef2b5e219c3e18555109e5b3c53b40118d72186c18f86db05be1f0c04f884f00a20042006c67d0cfe1b6c00680130062186c00b831f013a01440f7809f22f1005e0068017006a05fa00bc0890062004c006867b0cf2005c2f285830f6213ac49a40178c36164c15f86db0e1601042f588510e72005c16e4037851651b200bc31300de0134b078090802739c4006c01700e2005c00682490cf6176433c806f2c4242fc101842b03f21edc3d8878f22121ef4009861b00b605fc030800b23b207bc0e5821b04a201d402a870d133a0a84135826d098a00ea009c0170cf601bc33c800d2c4208840fc87b123365a7401b80130b360924aa59394802f0c7c00682bf00b9003615f867b0cfa19fc2ec870b0cf205fc0f780450216028c18f84ff2b5e005c3df87c102c21ecc3e487dd28da0d240e181c5054a03141098057011600344b980a91839003633c808d0019015e152829f09fe0c7c00b8161054e026405380c704d209c40a580ab060a015c03b8f1a815736dc03b8fda814f1c2c03980a712fe309c054c77f2d39029e0228dd1003a36da051c5d90e1601c4037804d2c42064c1108091006e4aac73b8250811b4ddcb079001047602343628da4813f1ce43e0889d0fba44741a58219069102762c982bf063e1b6c00b82dd10ce05843df87c30f821ecc42787dd23e617ac1a48053039101f65b88bdb1a321944693400f80fa003a016cb75005a2daa04dc23b061900be031817f163a073c0178b85063221b409a81d2805f2c742d68d9300c61c2c37e802f0476037c5db854f193e0a645e6829f034d00ce00087010066026c0ad817f163a2dec142831f0dba05f42a78b4c81372dac019c4cf0066026c1c2854f195d026e267864b17a900ce0ad864b02fe10bc30d80330555006e04b809b15f60c6404b800b024a006c576409b812e2b34a488099801605b204bc2a302fd0226005807480ff1f440d240798112023203bc05b276501668f7872b0b262dc200ec079023e016200cc07f00ed004e00e801900263cd411e8664812b) (ReplayFast.packedGroup 5 0x140e580310c36003c00f80f305b21edc3c7801101160eacae140118016001400a81cb003e03cc16c87b70f461e3c018861b004e0044151906d1a66004c5f386fd020e2eb42a78bcc8023002c0028015003e005c00880010816012a008c0110091005e0e580f305b21edc42780310c361b6c0018063057e07bc42493450bda1ad4147864a802b0134005801f002e009c00a840b15f500560008acd000a00c430d85d9000e005200bc00b003e00c430d800f000a022c0278acb27d6001c57b80011605004e0058001001e2edc5ea8bcd004e102a008c0310c36176400a400f80360014079800502fe073c31080110b2616b436881ab0c2e1f6c007800105b2017c0318bcd175a1ee43dd876f0e1212bc6c98acd03a64f243fd818b02562e141a583130135003e0e780290c42073c30b85930e0a4a7400782d907060e3c3d88be70db6004c36882c309a21aea009c8951096000c38785e70bd2123c02981ed02aa0a52008c00502fe164c31081cf006e00d40f781cf0dbe0afc27686170f7e0b82002c00502fd001e00181ef063e0072002c00500220004040800716cd00465bd8017156e00c40088069004a2c740098b70802f00c400b8010803b508443f88970d6e1c5a00bcb7b163a01a430d802516e20a045ba8193003900460028b6a800f2dac005805b2b4900160038033000a1bbc03085ad03be009406a80310c3601fc5bd8d4500022d9c02c80830815001e01980050dde16b4018861b0dfa01fc003808302b6432a003c031000a16b403f86fd0dde186c02c4005804216b4003867900062dc40028011165e002c5aa80310106056c012861b1f322dd4b5f8def044210ac00b826c8023002c018800316e2020c5aa861b005e00b2002c00b16aa00c40018b710106056c01286fd0c3616b45258f9916ea00bc0028b2e800f002c5aa80210e161bf4018861b0d9a16b40038b2f012a0044041815b0046292c59f402381c2002c5aa80250382074a008c0210e16001c04a8b2f16e2004458e400780162d5401286fd0062186c0038b710e5a2d342a781d316ce155c01c400780162d5437e80310c36020c0ad80070062020c30d85ad0476586c2d085f7012619a40e1802324a2432c0bd846b17f900be33c80032c362dc2010c00b16f600c40178067010e00ec30d85ad1f322dd405d8b1d16e200845258d9f04721c0c6a68679165e103420b8f29076208ec08a8d6280432c7436f800116ce16b4010802480772dec0058031005e019c2d6801f071a2d3401d8b75271a1bfc0008b670062186c3668025163a2dc4409945f109e0c4c73186790ef500ee0008b670b5a009405d8b1d16e2))) (q (ReplayFast.packedGroup 3 0x19c0354007801601c403a800502b600c430d842f02fd000e0bf800300260012001c063000a05fc00885d9000e009c007801317ce243c001800d03422f7c00b8015179900365f38003001a02845c240178016102c00f40158a9e04945d68c490055004e005801f03de058cb0c400f8062186c013800f004e002c000801f08162f32007c00b003e03cc36f81ef2c3212c43db8313109e1dec33c85e90bda1ad4073864a800f002c018861b003e0014079817f0022003c003801317aa1b7c0f7961909621edc1898315109e1dec33c8e631a36282460e4007801e00c430d817f000e2f52009c00f1a4500460bf800b002a) (q (ReplayFast.packedGroup 2 0x4fac611829f02990026008817f1a3200245ed4011804e00360028003001a00c4034801100162f6c07996190f7220642a78125007e32d2008c00d006201a4001800b08163432007c6af039e017a005c00b19b50036005800d003e001c20580191a0d0036018861b000a05fc00d815b085d001e00180070062) (ReplayFast.packedGroup 1 0x340418011000600040028009000d000600180111a3234b40088007000a0004040817f0c36073c0078d0d00162f6c03e82af00f632d49ab81d30ff6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38738 : (runProg 6 (evenMask 217) (s38738,get4 s38738 0) p38738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h56 h64 h72 h75 h78 h84 h90 h91 h107 h108 h110 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s38738 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,Z7667,(R u1 Z4 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z4899,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1834,Z5543,Z1834,Z1834⟩,⟨Z2651,Z6890,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3868,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5156 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z5689,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2847 u56 56),Z7066,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4343 u91 91),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1484,Z5301,Z1484,Z1484⟩,⟨(R u107 (R u75 Z2233 75) 107),Z5837,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7299,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u14 Z769 14),(R (R Z4711 u56 56) u120 120),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨Z1718,(R Z5421 u91 91),Z1718,Z1718⟩,⟨Z2463,Z6743,Z2463,Z2463⟩,⟨Z3498,Z7469,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,(R Z7736 u28 28),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z5074 u84 84) u90 90),Z1023,Z1023⟩,⟨(R Z1866 u108 108),Z5576,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2670,Z6924,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z309 7),Z3996,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1187,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1187,Z1187⟩,⟨(R u71 Z2019 71),(R (R Z5714 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2876 u120 120),Z7086,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z583,Z4396,Z583,Z583⟩,⟨Z1563,(R (R Z5326 u90 90) u91 91),Z1563,Z1563⟩,⟨(R u44 (R Z2267 u43 43) 44),(R (R Z5860 u56 56) u120 120),(R u44 (R Z2267 u43 43) 44),(R u44 (R Z2267 u43 43) 44)⟩,⟨(R Z3263 u125 125),(R Z7353 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R Z4768 u90 90),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z1750,(R Z5450 u91 91),Z1750,Z1750⟩,⟨(R u121 Z2544 121),Z6787,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3528,Z7514,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,(R Z7768 u28 28),(R u65 Z66 65)⟩,⟨Z1072,(R (R Z5098 u84 84) u91 91),Z1072,Z1072⟩,⟨Z1909,(R (R Z5614 u56 56) u120 120),Z1909,Z1909⟩,⟨(R (R Z2715 u84 84) u120 120),Z6957,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4195 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),(R Z5210 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2067,Z5762,Z2067,Z2067⟩,⟨(R u121 Z2957 121),Z7112,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4468,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1604 u91 91),(R Z5352 u90 90),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2336,(R Z6063 u28 28),Z2336,Z2336⟩,⟨Z3353,Z7402,Z3353,Z3353⟩⟩,⟨⟨Z859,Z4814,Z859,Z859⟩,⟨Z1771,(R Z5483 u91 91),Z1771,Z1771⟩,⟨Z2584,Z6821,Z2584,Z2584⟩,⟨Z3575,(R Z7578 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z164,Z3821,Z7825,Z164⟩,⟨Z1103,(R Z5134 u84 84),Z1103,Z1103⟩,⟨(R Z1945 u46 46),(R (R Z5651 u56 56) u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2761,Z7010,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z430 65),(R Z4283 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1365 u11 11) u28 28),(R (R Z5255 u56 56) u120 120),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5786 u56 56) u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3045 121),Z7153,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4640 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5394 u56 56) u90 90) u120 120),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2423 u43 43),Z6723,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3446,Z7442,Z3446,Z3446⟩⟩,⟨⟨(R Z913 u84 84),Z4861,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1818,(R Z5504 u91 91),Z1818,Z1818⟩,⟨Z2623,Z6856,Z2623,Z2623⟩,⟨Z3619,Z7607,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3690,(R Z7690 u28 28),(R u1 Z14 1)⟩,⟨Z974,(R Z5059 u84 84),Z974,Z974⟩,⟨(R u44 Z1838 44),Z5549,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2657,Z6894,Z2657,Z2657⟩⟩,⟨⟨(R u14 Z265 14),Z3876,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u71 Z1158 71),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z5693,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2851,(R Z7072 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u91 91),(R Z4352 u91 91),(R (R u75 (R Z540 u67 67) 75) u91 91),(R (R u75 (R Z540 u67 67) 75) u91 91)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5310 u56 56) u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u44 Z2253 44),Z5841,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7306,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u14 Z773 14),(R (R Z4723 u56 56) u120 120),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1726,(R Z5431 u91 91),Z1726,Z1726⟩,⟨(R u110 Z2484 110),Z6764,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3506,Z7477,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R Z7746 u28 28),(R u1 Z37 1)⟩,⟨Z1044,(R (R Z5080 u84 84) u90 90),Z1044,Z1044⟩,⟨(R Z1870 u108 108),Z5582,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2680,Z6931,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z316 7),(R Z4140 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1205 u56 56),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2024,Z5734,Z2024,Z2024⟩,⟨(R u57 Z2939 57),Z7094,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z598 u108 108),Z4419,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1577,(R Z5332 u90 90),Z1577,Z1577⟩,⟨Z2310,Z5865,Z2310,Z2310⟩,⟨Z3321,(R Z7361 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z823 1),(R Z4787 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,(R Z5457 u91 91),Z1755,Z1755⟩,⟨(R u121 Z2551 121),Z6795,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3545,Z7520,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,Z7780,(R u65 Z70 65)⟩,⟨Z1076,(R Z5102 u84 84),Z1076,Z1076⟩,⟨Z1920,Z5632,Z1920,Z1920⟩,⟨Z2719,Z6969,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z342 7),Z4224,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1251 57),(R Z5215 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2081 u72 72) u120 120),Z5770,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7130 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z651,Z4527,Z651,Z651⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5361 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6395,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3372,Z7412,Z3372,Z3372⟩⟩,⟨⟨Z873,Z4825,Z873,Z873⟩,⟨(R Z1789 u43 43),(R Z5489 u91 91),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2590,Z6832,Z2590,Z2590⟩,⟨Z3591,(R Z7589 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),Z3825,Z7846,(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5138 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1951,(R (R Z5660 u56 56) u120 120),Z1951,Z1951⟩,⟨(R (R Z2770 u118 118) u125 125),Z7026,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u14 Z446 14),(R (R (R Z4301 u56 56) u90 90) u120 120),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5271,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2136,(R (R Z5820 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7162,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4651,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R Z5401 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2431,Z6729,Z2431,Z2431⟩,⟨Z3452,(R Z7447 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z917,Z4876,Z917,Z917⟩,⟨Z1822,(R Z5508 u91 91),Z1822,Z1822⟩,⟨Z2635,Z6864,Z2635,Z2635⟩,⟨Z3635,Z7620,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,Z7705,(R u65 Z21 65)⟩,⟨Z982,(R Z5065 u84 84),Z982,Z982⟩,⟨Z1850,Z5562,Z1850,Z1850⟩,⟨Z2661,Z6899,Z2661,Z2661⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3880,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u71 Z1167 71),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),(R (R Z5699 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2865,Z7076,Z2865,Z2865⟩⟩,⟨⟨(R u44 Z561 44),(R Z4364 u91 91),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R Z1499 u125 125),(R (R Z5315 u90 90) u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2257 44),(R (R Z5847 u56 56) u120 120),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R Z3233 u64 64),Z7314,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z783,(R Z4751 u84 84),Z783,Z783⟩,⟨Z1734,(R Z5437 u91 91),Z1734,Z1734⟩,⟨Z2507,Z6771,Z2507,Z2507⟩,⟨Z3515,Z7482,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3754,(R Z7752 u28 28),(R u1 Z42 1)⟩,⟨Z1049,(R (R Z5087 u84 84) u90 90),Z1049,Z1049⟩,⟨Z1879,Z5594,Z1879,Z1879⟩,⟨(R Z2689 u56 56),Z6937,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4172 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,(R Z5197 u90 90),Z1210,Z1210⟩,⟨Z2045,Z5741,Z2045,Z2045⟩,⟨(R u57 Z2943 57),Z7098,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u14 Z605 14),Z4440,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1583,(R Z5338 u90 90),Z1583,Z1583⟩,⟨(R Z2319 u46 46),(R (R Z5870 u56 56) u120 120),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3326,Z7383,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z843 65),(R Z4799 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1760,(R Z5466 u91 91),Z1760,Z1760⟩,⟨Z2566,Z6800,Z2566,Z2566⟩,⟨Z3563,Z7533,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3792,Z7788,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1083,(R Z5114 u84 84),Z1083,Z1083⟩,⟨Z1924,Z5638,Z1924,Z1924⟩,⟨Z2729,Z6986,Z2729,Z2729⟩⟩,⟨⟨(R u1 Z392 1),Z4248,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1296,(R Z5221 u91 91),Z1296,Z1296⟩,⟨(R u57 Z2093 57),Z5774,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7135 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4544 u56 56) u120 120),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1637,(R Z5375 u90 90),Z1637,Z1637⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z6551 u28 28),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3382,Z7418,Z3382,Z3382⟩⟩,⟨⟨Z880,Z4839,Z880,Z880⟩,⟨(R u107 Z1793 107),(R Z5494 u91 91),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6841 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3608,(R Z7594 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),Z3854,(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5146 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1957,Z5667,Z1957,Z1957⟩,⟨(R u62 Z2781 62),Z7054,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u14 Z458 14),(R Z4311 u90 90),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5285,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2161 u46 46),Z5827,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7170,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z4672,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u65 Z1695 65),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2437,Z6735,Z2437,Z2437⟩,⟨Z3458,(R Z7452 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z938,Z4884,Z938,Z938⟩,⟨(R u44 Z1826 44),(R (R Z5518 u56 56) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2642,Z6873,Z2642,Z2642⟩,⟨Z3644,Z7625,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3713,Z7725,(R u65 Z29 65)⟩,⟨(R Z992 u28 28),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1857,(R (R Z5569 u56 56) u120 120),Z1857,Z1857⟩,⟨Z2665,Z6919,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z302 7),Z3884,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),(R Z5179 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),(R (R Z5705 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2872 u120 120),Z7082,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u75 Z575 75),Z4380,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1557,(R (R Z5321 u90 90) u91 91),Z1557,Z1557⟩,⟨(R u44 Z2261 44),(R (R Z5854 u56 56) u120 120),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7326,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z805 u72 72) u78 78),(R Z4761 u84 84),(R (R Z805 u72 72) u78 78),(R (R Z805 u72 72) u78 78)⟩,⟨Z1740,(R Z5443 u91 91),Z1740,Z1740⟩,⟨(R u121 Z2535 121),Z6782,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3522,Z7495,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R Z7760 u28 28),(R u65 Z62 65)⟩,⟨Z1056,(R (R Z5092 u84 84) u91 91),Z1056,Z1056⟩,⟨Z1897,Z5604,Z1897,Z1897⟩,⟨Z2700,Z6941,Z2700,Z2700⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R u71 (R Z333 u67 67) 71) u72 72)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R Z5206 u90 90),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R Z2054 u56 56),Z5748,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2947 57),Z7102,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z625,(R (R Z4459 u56 56) u120 120),Z625,Z625⟩,⟨Z1595,(R Z5346 u90 90),Z1595,Z1595⟩,⟨(R u110 Z2328 110),Z6029,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3339,Z7390,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z851 65),(R Z4808 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1764,(R Z5471 u91 91),Z1764,Z1764⟩,⟨Z2576,Z6810,Z2576,Z2576⟩,⟨Z3569,Z7552,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z158,Z3803,Z7810,Z158⟩,⟨Z1095,(R Z5122 u84 84),Z1095,Z1095⟩,⟨Z1931,Z5642,Z1931,Z1931⟩,⟨Z2743,(R Z6995 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z422 65),(R Z4263 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5243,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5778,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3022 57),Z7146,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z4587,(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5381 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2409,Z6716,Z2409,Z2409⟩,⟨Z3388,Z7428,Z3388,Z3388⟩⟩,⟨⟨Z897,Z4852,Z897,Z897⟩,⟨(R u107 Z1802 107),(R Z5498 u91 91),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2613,Z6849,Z2613,Z2613⟩,⟨Z3614,Z7600,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5151 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u110 Z1965 110),Z5683,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2825,Z7060,Z2825,Z2825⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4331 u91 91),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1469 u30 30),Z5294,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2226 107),Z5833,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7294,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z4699 u56 56) u120 120),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u65 Z1703 65),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2451,Z6739,Z2451,Z2451⟩,⟨Z3472,Z7461,Z3472,Z3472⟩⟩,⟨⟨Z956,(R (R Z4891 u56 56) u120 120),Z956,Z956⟩,⟨Z1830,Z5531,Z1830,Z1830⟩,⟨Z2646,Z6886,Z2646,Z2646⟩,⟨Z3651,(R Z7646 u28 28),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,Z7673,(R u1 Z6 1)⟩,⟨(R (R Z969 u67 67) u91 91),(R (R Z4901 u56 56) u120 120),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u44 Z1835 44),Z5544,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2652,(R Z6891 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3873,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5165 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),(R (R Z5690 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2848 u56 56),Z7067,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R Z4344 u91 91),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨Z1485,Z5302,Z1485,Z1485⟩,⟨(R u107 (R u75 Z2234 75) 107),Z5838,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7300,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u14 Z770 14),(R (R Z4712 u56 56) u120 120),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1720,(R Z5425 u91 91),Z1720,Z1720⟩,⟨(R u44 Z2472 44),Z6745,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3500,Z7472,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3733,(R Z7741 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨Z1032,(R (R Z5075 u84 84) u90 90),Z1032,Z1032⟩,⟨Z1867,(R (R Z5578 u56 56) u120 120),Z1867,Z1867⟩,⟨Z2674,Z6925,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z312 7),Z4047,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1193,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1193,Z1193⟩,⟨(R u71 Z2021 71),Z5715,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2877,Z7087,Z2877,Z2877⟩⟩,⟨⟨Z584,Z4399,Z584,Z584⟩,⟨Z1565,(R Z5327 u90 90),Z1565,Z1565⟩,⟨(R u44 Z2268 44),(R (R Z5861 u56 56) u120 120),(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3317,(R Z7356 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z811,Z4774,Z811,Z811⟩,⟨Z1752,(R (R (R Z5451 u56 56) u91 91) u120 120),Z1752,Z1752⟩,⟨(R u121 Z2547 121),Z6788,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3531,Z7515,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,Z7770,(R u65 Z67 65)⟩,⟨Z1073,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z1073,Z1073⟩,⟨Z1911,Z5616,Z1911,Z1911⟩,⟨(R Z2716 u84 84),Z6960,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4196 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1245 57),(R Z5211 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2078 u72 72),Z5764,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u121 Z2961 121),Z7122,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4504 u56 56) u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1605 u91 91),(R Z5353 u90 90),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2339,(R Z6131 u28 28),Z2339,Z2339⟩,⟨Z3355,Z7403,Z3355,Z3355⟩⟩,⟨⟨Z864,Z4821,Z864,Z864⟩,⟨Z1777,(R Z5484 u91 91),Z1777,Z1777⟩,⟨Z2585,Z6823,Z2585,Z2585⟩,⟨Z3577,Z7581,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z165,Z3822,Z7826,Z165⟩,⟨Z1105,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1105,Z1105⟩,⟨(R Z1948 u46 46),Z5652,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7016,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4284 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1366 u11 11) u28 28),Z5261,(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5787 u56 56) u120 120),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3046 121),Z7158,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4644,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R Z5395 u90 90),Z1659,Z1659⟩,⟨Z2425,Z6724,Z2425,Z2425⟩,⟨Z3447,(R Z7444 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4862,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1819,(R Z5505 u91 91),Z1819,Z1819⟩,⟨Z2626,Z6857,Z2626,Z2626⟩,⟨Z3620,Z7612,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R Z7691 u28 28),(R u1 Z17 1)⟩,⟨Z976,(R Z5060 u84 84),Z976,Z976⟩,⟨Z1845,Z5550,Z1845,Z1845⟩,⟨Z2658,Z6895,Z2658,Z2658⟩⟩,⟨⟨(R u14 Z267 14),Z3877,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1161 71),(R Z5170 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),(R (R Z5695 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2862,Z7073,Z2862,Z2862⟩⟩,⟨⟨Z546,(R Z4356 u91 91),Z546,Z546⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5311 u56 56) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u44 Z2254 44),Z5842,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3211,Z7307,Z3211,Z3211⟩⟩,⟨⟨(R u14 Z774 14),(R (R Z4724 u56 56) u120 120),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1728,(R Z5432 u91 91),Z1728,Z1728⟩,⟨Z2489,Z6765,Z2489,Z2489⟩,⟨Z3509,Z7478,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,(R Z7747 u28 28),(R u1 Z38 1)⟩,⟨Z1046,(R (R Z5081 u84 84) u90 90),Z1046,Z1046⟩,⟨Z1871,(R (R Z5584 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2681,Z6932,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z317 7),(R Z4144 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z5191 u56 56) u84 84) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2030,(R (R Z5735 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u57 Z2940 57),Z7095,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z599,Z4420,Z599,Z599⟩,⟨Z1578,(R Z5335 u90 90),Z1578,Z1578⟩,⟨Z2313,(R (R Z5866 u56 56) u120 120),Z2313,Z2313⟩,⟨Z3322,Z7364,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z825 1),(R Z4793 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1757,(R Z5458 u91 91),Z1757,Z1757⟩,⟨Z2556,(R Z6796 u28 28),Z2556,Z2556⟩,⟨Z3546,(R Z7522 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,Z7782,(R u65 Z71 65)⟩,⟨Z1077,(R Z5109 u84 84),Z1077,Z1077⟩,⟨Z1921,Z5634,Z1921,Z1921⟩,⟨Z2722,Z6970,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z343 7),Z4231,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1279 121),(R Z5216 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5771 u56 56) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7131 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u14 Z653 14),Z4528,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5366 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z6411 u28 28),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3375,(R Z7413 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z875,Z4832,Z875,Z875⟩,⟨(R Z1790 u43 43),(R Z5490 u91 91),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2596,Z6834,Z2596,Z2596⟩,⟨Z3593,(R Z7590 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z3830,Z7848,(R (R Z189 u67 67) u72 72)⟩,⟨(R Z1125 u118 118),(R Z5141 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u110 Z1952 110),Z5661,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R Z2771 u125 125),Z7029,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u14 Z452 14),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R (R Z1443 u90 90) u91 91),Z5273,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u44 Z2140 44),Z5824,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7164,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z4663 u56 56) u120 120),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u65 Z1689 65),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2432 107),Z6732,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3454,(R Z7448 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z919,Z4877,Z919,Z919⟩,⟨(R u44 Z1823 44),Z5509,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2637,Z6867,Z2637,Z2637⟩,⟨Z3637,Z7621,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,Z7707,(R u65 Z22 65)⟩,⟨Z983,(R Z5066 u84 84),Z983,Z983⟩,⟨Z1851,(R (R Z5563 u56 56) u120 120),Z1851,Z1851⟩,⟨Z2662,Z6900,Z2662,Z2662⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3881,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u71 Z1169 71),(R Z5176 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),(R (R Z5702 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2866,Z7077,Z2866,Z2866⟩⟩,⟨⟨(R u44 Z564 44),(R Z4367 u91 91),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1553,(R (R Z5316 u90 90) u91 91),Z1553,Z1553⟩,⟨(R u44 Z2258 44),(R (R Z5850 u56 56) u120 120),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R Z3234 u64 64),Z7315,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z790,(R (R Z4752 u84 84) u90 90),Z790,Z790⟩,⟨Z1735,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1735,Z1735⟩,⟨(R u57 Z2509 57),Z6773,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3517,Z7488,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R Z7753 u28 28),(R u1 Z43 1)⟩,⟨Z1051,(R (R Z5088 u84 84) u91 91),Z1051,Z1051⟩,⟨Z1893,(R (R Z5595 u56 56) u120 120),Z1893,Z1893⟩,⟨(R Z2691 u56 56),Z6938,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4176 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5198 u90 90),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R Z2051 u56 56),Z5742,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z2944 57),Z7099,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u14 Z606 14),Z4443,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1588,(R Z5339 u90 90),Z1588,Z1588⟩,⟨(R Z2320 u46 46),Z5871,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3327,Z7385,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z845 65),(R Z4800 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,(R Z5467 u91 91),Z1761,Z1761⟩,⟨Z2570,Z6801,Z2570,Z2570⟩,⟨Z3564,Z7539,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3799,Z7798,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R Z5117 u84 84),Z1088,Z1088⟩,⟨Z1925,Z5639,Z1925,Z1925⟩,⟨Z2735,Z6990,Z2735,Z2735⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R Z4255 u90 90) u91 91),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5225,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2100 57),Z5775,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3018,(R Z7136 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z4548,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1638,(R Z5376 u90 90),Z1638,Z1638⟩,⟨(R u110 (R Z2396 u78 78) 110),(R Z6563 u28 28),(R u110 (R Z2396 u78 78) 110),(R u110 (R Z2396 u78 78) 110)⟩,⟨Z3384,Z7420,Z3384,Z3384⟩⟩,⟨⟨Z882,Z4842,Z882,Z882⟩,⟨(R u107 Z1796 107),(R Z5495 u91 91),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2610 u122 122),(R Z6842 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3610,(R Z7595 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z194,Z3858,Z194,Z194⟩,⟨Z1129,(R Z5147 u84 84),Z1129,Z1129⟩,⟨(R u110 Z1959 110),(R (R Z5669 u56 56) u120 120),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u62 Z2789 62),Z7055,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4315 u91 91),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1447,Z5288,Z1447,Z1447⟩,⟨(R u110 Z2167 110),Z5828,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3106,Z7171,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4681 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z5411 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2439 107),Z6736,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3469,Z7455,Z3469,Z3469⟩⟩,⟨⟨Z940,(R (R Z4886 u56 56) u120 120),Z940,Z940⟩,⟨(R u44 Z1827 44),Z5519,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2643,Z6875,Z2643,Z2643⟩,⟨Z3645,Z7626,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3715,(R Z7733 u28 28),(R u65 Z30 65)⟩,⟨(R Z994 u28 28),(R Z5071 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1860,Z5573,Z1860,Z1860⟩,⟨Z2666,Z6920,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z304 7),Z3885,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),(R (R Z5706 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2873 u120 120),Z7083,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u75 Z577 75),Z4383,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1558,(R (R Z5322 u90 90) u91 91),Z1558,Z1558⟩,⟨(R u44 Z2262 44),(R (R Z5857 u56 56) u120 120),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7330,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z806 u72 72) u78 78),(R Z4762 u84 84),(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨Z1741,(R Z5444 u91 91),Z1741,Z1741⟩,⟨(R u121 Z2538 121),(R Z6783 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3524,Z7506,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R Z7761 u28 28),(R u65 Z63 65)⟩,⟨Z1058,(R (R Z5095 u84 84) u91 91),Z1058,Z1058⟩,⟨Z1900,(R (R Z5605 u56 56) u120 120),Z1900,Z1900⟩,⟨Z2706,Z6951,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z335 7),(R Z4184 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5207 u90 90),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R Z2055 u56 56),(R (R Z5750 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2948 57),Z7104,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z637,(R (R Z4460 u56 56) u120 120),Z637,Z637⟩,⟨(R Z1600 u91 91),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u110 Z2330 110),Z6031,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3341,Z7398,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4810 u56 56) u91 91) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,(R Z5472 u91 91),Z1765,Z1765⟩,⟨Z2579,Z6811,Z2579,Z2579⟩,⟨Z3570,Z7559,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z161,Z3805,Z7817,Z161⟩,⟨(R Z1097 u30 30),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1934,(R (R Z5644 u56 56) u120 120),Z1934,Z1934⟩,⟨Z2744,(R Z6996 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4271 u90 90),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R (R Z1362 u11 11) u28 28),(R (R Z5244 u56 56) u120 120),(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨(R u121 Z2117 121),(R (R Z5780 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),Z7147,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z705,Z4588,Z705,Z705⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5390 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2411,Z6717,Z2411,Z2411⟩,⟨Z3390,(R Z7434 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z909,Z4853,Z909,Z909⟩,⟨(R u107 Z1805 107),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2617,Z6850,Z2617,Z2617⟩,⟨Z3615,Z7603,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5153 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u110 Z1968 110),(R (R Z5684 u56 56) u120 120),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2836,Z7061,Z2836,Z2836⟩⟩,⟨⟨(R Z488 u78 78),(R Z4332 u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1470 u30 30),(R (R Z5295 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 (R u75 Z2228 75) 107),Z5834,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7295,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4700 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,Z6740,Z2454,Z2454⟩,⟨Z3489,Z7463,Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z4892,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1831,Z5534,Z1831,Z1831⟩,⟨Z2647,Z6887,Z2647,Z2647⟩,⟨Z3661,Z7654,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3677,Z7675,(R u1 Z7 1)⟩,⟨Z971,(R (R Z5057 u84 84) u90 90),Z971,Z971⟩,⟨(R u44 Z1836 44),Z5545,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2655,Z6892,Z2655,Z2655⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z5167 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),Z5691,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2849 u56 56),Z7068,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R Z4347 u91 91),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨Z1487,(R (R Z5304 u56 56) u120 120),Z1487,Z1487⟩,⟨(R u107 (R u75 Z2235 75) 107),Z5839,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨(R u62 Z3181 62),Z7301,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u14 Z771 14),Z4720,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1723,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1723,Z1723⟩,⟨(R (R Z2478 u46 46) u64 64),Z6746,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3501,Z7474,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3735,(R Z7742 u28 28),Z35⟩,⟨Z1038,(R (R Z5077 u84 84) u90 90),Z1038,Z1038⟩,⟨(R Z1868 u108 108),Z5580,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2675,Z6926,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4127 u84 84) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1199,(R Z5188 u84 84),Z1199,Z1199⟩,⟨(R u71 Z2022 71),(R (R Z5729 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2935 57),Z7089,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z586,(R (R Z4411 u56 56) u120 120),Z586,Z586⟩,⟨Z1566,(R Z5329 u90 90),Z1566,Z1566⟩,⟨Z2295,Z5862,Z2295,Z2295⟩,⟨Z3318,(R Z7357 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z814 1),Z4778,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1753,(R Z5452 u91 91),Z1753,Z1753⟩,⟨(R u121 Z2548 121),Z6791,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3533,Z7516,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,Z7776,(R u65 Z68 65)⟩,⟨Z1074,(R (R Z5100 u84 84) u91 91),Z1074,Z1074⟩,⟨Z1914,Z5628,Z1914,Z1914⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6961 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4207,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R Z5212 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2079 u72 72) u120 120),(R (R Z5765 u56 56) u120 120),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u121 Z2962 121),Z7126,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z649 u78 78),Z4515,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1606,(R Z5356 u90 90),Z1606,Z1606⟩,⟨(R Z2347 u125 125),Z6359,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3357,Z7405,Z3357,Z3357⟩⟩,⟨⟨Z866,Z4822,Z866,Z866⟩,⟨(R Z1787 u43 43),(R (R (R Z5485 u56 56) u91 91) u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2586,(R Z6829 u28 28),Z2586,Z2586⟩,⟨Z3579,Z7583,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z166,Z3823,Z7835,Z166⟩,⟨Z1108,(R Z5136 u84 84),Z1108,Z1108⟩,⟨(R Z1949 u46 46),Z5657,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7020,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z440,(R Z4291 u90 90),Z440,Z440⟩,⟨Z1439,(R (R Z5265 u56 56) u120 120),Z1439,Z1439⟩,⟨(R u121 Z2126 121),Z5788,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7160,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4647,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R Z5397 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2426 u43 43),Z6725,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3449,(R Z7445 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4865 u56 56) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u44 Z1820 44),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2632,Z6858,Z2632,Z2632⟩,⟨Z3632,Z7613,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,(R Z7695 u28 28),(R u1 Z18 1)⟩,⟨Z977,(R Z5061 u84 84),Z977,Z977⟩,⟨Z1847,Z5559,Z1847,Z1847⟩,⟨Z2659,Z6896,Z2659,Z2659⟩⟩,⟨⟨Z270,Z3878,Z270,Z270⟩,⟨(R u71 Z1163 71),(R Z5172 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),Z5696,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2863,Z7074,Z2863,Z2863⟩⟩,⟨⟨Z557,(R (R (R Z4359 u56 56) u91 91) u120 120),Z557,Z557⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5313 u90 90) u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u44 Z2255 44),(R (R Z5844 u56 56) u120 120),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3231,Z7309,Z3231,Z3231⟩⟩,⟨⟨Z775,(R (R Z4727 u56 56) u120 120),Z775,Z775⟩,⟨Z1729,(R Z5433 u91 91),Z1729,Z1729⟩,⟨(R u110 Z2495 110),Z6766,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3510,Z7480,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3750,(R Z7748 u28 28),(R u1 Z39 1)⟩,⟨Z1047,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1047,Z1047⟩,⟨Z1873,(R (R Z5585 u56 56) u120 120),Z1873,Z1873⟩,⟨Z2682,Z6933,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z324 71),(R Z4151 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1207 u56 56),(R (R Z5193 u90 90) u91 91),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2031,Z5736,Z2031,Z2031⟩,⟨(R u57 Z2941 57),Z7096,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u14 Z602 14),Z4431,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1581,(R Z5336 u90 90),Z1581,Z1581⟩,⟨(R Z2316 u46 46),(R (R Z5867 u56 56) u120 120),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3323,Z7375,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1758,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1758,Z1758⟩,⟨Z2560,Z6798,Z2560,Z2560⟩,⟨Z3547,(R Z7525 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z87,Z3787,Z7784,Z87⟩,⟨Z1079,(R Z5111 u84 84),Z1079,Z1079⟩,⟨Z1922,(R (R Z5635 u56 56) u120 120),Z1922,Z1922⟩,⟨Z2723,Z6976,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4243 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,Z5772,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7132 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u14 Z654 14),Z4531,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5370 u56 56) u90 90) u120 120),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z6419,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3378,Z7415,Z3378,Z3378⟩⟩,⟨⟨Z877,Z4836,Z877,Z877⟩,⟨(R Z1791 u43 43),(R (R (R Z5491 u56 56) u91 91) u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2602,(R Z6839 u28 28),Z2602,Z2602⟩,⟨Z3595,(R Z7591 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z3833,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5142 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1954,Z5665,Z1954,Z1954⟩,⟨(R u62 Z2777 62),Z7036,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u14 Z453 14),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5274 u56 56) u120 120),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2145,(R (R Z5825 u56 56) u120 120),Z2145,Z2145⟩,⟨Z3071,Z7165,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z739 71),Z4668,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R Z5406 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2433 107),Z6733,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3455,(R Z7450 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z921,Z4881,Z921,Z921⟩,⟨Z1824,Z5511,Z1824,Z1824⟩,⟨Z2638,Z6869,Z2638,Z2638⟩,⟨Z3641,Z7622,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,Z7713,(R u65 Z23 65)⟩,⟨Z986,(R Z5067 u84 84),Z986,Z986⟩,⟨Z1854,Z5564,Z1854,Z1854⟩,⟨Z2663,Z6917,Z2663,Z2663⟩⟩,⟨⟨(R Z296 u72 72),Z3882,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u71 Z1171 71),(R Z5177 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),Z5703,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2868,Z7079,Z2868,Z2868⟩⟩,⟨⟨(R u75 Z573 75),(R Z4368 u91 91),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1554,(R (R Z5317 u90 90) u91 91),Z1554,Z1554⟩,⟨(R u44 Z2259 44),(R (R Z5851 u56 56) u120 120),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3255,(R Z7322 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z794,(R Z4754 u84 84),Z794,Z794⟩,⟨Z1736,(R Z5441 u91 91),Z1736,Z1736⟩,⟨(R u57 Z2512 57),Z6779,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3519,(R Z7491 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3757,(R Z7754 u28 28),(R u1 Z44 1)⟩,⟨Z1053,(R (R Z5089 u84 84) u91 91),Z1053,Z1053⟩,⟨Z1894,Z5596,Z1894,Z1894⟩,⟨Z2694,Z6939,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R Z5201 u90 90),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨Z2052,(R (R Z5744 u56 56) u120 120),Z2052,Z2052⟩,⟨(R u57 Z2945 57),Z7100,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4444,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1589,(R Z5341 u90 90),Z1589,Z1589⟩,⟨(R u110 Z2323 110),(R (R Z5872 u56 56) u120 120),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3328,Z7386,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z847 65),(R Z4806 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,(R Z5468 u91 91),Z1762,Z1762⟩,⟨Z2572,(R Z6808 u28 28),Z2572,Z2572⟩,⟨Z3566,Z7540,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3800,Z7801,Z141⟩,⟨Z1089,(R Z5120 u84 84),Z1089,Z1089⟩,⟨Z1927,(R (R Z5640 u56 56) u120 120),Z1927,Z1927⟩,⟨Z2740,(R Z6992 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4256 u90 90) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5227,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2102 57),(R (R Z5776 u56 56) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3019 57),Z7139,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z4567,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1640,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1640,Z1640⟩,⟨Z2401,Z6713,Z2401,Z2401⟩,⟨Z3385,Z7421,Z3385,Z3385⟩⟩,⟨⟨Z884,(R (R Z4846 u56 56) u120 120),Z884,Z884⟩,⟨Z1797,(R (R (R Z5496 u56 56) u91 91) u120 120),Z1797,Z1797⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6843 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3611,(R Z7596 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5149 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u110 Z1961 110),Z5670,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u62 Z2790 62),(R Z7058 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z470,(R Z4320 u91 91),Z470,Z470⟩,⟨Z1461,(R (R Z5289 u56 56) u120 120),Z1461,Z1461⟩,⟨(R u110 Z2180 110),(R (R Z5829 u56 56) u120 120),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z7172,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4683 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2444 107),Z6737,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3470,Z7456,Z3470,Z3470⟩⟩,⟨⟨Z942,Z4887,Z942,Z942⟩,⟨Z1828,Z5525,Z1828,Z1828⟩,⟨Z2644,Z6876,Z2644,Z2644⟩,⟨Z3647,Z7632,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3725,(R Z7734 u28 28),(R u65 Z31 65)⟩,⟨(R Z995 u28 28),(R Z5072 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1863,(R (R Z5574 u56 56) u120 120),Z1863,Z1863⟩,⟨Z2668,(R Z6922 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z305 7),Z3886,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1177,(R Z5181 u84 84),Z1177,Z1177⟩,⟨(R u71 Z2016 71),Z5707,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2874 u120 120),Z7084,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u75 Z578 75),Z4391,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1559,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z1559,Z1559⟩,⟨(R u44 (R Z2264 u43 43) 44),Z5858,(R u44 (R Z2264 u43 43) 44),(R u44 (R Z2264 u43 43) 44)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7337,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z808 u72 72) u78 78),(R Z4764 u84 84),(R (R Z808 u72 72) u78 78),(R (R Z808 u72 72) u78 78)⟩,⟨Z1744,(R Z5446 u91 91),Z1744,Z1744⟩,⟨(R u121 Z2541 121),Z6785,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3525,Z7510,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R Z7762 u28 28),(R u65 Z64 65)⟩,⟨Z1067,(R (R Z5096 u84 84) u91 91),Z1067,Z1067⟩,⟨Z1903,Z5606,Z1903,Z1903⟩,⟨(R Z2713 u120 120),Z6953,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4187 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,(R Z5208 u91 91),Z1235,Z1235⟩,⟨Z2057,(R (R Z5751 u56 56) u120 120),Z2057,Z2057⟩,⟨(R u121 Z2955 121),Z7105,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z641,Z4464,Z641,Z641⟩,⟨(R Z1601 u91 91),(R Z5350 u90 90),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2332,Z6051,Z2332,Z2332⟩,⟨Z3351,Z7400,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z854 65),(R Z4812 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1766,(R Z5481 u91 91),Z1766,Z1766⟩,⟨Z2581,Z6812,Z2581,Z2581⟩,⟨Z3572,(R Z7568 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z162,Z3806,Z7821,Z162⟩,⟨(R Z1101 u30 30),(R Z5125 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1937,(R (R Z5647 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2757,(R Z6999 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4272 u90 90),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R Z1363 u28 28),Z5247,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2119 121),(R (R Z5783 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3031 57),Z7151,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4627,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5391 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2415,Z6718,Z2415,Z2415⟩,⟨Z3443,Z7438,Z3443,Z3443⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4856 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),(R Z5502 u91 91),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2619,Z6851,Z2619,Z2619⟩,⟨Z3616,Z7605,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3864,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1973 u118 118),Z5685,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2842,Z7062,Z2842,Z2842⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4339 u91 91),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1471 u30 30),Z5296,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 (R u75 Z2230 75) 107),(R (R Z5835 u56 56) u120 120),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7297 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z758,Z4708,Z758,Z758⟩,⟨Z1706,(R Z5417 u90 90),Z1706,Z1706⟩,⟨(R u44 Z2459 44),Z6741,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3491,Z7465,Z3491,Z3491⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z4893,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u44 Z1832 44),(R (R Z5539 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2648,Z6888,Z2648,Z2648⟩,⟨Z3663,Z7659,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3689,Z7676,(R u1 Z13 1)⟩,⟨Z973,(R (R Z5058 u84 84) u91 91),Z973,Z973⟩,⟨Z1837,(R (R Z5548 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2656,Z6893,Z2656,Z2656⟩⟩,⟨⟨(R u14 Z262 14),Z3875,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u7 Z1149 7),(R Z5168 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z5692,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2850 u56 56),Z7069,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u107 (R u75 Z532 75) 107),(R Z4348 u91 91),(R u107 (R u75 Z532 75) 107),(R u107 (R u75 Z532 75) 107)⟩,⟨Z1490,(R (R Z5307 u56 56) u120 120),Z1490,Z1490⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z5840 u56 56) u120 120),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u62 Z3188 62),Z7302,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u14 Z772 14),(R (R Z4721 u56 56) u120 120),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1724,(R Z5429 u91 91),Z1724,Z1724⟩,⟨(R u110 Z2482 110),Z6747,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3505,Z7476,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3738,(R Z7743 u28 28),(R u1 Z36 1)⟩,⟨Z1041,(R (R Z5078 u84 84) u90 90),Z1041,Z1041⟩,⟨(R Z1869 u108 108),(R (R Z5581 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2676,Z6927,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4131 u84 84) u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1203,(R Z5189 u84 84),Z1203,Z1203⟩,⟨(R u71 Z2023 71),Z5732,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2938 57),Z7092,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z589,(R (R Z4412 u56 56) u120 120),Z589,Z589⟩,⟨Z1569,(R Z5330 u90 90),Z1569,Z1569⟩,⟨Z2308,(R (R Z5863 u56 56) u120 120),Z2308,Z2308⟩,⟨Z3319,(R Z7360 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4781 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1754,(R Z5453 u91 91),Z1754,Z1754⟩,⟨(R u121 Z2550 121),Z6793,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3534,Z7517,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,Z7777,(R u65 Z69 65)⟩,⟨Z1075,(R (R Z5101 u84 84) u91 91),Z1075,Z1075⟩,⟨Z1919,(R (R Z5629 u56 56) u120 120),Z1919,Z1919⟩,⟨(R (R Z2718 u84 84) u120 120),Z6965,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4215,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1250 57),(R Z5214 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2080 u72 72) u120 120),Z5768,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u121 Z2963 121),(R Z7128 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4523,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1614,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1614,Z1614⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z6363 u28 28),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3359,Z7406,Z3359,Z3359⟩⟩,⟨⟨Z869,(R (R Z4823 u56 56) u120 120),Z869,Z869⟩,⟨Z1788,(R Z5488 u91 91),Z1788,Z1788⟩,⟨Z2589,Z6831,Z2589,Z2589⟩,⟨Z3589,(R Z7588 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z182,Z3824,Z7842,Z182⟩,⟨Z1114,(R Z5137 u84 84),Z1114,Z1114⟩,⟨(R Z1950 u46 46),Z5659,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7022,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u14 Z441 14),(R Z4300 u90 90),(R u14 Z441 14),(R u14 Z441 14)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5267,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2128 121),Z5819,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3055 121),Z7161,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4648,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2427 u43 43),Z6726,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3451,(R Z7446 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4866,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1821,(R (R (R Z5507 u56 56) u91 91) u120 120),Z1821,Z1821⟩,⟨Z2634,Z6861,Z2634,Z2634⟩,⟨Z3633,Z7618,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3694,Z7699,(R u65 Z20 65)⟩,⟨Z980,(R Z5063 u84 84),Z980,Z980⟩,⟨Z1848,Z5560,Z1848,Z1848⟩,⟨Z2660,Z6898,Z2660,Z2660⟩⟩,⟨⟨Z292,Z3879,Z292,Z292⟩,⟨(R u71 Z1165 71),(R Z5174 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z5697,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2864,Z7075,Z2864,Z2864⟩⟩,⟨⟨(R u44 Z559 44),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5314 u90 90) u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u44 Z2256 44),Z5845,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R Z3232 u64 64),Z7312,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z777,Z4732,Z777,Z777⟩,⟨Z1732,(R Z5436 u91 91),Z1732,Z1732⟩,⟨(R (R Z2505 u108 108) u128 128),Z6768,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3512,Z7481,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3752,(R Z7749 u28 28),(R u1 Z41 1)⟩,⟨Z1048,(R (R Z5086 u84 84) u90 90),Z1048,Z1048⟩,⟨Z1876,Z5586,Z1876,Z1876⟩,⟨Z2686,(R Z6936 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z325 71),(R Z4167 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1208 u56 56),(R Z5195 u90 90),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2041,(R (R Z5740 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u57 Z2942 57),(R Z7097 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u14 Z603 14),Z4439,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1582,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1582,Z1582⟩,⟨(R Z2318 u46 46),(R (R Z5869 u56 56) u120 120),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3325,Z7377,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z840 65),(R Z4797 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1759,(R Z5462 u91 91),Z1759,Z1759⟩,⟨Z2564,Z6799,Z2564,Z2564⟩,⟨Z3550,(R Z7529 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,Z7786,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1082,Z1082⟩,⟨Z1923,Z5636,Z1923,Z1923⟩,⟨Z2725,Z6980,Z2725,Z2725⟩⟩,⟨⟨Z387,(R (R Z4244 u56 56) u120 120),Z387,Z387⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5220 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u57 Z2089 57),Z5773,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7134 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4543 u56 56) u120 120),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5374 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z6495 u28 28),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3380,Z7417,Z3380,Z3380⟩⟩,⟨⟨Z879,Z4837,Z879,Z879⟩,⟨Z1792,(R Z5492 u91 91),Z1792,Z1792⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z6840 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3596,(R Z7592 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z3835,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5145 u56 56) u84 84) u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u110 Z1955 110),Z5666,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u62 Z2780 62),Z7053,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u14 Z457 14),(R Z4308 u90 90),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R (R Z1445 u84 84) u91 91),Z5275,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u44 Z2151 44),Z5826,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u44 Z3079 44),Z7166,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u71 Z740 71),Z4671,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R Z5407 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2435,Z6734,Z2435,Z2435⟩,⟨Z3456,(R Z7451 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z926,Z4883,Z926,Z926⟩,⟨Z1825,Z5515,Z1825,Z1825⟩,⟨Z2640,Z6871,Z2640,Z2640⟩,⟨Z3642,Z7624,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3710,Z7724,(R u65 Z28 65)⟩,⟨Z989,(R Z5069 u84 84),Z989,Z989⟩,⟨Z1856,Z5565,Z1856,Z1856⟩,⟨Z2664,Z6918,Z2664,Z2664⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3883,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u71 Z1172 71),(R Z5178 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),Z5704,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2869,Z7081,Z2869,Z2869⟩⟩,⟨⟨(R u75 Z574 75),Z4379,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1556,(R (R Z5320 u90 90) u91 91),Z1556,Z1556⟩,⟨(R u44 Z2260 44),Z5852,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3257,Z7324,Z3257,Z3257⟩⟩,⟨⟨Z803,(R Z4755 u84 84),Z803,Z803⟩,⟨Z1738,(R Z5442 u91 91),Z1738,Z1738⟩,⟨(R u57 Z2518 57),Z6780,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3521,Z7494,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R Z7757 u28 28),(R u1 Z45 1)⟩,⟨Z1054,(R (R Z5091 u84 84) u91 91),Z1054,Z1054⟩,⟨Z1895,Z5597,Z1895,Z1895⟩,⟨Z2695,Z6940,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1232 u72 72) u120 120),(R (R (R Z5205 u56 56) u90 90) u120 120),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R Z2053 u56 56),(R (R Z5747 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2946 57),Z7101,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z615,Z4452,Z615,Z615⟩,⟨Z1594,(R Z5344 u90 90),Z1594,Z1594⟩,⟨(R u110 Z2325 110),(R Z5991 u28 28),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3333,Z7389,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z849 65),(R Z4807 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1763,Z1763⟩,⟨Z2573,Z6809,Z2573,Z2573⟩,⟨Z3568,Z7546,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z153,Z3801,Z7809,Z153⟩,⟨Z1092,(R Z5121 u84 84),Z1092,Z1092⟩,⟨Z1928,Z5641,Z1928,Z1928⟩,⟨Z2741,(R Z6993 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u65 Z421 65),(R Z4259 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1312 u28 28),Z5241,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2105 u43 43),Z5777,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u57 Z3020 57),Z7145,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R Z4579 u56 56) u120 120),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1649,(R Z5380 u90 90),Z1649,Z1649⟩,⟨Z2404,Z6715,Z2404,Z2404⟩,⟨Z3386,Z7422,Z3386,Z3386⟩⟩,⟨⟨Z887,Z4847,Z887,Z887⟩,⟨(R u107 Z1799 107),(R Z5497 u91 91),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z6846 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3613,Z7599,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5150 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1963,Z5671,Z1963,Z1963⟩,⟨(R u62 Z2792 62),Z7059,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z481,(R Z4327 u91 91),Z481,Z481⟩,⟨Z1464,Z5292,Z1464,Z1464⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5832 u56 56) u120 120),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7293,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z4684 u56 56) u120 120),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u65 Z1701 65),(R Z5414 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2446 107),(R Z6738 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3471,Z7458,Z3471,Z3471⟩⟩,⟨⟨Z943,Z4889,Z943,Z943⟩,⟨(R u44 Z1829 44),(R (R Z5529 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2645,Z6885,Z2645,Z2645⟩,⟨Z3649,Z7641,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3727,(R Z7735 u28 28),(R u65 Z32 65)⟩,⟨(R Z996 u28 28),(R (R (R Z5073 u84 84) u90 90) u91 91),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1865 u108 108),Z5575,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2669,Z6923,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z306 7),Z3918,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,(R Z5182 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z5711,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2875 u120 120),(R Z7085 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u75 Z580 75),Z4392,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1560,(R (R Z5325 u90 90) u91 91),Z1560,Z1560⟩,⟨(R u44 (R Z2266 u43 43) 44),Z5859,(R u44 (R Z2266 u43 43) 44),(R u44 (R Z2266 u43 43) 44)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7347,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z809 u72 72),(R (R (R Z4765 u56 56) u84 84) u120 120),(R Z809 u72 72),(R Z809 u72 72)⟩,⟨Z1746,(R Z5447 u91 91),Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z6786,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3527,(R Z7512 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R Z7766 u28 28),(R u65 Z65 65)⟩,⟨Z1070,(R (R Z5097 u84 84) u91 91),Z1070,Z1070⟩,⟨Z1905,Z5613,Z1905,Z1905⟩,⟨(R (R Z2714 u84 84) u120 120),Z6954,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4191 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R Z5209 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2061,Z5752,Z2061,Z2061⟩,⟨(R u121 Z2956 121),Z7106,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z644,Z4467,Z644,Z644⟩,⟨(R Z1602 u91 91),(R Z5351 u90 90),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2334,Z6059,Z2334,Z2334⟩,⟨Z3352,(R Z7401 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z856 65),Z4813,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1768,(R Z5482 u91 91),Z1768,Z1768⟩,⟨Z2582,Z6813,Z2582,Z2582⟩,⟨Z3574,Z7572,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z163,Z3818,Z7822,Z163⟩,⟨(R Z1102 u30 30),(R Z5126 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1940,(R (R Z5650 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2758,Z7003,Z2758,Z2758⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4275 u90 90),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5254,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5784,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3033 57),Z7152,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4639 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1657 u128 128),(R Z5393 u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2417,Z6720,Z2417,Z2417⟩,⟨Z3445,Z7439,Z3445,Z3445⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4857,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1814 u67 67),(R (R (R Z5503 u56 56) u91 91) u120 120),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2620,Z6854,Z2620,Z2620⟩,⟨Z3618,Z7606,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3866,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5155 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,Z5687,Z1977,Z1977⟩,⟨Z2843,Z7063,Z2843,Z2843⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4340 u91 91),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1472 u30 30),(R (R Z5300 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2232 107),(R (R Z5836 u56 56) u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7298,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u14 Z761 14),(R (R Z4709 u56 56) u120 120),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1712,(R Z5419 u91 91),Z1712,Z1712⟩,⟨(R u44 Z2461 44),Z6742,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3495,Z7468,Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z4895 u56 56) u120 120),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u44 Z1833 44),Z5540,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2649,Z6889,Z2649,Z2649⟩,⟨Z3665,Z7661,Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38738 ok38738)
