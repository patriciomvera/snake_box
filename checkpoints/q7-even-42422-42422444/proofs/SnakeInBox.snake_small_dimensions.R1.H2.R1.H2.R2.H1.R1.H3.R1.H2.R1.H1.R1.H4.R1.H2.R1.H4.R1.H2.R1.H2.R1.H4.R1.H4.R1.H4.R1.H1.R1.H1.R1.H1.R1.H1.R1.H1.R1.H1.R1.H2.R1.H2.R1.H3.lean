import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s13697 : Store4 := (node (node (node (node (node (lf 1161964990027153412) (lf 1613893) (lf 208914994790492) (lf 7969759128750899150860)) (node (lf 85771907383428) (lf 16040730831) (lf 3375461) (lf 972878685588357156)) (node (lf 125355869642914) (lf 6241820701) (lf 139649520484396) (lf 125355869642914)) (node (lf 417811) (lf 16712016103) (lf 123159530176596) (lf 417811))) (node (node (lf 11074117765) (lf 8412670172895966150788) (lf 140204310388927) (lf 6494001592850987663380)) (node (lf 12550643867) (lf 1008921229322190992) (lf 3506553) (lf 1044936279760633894)) (node (lf 7046750217) (lf 15101321433) (lf 123158187999296) (lf 7046750217)) (node (lf 105015911211163) (lf 15906480301) (lf 134702523645972) (lf 105015911211163))) (node (node (lf 918828892453732493) (lf 14564335753) (lf 3514795) (lf 891803995751366694)) (node (lf 14966579355) (lf 1098997070629994644) (lf 9150359765465805717532) (lf 8781541988576371720240)) (node (lf 24741897609229) (lf 130307766132901) (lf 125359358771296) (lf 24741897609229)) (node (lf 106115691405487) (lf 2023669) (lf 6493992579054663139336) (lf 106115691405487))) (node (node (lf 1712273) (lf 42336231399437) (lf 3547567) (lf 936859783234453578)) (node (lf 1335331) (lf 136904298930389) (lf 8265060165114212745244) (lf 1071975470918910040)) (node (lf 12819226791) (lf 131407143526599) (lf 136351925076026) (lf 12819226791)) (node (lf 12953575609) (lf 2007253) (lf 909828288926007304) (lf 12953575609)))) (node (node (node (lf 1335443) (lf 11953868503918561476612) (lf 2007277) (lf 738672812193251348)) (node (lf 116558702747780) (lf 14966972615) (lf 3391851) (lf 7969849213937586257956)) (node (lf 1368103) (lf 15101321423) (lf 9150539918246993887276) (lf 1368103)) (node (lf 20804255794) (lf 7449698347) (lf 136353669906516) (lf 20804255794))) (node (node (lf 1122313) (lf 13356277897) (lf 1153061708850118846) (lf 828759098391920660)) (node (lf 1286173) (lf 14295916739) (lf 3391869) (lf 828759099868315690)) (node (lf 7046832137) (lf 17248821457) (lf 139650862661696) (lf 7046832137)) (node (lf 846779546229620890) (lf 140203773452495) (lf 6124985639985762959368) (lf 846779546229620890))) (node (node (lf 1433759) (lf 972891882010476680) (lf 3522841) (lf 972870988067438634)) (node (lf 12953313437) (lf 1777753) (lf 123155772080156) (lf 891817192172601406)) (node (lf 8707709976289488486564) (lf 9003074085041039229092) (lf 1867876) (lf 8707709976289488486564)) (node (lf 140200686117023) (lf 2023651) (lf 8560027915313891016712) (lf 140200686117023))) (node (node (lf 12013707411) (lf 1062963875027697860) (lf 3342673) (lf 6494001601647080685604)) (node (lf 15235063971) (lf 14967005387) (lf 116558702215196) (lf 15235063971)) (node (lf 1450033) (lf 9076870068535266394310) (lf 125357211287616) (lf 1450033)) (node (lf 12953559217) (lf 2039929) (lf 1071957875511640072) (lf 12953559217)))) (node (node (node (lf 872488965) (lf 14295867589) (lf 2089087) (lf 101165137297428)) (node (lf 5972860937) (lf 12396644407632502292496) (lf 3359091) (lf 828755801064947750)) (node (lf 15436406946) (lf 140202833862815) (lf 136350985551916) (lf 15436406946)) (node (lf 16644571321) (lf 1941613) (lf 126458870415456) (lf 16644571321))) (node (node (lf 9887797121270329483268) (lf 14564253833) (lf 17249067233) (lf 747687708163620900)) (node (lf 12684861595) (lf 102762974726248130400632900) (lf 3506557) (lf 882806693846089776)) (node (lf 102816082665643) (lf 843875) (lf 1671244) (lf 102816082665643)) (node (lf 12953559213) (lf 131407076245678) (lf 738672811387944968) (lf 12953559213))) (node (node (lf 3288473613) (lf 1044953874766004360) (lf 3424567) (lf 114361558548560)) (node (lf 15100780689) (lf 8120967257) (lf 136349911810076) (lf 972886383511928902)) (node (lf 8707709976289488437388) (lf 61029942616135) (lf 2031736) (lf 8707709976289488437388)) (node (lf 1144019871287689390) (lf 1859763) (lf 7969741112153366380552) (lf 1144019871287689390))) (node (node (lf 14161207443) (lf 1062963875027648652) (lf 3490133) (lf 7969759141945038684196)) (node (lf 12013887651) (lf 14899888330) (lf 105564659515436) (lf 12013887651)) (node (lf 864788446912544912) (lf 9076870068535266164902) (lf 136352327729216) (lf 864788446912544912)) (node (lf 4765294659) (lf 136905775456441) (lf 738672811656380428) (lf 4765294659)))) (node (node (node (lf 10000343173) (lf 125908377247941) (lf 210015244501054) (lf 1071939184619274260)) (node (lf 102815008792731) (lf 15101206733) (lf 3375481) (lf 855785095410728998)) (node (lf 2617548809) (lf 1843297) (lf 1523770) (lf 2617548809)) (node (lf 1414164371814629418) (lf 7315693645) (lf 136354743648356) (lf 1414164371814629418))) (node (node (lf 112711552966797) (lf 15638143173) (lf 17248821441) (lf 972867689532555300)) (node (lf 1302679) (lf 119311307415701) (lf 3441023) (lf 972878686393663536)) (node (lf 102266125508770) (lf 1035953273856082082) (lf 126458065109076) (lf 102266125508770)) (node (lf 1564735) (lf 811091) (lf 855766401699790856) (lf 1564735))) (node (node (lf 1187981) (lf 13758980291) (lf 3350935) (lf 130854232965230)) (node (lf 123155906789520) (lf 6510288981) (lf 7527136358968959959068) (lf 972888582535184458)) (node (lf 16040468655) (lf 131407277777123) (lf 8265096210403906191418) (lf 16040468655)) (node (lf 175926223028272) (lf 958565) (lf 7969786148149640167432) (lf 175926223028272))) (node (node (lf 1220629) (lf 7449731147) (lf 3375457) (lf 8781442902787499622436)) (node (lf 6778363941) (lf 6510321749) (lf 125355869110316) (lf 6778363941)) (node (lf 105564995960976) (lf 8121032807) (lf 9371900864724097204300) (lf 105564995960976)) (node (lf 14161600707) (lf 9445854497302812229816) (lf 882787999732498444) (lf 14161600707))))) (node (node (node (node (lf 1204357) (lf 55531042021443) (lf 2105589) (lf 828759097855049740)) (node (lf 116558702747794) (lf 13893198023) (lf 3391845) (lf 999900283352629284)) (node (lf 125355399856260) (lf 6241755165) (lf 8412553061706957799468) (lf 125355399856260)) (node (lf 12550824099) (lf 16712016101) (lf 9150593983432754987092) (lf 12550824099))) (node (node (lf 11074183301) (lf 1630279) (lf 140204310257855) (lf 8560036929110215540756)) (node (lf 12550660251) (lf 1728595) (lf 3539321) (lf 1071957877524906022)) (node (lf 3288637449) (lf 15101321425) (lf 125357211287616) (lf 3288637449)) (node (lf 855787295844221098) (lf 130307430383788) (lf 134704671424600) (lf 855787295844221098))) (node (node (lf 1302673) (lf 15638077577) (lf 3547567) (lf 936839992025153574)) (node (lf 12819095703) (lf 6376071239) (lf 102265050841116) (lf 8191327243009885143088)) (node (lf 26941055082509) (lf 128108474179749) (lf 1835104) (lf 26941055082509)) (node (lf 106115691405471) (lf 2007267) (lf 828752500516749320) (lf 106115691405471))) (node (node (lf 14027202705) (lf 44535388872717) (lf 3195205) (lf 972888580253483082)) (node (lf 11208532131) (lf 16711885013) (lf 112160655638556) (lf 1044957171689521246)) (node (lf 16040452263) (lf 131407143526567) (lf 7822338327135587500096) (lf 16040452263)) (node (lf 12953575601) (lf 17114800375) (lf 936849886690279432) (lf 12953575601)))) (node (node (node (lf 1597587) (lf 14295802051) (lf 2007229) (lf 747680011448008724)) (node (lf 10604437650) (lf 16040714439) (lf 3441003) (lf 8191327236412815376420)) (node (lf 843815) (lf 17114603743) (lf 8412724198492798189612) (lf 843815)) (node (lf 20804255782) (lf 1630363545496207434) (lf 139652204838996) (lf 20804255782))) (node (node (lf 9664798852) (lf 14564335815) (lf 1153061708849987774) (lf 8560081965106489327636)) (node (lf 1279072873654468628) (lf 14295916691) (lf 3416479) (lf 7969786166841337839658)) (node (lf 1333122666856742920) (lf 1153045214564909264) (lf 116561923440716) (lf 1333122666856742920)) (node (lf 12953559227) (lf 140203773452463) (lf 6493920521460625080328) (lf 12953559227))) (node (node (lf 1695903) (lf 1044949476048404616) (lf 3391773) (lf 101166882144304)) (node (lf 15100797085) (lf 6510288981) (lf 125354795368476) (lf 972881985465417790)) (node (lf 8707655931444491223180) (lf 9003056068993060733092) (lf 139653278580836) (lf 8707655931444491223180)) (node (lf 140200551866543) (lf 2023635) (lf 8781388844198808289288) (lf 140200551866543))) (node (node (lf 14161191059) (lf 936861435992506508) (lf 3375445) (lf 828753601907441700)) (node (lf 11476983971) (lf 14967005339) (lf 9371900838335818137628) (lf 11476983971)) (node (lf 4362477613) (lf 9076870068535266394278) (lf 9371972915721065496640) (lf 4362477613)) (node (lf 12953526449) (lf 1693419988130267224) (lf 8781623031379431981064) (lf 12953526449)))) (node (node (node (lf 1409359877) (lf 15369609413) (lf 69826438225983) (lf 855766402505097236)) (node (lf 18791202836) (lf 14027448525) (lf 3391859) (lf 828759099599880230)) (node (lf 15436464295) (lf 17114587343) (lf 139649520484396) (lf 15436464295)) (node (lf 2031801) (lf 893029) (lf 136354475212896) (lf 2031801))) (node (node (lf 112710479126669) (lf 15637995657) (lf 17249067201) (lf 765702106673135652)) (node (lf 10537312397) (lf 102762974726248130400632852) (lf 3359103) (lf 891813893100847152)) (node (lf 102816082649251) (lf 15504023779) (lf 136353133035596) (lf 102816082649251)) (node (lf 12953559197) (lf 139654017433774) (lf 747680010642702344) (lf 12953559197))) (node (node (lf 5435957261) (lf 1663051) (lf 3522871) (lf 118759605059672)) (node (lf 15101075613) (lf 794713) (lf 139648446742556) (lf 999907981276201030)) (node (lf 11879702699) (lf 61029942616103) (lf 2080894) (lf 11879702699)) (node (lf 1144019871287689374) (lf 1728691) (lf 8560036922513145774088) (lf 1144019871287689374))) (node (node (lf 12013756563) (lf 5436465227) (lf 3539285) (lf 828759099465662500)) (node (lf 15235113123) (lf 14899888282) (lf 112161729380396) (lf 15235113123)) (node (lf 105564995961004) (lf 9076870067985174806694) (lf 139650862661696) (lf 105564995961004)) (node (lf 13356277955) (lf 136904835801273) (lf 747680010911137804) (lf 13356277955)))) (node (node (node (lf 11074084997) (lf 117111747289221) (lf 1720444884026638398) (lf 6272631656766815633428)) (node (lf 10671595675) (lf 14027432081) (lf 3408249) (lf 909828290939273254)) (node (lf 7046750245) (lf 53332690018385) (lf 139650460008506) (lf 7046750245)) (node (lf 1414164371814629402) (lf 7315693613) (lf 136354877866086) (lf 1414164371814629402))) (node (node (lf 774704907479523460) (lf 14564237449) (lf 1157564758855778496) (lf 792724803949035558)) (node (lf 1564831) (lf 1098997070630109380) (lf 3506559) (lf 999900284157935664)) (node (lf 102266259726498) (lf 1876069) (lf 1736788) (lf 102266259726498)) (node (lf 4362592315) (lf 811059) (lf 1044917586049695752) (lf 4362592315))) (node (node (lf 11879456909) (lf 113263389532354) (lf 3375425) (lf 972881983183716414)) (node (lf 123158188507292) (lf 8120901717) (lf 7822284264148849655836) (lf 972891881070067792)) (node (lf 11745452199) (lf 135805726957799) (lf 123157785346106) (lf 11745452199)) (node (lf 21475369022) (lf 958549) (lf 8560081958509419560968) (lf 21475369022))) (node (node (lf 5704491029) (lf 14027448523) (lf 3440993) (lf 855785095276511268)) (node (lf 125905692565667) (lf 6510321741) (lf 126455380754476) (lf 125905692565667)) (node (lf 105564995944592) (lf 8121032805) (lf 125358016593996) (lf 105564995944592)) (node (lf 15235342531) (lf 9187586568371679461560) (lf 909809597496770572) (lf 15235342531))))) (node (node (node (node (lf 1335429) (lf 55531042086981) (lf 2105581) (lf 7969786150348663422988)) (node (lf 116558232961156) (lf 14966972619) (lf 3506533) (lf 1044936279626416164)) (node (lf 1026915284114751620) (lf 1826911) (lf 8412580083304722071596) (lf 1026915284114751620)) (node (lf 12550824083) (lf 136355080093924) (lf 125358553464916) (lf 12550824083))) (node (node (lf 13221666949) (lf 126457663250626) (lf 140203773386943) (lf 6494019607249497178132)) (node (lf 12550627475) (lf 696403) (lf 3219847) (lf 8191327237512327004198)) (node (lf 7046832165) (lf 17248821471) (lf 126456722931776) (lf 7046832165)) (node (lf 855787295844221082) (lf 1957999) (lf 134705745166440) (lf 855787295844221082))) (node (node (lf 1433745) (lf 15638143113) (lf 3383707) (lf 972868789044183078)) (node (lf 14966579351) (lf 188022797303890) (lf 112160655638556) (lf 8781623053369664536624)) (node (lf 130303739125925) (lf 130307497435301) (lf 136354475212896) (lf 130303739125925)) (node (lf 140200686117051) (lf 2007251) (lf 7453223270889304653832) (lf 140200686117051))) (node (node (lf 10134659219) (lf 114912724082885) (lf 3244363) (lf 1044953870872936536)) (node (lf 11476967587) (lf 16711950553) (lf 9371864809538799108124) (lf 1071984267011932264)) (node (lf 16040583343) (lf 135805726941383) (lf 8265096213702441074752) (lf 16040583343)) (node (lf 17248559295) (lf 16712130791) (lf 972878683709308936) (lf 17248559295)))) (node (node (node (lf 1597603) (lf 125907840311491) (lf 1941693) (lf 765694409957523476)) (node (lf 1237138) (lf 16040845519) (lf 3457387) (lf 8781623046772594769956)) (node (lf 11678310562) (lf 15101321375) (lf 125355869110316) (lf 11678310562)) (node (lf 1573049) (lf 1630363545496207402) (lf 125359358771296) (lf 1573049))) (node (node (lf 1155085) (lf 15638077639) (lf 1153061708313116862) (lf 909828289731313684)) (node (lf 10537361557) (lf 1728707) (lf 3441021) (lf 972878685991010346)) (node (lf 1400875) (lf 6913040483) (lf 123158993305676) (lf 1400875)) (node (lf 12685107373) (lf 139654017630414) (lf 828743704423596040) (lf 12685107373))) (node (node (lf 1695919) (lf 1044953874094915720) (lf 3408169) (lf 972874286602321968)) (node (lf 15101075615) (lf 8120901717) (lf 126454307012636) (lf 999903583229689918)) (node (lf 8707709976289488486540) (lf 9003074083391570215076) (lf 1884262) (lf 8707709976289488486540)) (node (lf 140200551866527) (lf 2023603) (lf 6494001586253917896712) (lf 140200551866527))) (node (node (lf 10403111059) (lf 1062963875027697804) (lf 3391829) (lf 7969741127546529169444)) (node (lf 12013854883) (lf 14966939803) (lf 136349911810076) (lf 12013854883)) (node (lf 106114751783085) (lf 8781695141208057757862) (lf 126456722931776) (lf 106114751783085)) (node (lf 17248559281) (lf 206716307144808) (lf 8781695088973470040072) (lf 17248559281)))) (node (node (node (lf 4630618117) (lf 15369674949) (lf 210015244632158) (lf 909809598033641492)) (node (lf 1269787) (lf 123709085573325) (lf 3424627) (lf 7969786164642314584102)) (node (lf 126455515504802) (lf 17114587295) (lf 105565599039546) (lf 126455515504802)) (node (lf 16644571321) (lf 893005) (lf 139653010145376) (lf 16644571321))) (node (node (lf 112711552868493) (lf 14564335813) (lf 17249018081) (lf 792723704437407780)) (node (lf 846763051944411276) (lf 119311307530437) (lf 3383707) (lf 909828291610361904)) (node (lf 95669055742114) (lf 15369789635) (lf 123159530176596) (lf 95669055742114)) (node (lf 12684992669) (lf 1144045712428351662) (lf 792716006916489224) (lf 12684992669))) (node (node (lf 5436219409) (lf 1486230763086635074) (lf 3359035) (lf 122058139943006)) (node (lf 15101075601) (lf 991321) (lf 7822257242551085383708) (lf 1044943977549987910)) (node (lf 11879702695) (lf 57731273252903) (lf 8412580091001303466042) (lf 11879702695)) (node (lf 1144019871287591070) (lf 1108019663920054450) (lf 828755799051681800) (lf 1144019871287591070))) (node (node (lf 14161240211) (lf 5436465223) (lf 3359063) (lf 7969786163542802956324)) (node (lf 8338730055520019054755) (lf 14899822746) (lf 116559775957036) (lf 8338730055520019054755)) (node (lf 97318457409680) (lf 1908841) (lf 8265096220299510841420) (lf 97318457409680)) (node (lf 13624713411) (lf 9445854497302812360920) (lf 765694409420652556) (lf 13624713411)))) (node (node (node (lf 13221568645) (lf 125907840311429) (lf 141304358953183) (lf 6493992585651732906004)) (node (lf 102814874558611) (lf 123709085556881) (lf 3424633) (lf 936849888703545382)) (node (lf 3288653833) (lf 12986944728738600517712) (lf 112163071557696) (lf 3288653833)) (node (lf 105016045559963) (lf 15906676941) (lf 139653412798566) (lf 105016045559963))) (node (node (lf 918820095555379332) (lf 15637979273) (lf 3227907) (lf 101166211055654)) (node (lf 1826975) (lf 1098997070630109332) (lf 3539327) (lf 1044936280431722544)) (node (lf 26941055131685) (lf 107598678076773038304280644) (lf 136353669906516) (lf 26941055131685)) (node (lf 8523358271) (lf 679987) (lf 6125057697579801018376) (lf 8523358271))) (node (node (lf 1187977) (lf 44535388921925) (lf 3440961) (lf 909834886935298116)) (node (lf 123158188507280) (lf 8120967257) (lf 8265006121918684200988) (lf 999917876880851032)) (node (lf 12819226795) (lf 131407277777063) (lf 9371972912422530613306) (lf 12819226795)) (node (lf 21475369008) (lf 2040053) (lf 8781442887394336833544) (lf 21475369008))) (node (node (lf 117108525670547) (lf 14027448519) (lf 3490145) (lf 891813892295540772)) (node (lf 125905692565637) (lf 6510321693) (lf 1409068) (lf 125905692565637)) (node (lf 1466419) (lf 136904835916005) (lf 136353133035596) (lf 1466419)) (node (lf 14161633475) (lf 9445854496202495295672) (lf 936831195261042700) (lf 14161633475))))) (node (node (node (node (lf 1597573) (lf 55531042021381) (lf 2105533) (lf 936849886958714892)) (node (lf 954848892909928580) (lf 16040714443) (lf 3359083) (lf 1071957877390688292)) (node (lf 125355869642884) (lf 8523620447) (lf 8412634126500250615852) (lf 125355869642884)) (node (lf 102266595197074) (lf 7449976875) (lf 9371972926716181774420) (lf 102266595197074))) (node (node (lf 13221798021) (lf 14027382981) (lf 1153061708850118878) (lf 828755799856988180)) (node (lf 837756402579759250) (lf 1745107) (lf 3375485) (lf 8781623047872106397734)) (node (lf 7046733833) (lf 15101272273) (lf 1572928) (lf 7046733833)) (node (lf 855787295844155546) (lf 8523735143) (lf 1103509466550960216) (lf 855787295844155546))) (node (node (lf 1695889) (lf 1044953874766020804) (lf 3326221) (lf 792727002972291114)) (node (lf 14966841503) (lf 188022394601542) (lf 116558702215196) (lf 8781695110963702595632)) (node (lf 6936768500368374268044) (lf 9003074085041039229124) (lf 139653010145376) (lf 6936768500368374268044)) (node (lf 140200686117039) (lf 2007219) (lf 7969732104954111623176) (lf 140200686117039))) (node (node (lf 10403094675) (lf 130305886871749) (lf 3211601) (lf 1071975468637208664)) (node (lf 12013838499) (lf 136354476007636) (lf 8265096193911231774748) (lf 8191246185913173721150)) (node (lf 8781505959783715651750) (lf 135805726941351) (lf 8412724209487914467392) (lf 8781505959783715651750)) (node (lf 12953559225) (lf 17114783975) (lf 1044936277747367944) (lf 12953559225)))) (node (node (node (lf 106663500726404) (lf 125908377182403) (lf 140753864851644) (lf 792716007721795604)) (node (lf 1294487) (lf 1712209) (lf 3482023) (lf 8781695104366632828964)) (node (lf 126455515504802) (lf 140202833862863) (lf 126455380754476) (lf 126455515504802)) (node (lf 16644571321) (lf 1630362445313294378) (lf 9371972933313251541088) (lf 16644571321))) (node (node (lf 9887797112474236461060) (lf 14027382921) (lf 17249067257) (lf 936849887495585812)) (node (lf 10537361549) (lf 1728659) (lf 3473789) (lf 855785096081817648)) (node (lf 3959791659) (lf 827491) (lf 125358016593996) (lf 3959791659)) (node (lf 12685107357) (lf 139654017630382) (lf 8559955857719852957704) (lf 12685107357))) (node (node (lf 113261375897744) (lf 1044953874766020744) (lf 3359031) (lf 104465953898558)) (node (lf 12953297041) (lf 729173) (lf 1277980) (lf 1044939579503476798)) (node (lf 8707709974640019669132) (lf 9003074085041038983332) (lf 139653412798566) (lf 8707709974640019669132)) (node (lf 864796144299262110) (lf 1859795) (lf 828753600028393480) (lf 864796144299262110))) (node (node (lf 12013723795) (lf 1062962225558880396) (lf 3424597) (lf 8560036937906308562980)) (node (lf 15235080355) (lf 14161633435) (lf 102266124582956) (lf 15235080355)) (node (lf 106114751766673) (lf 9076843046387410583718) (lf 9371981922920320254016) (lf 106114751766673)) (node (lf 9445602264933595545776) (lf 206716307144792) (lf 675621317361434636) (lf 9445602264933595545776)))) (node (node (node (lf 9463472261) (lf 14295801989) (lf 210015244632126) (lf 972859992816943124)) (node (lf 87421711769747) (lf 15101206735) (lf 3252619) (lf 8560081975002093977638)) (node (lf 3288653861) (lf 1144037465621381278) (lf 123157785346106) (lf 3288653861)) (node (lf 16644571321) (lf 892973) (lf 126459138850916) (lf 16644571321))) (node (node (lf 112710479093893) (lf 14027366537) (lf 17249018049) (lf 101166076837924)) (node (lf 1302683) (lf 117112149942421) (lf 3408255) (lf 936849889374634032)) (node (lf 102266259734699) (lf 15369789603) (lf 125358553464916) (lf 102266259734699)) (node (lf 864795044787617948) (lf 1144045712428351662) (lf 101165137199112) (lf 864795044787617948))) (node (node (lf 9731940489) (lf 13893214411) (lf 3391803) (lf 127555698081896)) (node (lf 105563720745104) (lf 66526963769429) (lf 8264979100320919928860) (lf 1071965575314260038)) (node (lf 12819243183) (lf 61029808136231) (lf 8486367067296275890234) (lf 12819243183)) (node (lf 1581121) (lf 991349) (lf 828759097586614280) (lf 1581121))) (node (node (lf 7748434236364146507923) (lf 7449747535) (lf 3490135) (lf 8560081973902582349860)) (node (lf 1351717) (lf 14094516378) (lf 123156845821996) (lf 1351717)) (node (lf 864788446912544912) (lf 7047274597) (lf 116561923440716) (lf 864788446912544912)) (node (lf 13624729795) (lf 9445854497302812360888) (lf 792716007184924684) (lf 13624729795)))) (node (node (node (lf 10000375941) (lf 125908377182341) (lf 141304358756543) (lf 7969732111551181389844)) (node (lf 10537361555) (lf 15101206673) (lf 3449251) (lf 972878685722574886)) (node (lf 7046832167) (lf 1585320401457348696) (lf 116561118134336) (lf 7046832167)) (node (lf 105015911276699) (lf 15906676909) (lf 139654620758136) (lf 105015911276699))) (node (node (lf 918828891648401540) (lf 15638143185) (lf 3449251) (lf 882796796496609318)) (node (lf 12819095707) (lf 1098995421161226388) (lf 94568469331996) (lf 1071957878195994672)) (node (lf 26941055131661) (lf 107598678076773038304280612) (lf 139652204838996) (lf 26941055131661)) (node (lf 8523341883) (lf 1666395640378834994) (lf 6272631650169745866760) (lf 8523341883))) (node (node (lf 1450129) (lf 44535388921869) (lf 3522881) (lf 936856484699570244)) (node (lf 123158188490896) (lf 15101272277) (lf 7822338307344378200092) (lf 1044953873154637912)) (node (lf 16040452267) (lf 128108608413863) (lf 9371981919621785370682) (lf 16040452267)) (node (lf 106115691389105) (lf 2007269) (lf 855785093397463048) (lf 106115691389105))) (node (node (lf 117108525670533) (lf 14966989007) (lf 3514795) (lf 936849888569327652)) (node (lf 94569074278532) (lf 6241820749) (lf 136350985551916) (lf 94569074278532)) (node (lf 483379) (lf 15638257893) (lf 8412724220483030745172) (lf 483379)) (node (lf 15235375299) (lf 893021) (lf 7969732107153134878732) (lf 15235375299))))))
set_option maxRecDepth 524288 in
private def p13697 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x52c12847e9865e0cf23f3c0bb0f890dfe199837e8fb706d41d0803902991a6e0de81da8d231a4434d83890d45197e1f2843707ed12e6180807b09710dfe1bf83468bfb0be41ed817f037e1f6a2fcc2f907b61f1a130c30505e9097613085fd04ba17e2130c25f04c2197a3e3c7c7063d1f961d2842c8fc711c415847e185fe1e1a3efc2df05751f76197833e8e77021405a44b9854a0b3c159446f86020b3c03d82c50e760aca1acc35907a910fe21f84b8888706243758443094510f6237843c8f5b1eb415847d782aa1f5a3edc397025e074c22a819881e303c407983d48807101c20181830fb30f5407981a88faf038c08747d5862e010c15047d380c60a823e8c0bb009d1f3e133840e8f9b017c333c0bd009d055e05d815703c6073a259c4b30931186637d83ec8c1b0f5c3c341fb83f61834048866707121922306c60d071218623e5c18d07f11f2601180848f8f11f420047c582ba013a3e1c431084d05ee05f81a102ba073a0b9c17b008a05ca3e0c5510f7f0dec2a447bd865a0cfa25dc31f08fa12ea3ddc437081d022603380a68107022400180828f73084416047b7879e0d1a3dac2a708a51ece0ae81d48f630a9c15d47af851a0ed23d6c47108011eae15382bc877311b4241833d07720ac23d4c2a7057d1e9e10a82c08f4b10e419547a3892212341c747a184320d323cfc30505e51e7605082f28e630854398479b866e003a237c46f0565119e109827088c7118c233479987be1e023cbc07f057d1e5619b8335001d1e4e15382f08f230f2c178478f835a103a22ec45d03b51e3606880cb009d1e2e16687868f131dac1f547878ed61baa3c2c32f071d1c9602c804e8e33000c07f406d80da1272331c3a104dd185603380b7015a029a03ac0a700ea0bc21b2c27f062d0d861b0836507a907ee30a80910cc505de0ab817683f307ec0fc83d483d307b40f4840e8e2702ec0e7470d80c605e225ac32301b912c6004808082e305640b844af8092035a22cc15708b112ae06384aa895b0a2411244ab82ca1c4a017c263005d12a60228043039d09f613e81ce83e707cc11244a5803600aa13ec165084d052e13e8224828f052c2068146893f084c1ce83c3068d125e217870c892b0f7438c448f80461c92159c3db05650ac61ed82b0867b0f6419e433f87b20cfa23fc49f0929118625584a8889712ac2254001892e000222fc46108bd1126230844888fb11fc23e447788fe11da238c47f08e11236247848c877f12d41df4487896a121a231c4a508c510062588400895312a42004491895e100221ec4ad08010efe24883be800310f4000474987ca1d22397c3dd0e5d0ff61ee83fc8e2f0e7438b471187ba1c42393c0230e4d0d261ef834887eb0f741fa42bd87c20af21a3c3df068d0d3e1ef834e86970f7c1a5434d87be0d32160c3e105810aee1f082ba857f0f8415f43f787ba0fda1fdc3dd07f50fe61ee83f88f0710c42074781873a103a3bfc0b9011d1d7605c875c8def10e40d886f68efb0c843bdc0bd062d1dbe38e831680af012c3b74017802e015a3bcc01b01bd1d763ae808a8eef054c027405b80b61dd60aa804e82eb011c02681748ee7011c0bc4771850e0eca3b7c0490765124e2558493077d127605c808a88d3012423443ed87ae0fb20eec16b03b9115e255845688d3010c0bc445980be05e2223c46908b2111a22ec49d08b91db61f6876b8802126c25584a88ed3006406f408d80ca0232220c44108e11d9e0aa874e88f711ec18f449d893e12723b2c47708fe12ea236c4ab08d91d8e18384188ea301643a8476185020eca259c4b5096610623afc281009d1d7600180de8187030c0474455896a11523adc061064e0372380c3bf08021c04248444587ae111420c4759802e006405a4757803200aa3aac27b009d13ee1d384fa8ea302cc3a8475381ca04ea02bc057005512de25b848989561222083c15d026d04060808005020d1d4600f803a8e9f038c086474d882e1bcc1f544a7800e003407f4445896611140e9c4a7080107460e9804903a1114e1f082110575110e22184528e9703b407783d48e930f74171838107e9110622084a08e8f0f84207474585fa0c7a3a1c03304e1114622884548e83013418b471b8e36003a39fc18908b7116c227c4b5089d125624a83be88df127c237473d87c610a2228c4b5093110fe21f845103111cee2358475896a11d239cc1a5034e060c09a43398012002c19c473785a60b121e1c3c30e051cd60ad81348e670e7410c8268863b0c7423dc49d093e11ea398c3df05751cbe21783f68e5b06940d480e50e57057409a4729838a0692393c06901010ff621a83fc8e4b020400481028e4706b40d4472188661c7e0d8840e8e3b011c02580d88e37039c07483d48e330fd41f282248e2f0e8428647158172035a389c28d009d1c461f283fa81bf017401540db81be010c06d470f87ba0ff2386c3dd07c60fe2385c15907690ca6194840e8e130e841e28707836a103a382c3c50e0706cc2074701896a129a37fc15f026d1bf61eb83ed067e1bee24d84838956120a37cc3c50def0e8420746f5852e0a7c02746f389321bc625a84b287df0f5c16a83ee8ddf0f3c1e5836f06d2058c08646ed85a20b342c046eb87ae0fba154c2a90556003a374c17f0376066208ac0eb02b604521f5c3d707d5) (ReplayFast.packedGroup 6 0x1fe3f385430142087403f838310b501fe10e807f11760b2445e407f835e028403f8831112222c403f8831043a06bc21b80a111220c5c02682850e720bdc0f083cb07060fda45dc1af07be10bc20788bb060a13cc2fc48bd8706174a45dc0a103420bd245cc0710939222605081af111122de18281b910e522d60c6872e91631ecc1e988a5916a0bda3d9c1a90f660692134c005001209a244dc0a1111922261e982af0e560014134485b873a06bc1098888843b154403f821d10b613cc44d88410a570bec17c852a913f011c18b489b80fe087429a852d05fe216c279878a911b07144524857850a096a418c0a110620bd23fac405069d0c7618e86ea8fcf01fc29d4403873a00dc42b4269810a22c210ec88d073a01fc0d780a10fce09a420f81a507a60f440c282f7080600dc10e87f5016909a60d780a100fe1f9c448839d062e084c13f825704d11f9e1ce87e710691d0e45481a2826703d4099804e889b01843a1407f842a226c226807e8a8b0a14143888a80ff06bc44d82a7105202841898315057e0bdc2a2807d00fe100c12d800d0e5605f41e6889f114e06e422185508a8b22cc1698544916b0a1418b48b385ba150a458c1af114602ec0d248af86f21532456c8a9034922ae04e872a9153060c0c2800e914f06bc39c804501b922960d283cd113d1136217844c914702d402c80dc914310bc3e5489f8866071439c81a7083b057c21444038142223412c841d0806003a44ec433038a10aa44dc1af054e20a4050889985ee0a144488316912f086444ac1f504b5113617183830899224e1cb851086fb0df41fd42b587960ad41fa4889868e22241a748918092031c39c4867873a219a446c3df073a1ffa01fc0b5007e095c3924831906213841ce87e6911710bc445484d83562134219888c81570bf4055472b83521cac0d2488f8d3a04742f1478987ae1e223f1c6fb07d514161c98504898b131429683030991131617d82fd098918661c986190fd112163f487e3090910561d38414877308141dc483b81f21bf2419c007005514161cb8504834320cc41d8287034122360e284408147028c0e682f3079610aa3cdc34f069208743cd457f85a215fa3f3c1af1102095c050883105e60f3c1e9872d034a0d3410e84490fcd22261e8872c8f5b0bbc1ea473b87b61eb2239c1af01422222224c0330e75024e2398449012513ee27d850091170f8c2134831835e20c2283c3930a0d20e619883a7071513ce1cb839509e513862708839007e06bc050873a91130bcc1e2840e906f0a1c0274507872e0e54283437381420dcc2bac3cb05e5139e430837289c30024005883689bf13842ba84df05f6139a2bac2fd060615d2270c2ff05f20c042704887804200f22b1c5630606136a442c27b0655220e16b83db0f0d220615780a505e521fe13d825a90fb07dc141825a848f091c00e824e88831104215487b84ca1ec243cc3e506e51e5e02581d48437086c3cb487783621eea43ac067010111760dd845c90e710bc42348718422020415f486f8536013a436c3dd086a103a3c2c3930f09105e0de841690d710c43f548698866109a238c4710909219e109837e909b07144264865874e15322b3c3930acd218e003810290c30f04207484d886621323ddc3dd0f7512ce02480dc891712cc375447f88fe122c1c7431f860e0c7a42fc29905ca0caa22ec45d0dd5217607e834c90b70f5c1ed853c90b302dc0274857843a09c242ac15302f1214e24d83ea90a30f643d1484b847e212a427c0eb02b604ea426c42d08560f9c411484b84560db2424c045008604ec00480a6908f0f8c21547a387261e8a422c54d074e154a3d1c32f0f45210e0c785a290830b443c3483f872615223f9c2dd0fe51f5613f87d4805f014c017446f854a11ba076c0ed022120be0de84188e5306ac39445d3885e174a39ec42f0e7900fe4178839007d20f612d82a703ea0afa41dc25b001a07f43ce8138907300140038837826a013412d41a1880a109c21683cb03420bca41ac0a105e920ce206883181420bcc1e981a8905f01140238135001a096a416c28d02be013a220c3cd03450fbe22083ee90570b7c19548298142118a226c2bb07960fd20aac155022504ae09587bd09061132413c0090006040a412c0e30221208e143815f07611cd6218842a8af7008c04344cb872a0e4c2bd4463854e0bca044c0c101110ebe0758734875b12fc07c84ca84130eb402683ae83e309d40f88263002a014c16782d30412118c1484583859e0b4c16a8582867b0e6419e4821815e00f240fc347079e0afa2edc0b101ad174e1f183f4877f0fac1df8498867f0cbc1c9833e86e3176c2e9436d86e20f241b6481d874200e4138481b85f20c7a397c3e30e5d20661cf840e902f0a941584815822e04642ec4813823a024430e481187ca203e1c083f48c5706f420c81d9097b117c25e45db822e176a23cc4790e6d16ae31585ab02421882406c11d023219ca405c33306dd11e623a847888b7116c0ed4809879e0f4c07a4807835a0692402c2bb0109200e025804701b920063a5810c8fff06bc20747fd83ea009400747fb804a088415c824e8ff301c404547f7843e1fd6011834c8fe711741f541ff850e07fc12d47f184a60bd23f7c4cb00f614da3f6c1ab081d1fae1f384268e3f10e438f414b849a)) (q (ReplayFast.packedGroup 6 0xc2c179459382c6044a2c5c309110a0bc216dc2db06021832221c027088511b6166846d0dd516261ab83530da9161609880008afb02dc03087548a6702dc053452f844a0034088452d90e606421bfc215073e0dfa21fc43f0ec514ae1e5884d05e1147e22b819888db126c23688168a0f08543d844f98072198a0c2c393030913861c987e8896f0e743d0442f885e12da239c39f08e512ee08c881282df05bc0b6804e896f0f8c2138165108d12ce1f383ab085112ae06a848c8927095c178449182b21f32246c1c9038e013a243c151029e05b409d448583760762107c335041e0d1a1b3c36707a9054e34481530d1911de17d80f088e70cdc07d834888cb0114259409d801e02744564449882619ea0d2c0c70349074e0e986ab0c0a050433a41d383a604f40a1860083a717fc09f867082a7104c3454137813e074a017c153026d005600a802e888b002438c444383ea003a20ec15d0275043e2f286b9023a1a7a04bc161021d01de04b80b900ed106e36586dd08261b821dbc85705ed0ebe04f800e874f026c1794247848e170c406866a861b01c41ea4295808a011c1db4247852a091a14ec163021d0a5609181170b9d09e62f386bd023a1a82134c03904d9091e349880d0bad02160128084840f01a403583d48343068434981210bad074e15782f28343047c09485ce82fb0f5c16687e081c30ab412d403381c200ca04cc289049d00ce01982d50aa2026400081a1079a05f204cc03300020a64000843105920c2c1954033806602641e981d3057608441f081af040d080e12782470055026604c8032825b04b4101426187960aea04cc001035e028441481a50352034404c83090f89080e129838e83a700cc16f8000830b0cbc1c540e181a60002019c00101a600cc07083e9030900ce07081af014200cc0d281a9037204b42a982610dd5038607081d30405081e1d1840f00020f4c192879c840700040698185830a0f4c000879d061a022c0c883210ca5074e00080d300020f340d0c43505ca1f2a079c30b0f39038601981a10a0e03840d780a103520ebc096872b01e600340d281b90b12000427083050612096c17b82a30796167c20d83a5074e166c2be836b05fe0dd42424099835e026444841a1800206bc05081a50352057406581a0839b0f9421a82e5101d068600080d1009e095c184883482fb00040d780a101961eca099c1af039a02640d240e1835e00041d1886c80ff072c20e81a2807f0a7414a804e8067000421881af01420c2c0d280a3106a11cc0e581a101a2147c0274001807e080c019800107a60382000c269007e01fc42d807f00020b4444c860c806700cc0e9803304f103c61eb8840806700cc1348001007e01fc27c82dd01e2076c17d852e807f00fc1e980e1007e0f4c050886f0f3a0c54000817d1166229c0dc844281e30f341e380f081c306bc05080e0807f04cc459803e826700fc103813309ed00fe103803e859720bc3b282c484ab0cbc1c98254840f09a40008207035e02840d281a9014201fc44c812d0596108e17c853a859706e416542618936126424486f10f0a1064129826085970f642488445091a0c143f8878484f306bc05081a501761eca134c0a1035e06941f082a7105221bc21187d883870e4c0e1425586f620ea0eac1d502ca05841b64207800200cc2c582d705f206bc05081a9025a0f5c1c987a304a620d418287c6800300042a841d387a621ba019c03303a6080e03f858c83a7074c019807f0b0a0be41eb88990f15076e1eb83970f0d074e019807f000216620c1c447052104ce1c980f906f6070a019c1af113600cc2c082a5007e0b34197839307b21bac3c3849b05fe124c099852c807f00042c9403380fe2264019803f05ae0be41ec8786807f000401982f907b20b2c152832f0e761c04102817d007e14ca099c17d007d00ce0008589026614ac16e80a1007e0f4c17b879d062a06140c180dd0e7200cc03087fd03b609c2099c07f113200042c483d9108100fe050851f035e00fc39681a9034a1cac1d781cd000a03cc224813283870fac37d87dc838311dc39b4181819e013a078c0a1054e03c417b821b0fcd0386446886e807f06bc00488aa8003150c000826900fe21bc153854b10b600fa000c73f000209a403f81af014221bc1e783d3034a06a41d7812d038606e41ee84370fda0e441d180cf0f8a095c41a830509560a2443c886508350006134832f07260f640d780a110de0a8c1e982a703521cac29f812d01c20be4165873b10a2074c38082050406081c24381811112000413c846504a900fe39f826910de0f2c1e982a7055e06bc050872b000a06940e081c3037206a421b84b7010a0fe401f82c9106a0c1425d8418896f06bc0f081a48837222425b841a91330e5c1c9850c8e7306bc451804901761ce2444c32f07191f663ec872a8e7f09a439f886e89c3028427082f490df02840d788990f39216e17c85848fcf0964454473f854e2222134c1af1136028413445f9885e1cf4146884681e3147c0d7872b03520694002800902ba03c40e6804f054e112228fc31304ae0bd2134c42f07ba1ffc3f382c905c6076e0d7826902fa0f4c1c8879d060a0c5406e80450e7206e42fc851f0e7e076a134c1af04d21caa418c29310dd1f9e1f188a083f307e41124485840a121210ec1631001) (q (ReplayFast.packedGroup 6 0x18dc09185b68d6b0c441d8842c8af70f8c2bd888a88b706ec22d8070829f06d40a7469f854a1cc21c6c30b07191a4e3b1803281c30c2c2cf80e105e901d603a82f48ce30e84390466b8072207427c857d016919761f3830f0ce10ee61d0887682bb0ee4429413b82761a4c0ae8428829f0e8401c814e8a57033c1b742e187c60b84238c30b077715ec158c30b0f850816102847105610e36295889c83330f9c39c842703720e940cc83bb071918ee02f88548c0f0c1418e43578da21a7c1ab86e08b630f7c1cf871e8ae716cc08b85b08a3f046431d447b85a211ea0a8c1b500720e840a842b985720212289c3e507f1144633e866b06ae1a1a1dfc2a5077d0f4609185d0835706ac28f436f891a197210ec3d1079a0f4c1b7821d0df5030e0ad80c310e5111e1ce8219103d0cde1c187f507060fd41e4834a85230cdc071834880ab0e2435a405180a2181c02a860280a3014402986b684e7144c0b58572834706b40d1425f82d61442018c27304be0a4422380308cc30b7c160464787aa17ee15782ad001d15862b881bb0ac103fe00d8103066603fa12ec25d0c8e17ec13186608beb07d4109825a8af710c439a85f50655021e2bd8087069900860108102833f0a1c12d4073817e067c03947b38356068a379c6eb0de6105a3d6c0f90a01187630e855e834b10a40d2842a8f4f1e4c12d872d10790aae1558080896f0dc41e784b68f470e542bb46818d021ae408b869e897b0c1425e47a1817609f23cfc3950a6116a62d4853e8dd30e4c3a345f7845a1ba2268c4d100f614f226ec1bb0a35132617c84c889b7136c18082f909b907fe0ff82f08aab15542fb479d812a1e7a1dcc399077117d603085f4896b02f425a4467873a119a019c33b00651e6e16f87b48f1710d442f430f88620c3a0d7c3db0f1502760d7809c890f06c4243478f83562232051c3150145016602c88208e37008c38d40258102020c01287b08f0f0584089477d837601c23bbc00107421ffa394c3d30796227417587288cbb10cc32e447b88f61baa0f9c25103e6093a32fc3810cbd1dbe05e876e8edb06fc0bf843e85b30b6440d407182fe0622032c06500e20af2283c2df0a0d1d9e19984b687730bfc1dc473187b61cc23b2c7b104ca1e4a3b1c3a10f1d194e1ef88188beb0a042f743ef85aa194a159c30100f60fbc159426f873a0964106826e828303e42a4402d805a05042fa475f80be03723adc0eb022605840d1474b83a21b2a21ec3db0879197632e842a853b1d2c14e474787ae1db228fc1c50cba22721c3c3870a3d1d0e1ae8592861f0f9c18783a9084d1cfe109834e8cbb10cc0f781a50851191e12e865c805b00b40a086330286191a257c045095d1336266807b0a71010602c80408e7710e43f6473987ce10aa13ec27d08551cde1e086f6867b0b5c3c44205840a0cf2398c30100f610f2396c00b000e0202395c53b00f6133a391c163106d199e14286668e33101420681ee8e17194c30880910b6d1a661e587308cd304bc34c42b1854a081417f82b08b1f0dec2c740c7818e0c5a311c1af0e8d09a61d082688bdf05943e8436781d61d9c0a7401d803a00aa031c0630c4504d609d880702690d8e1b183668abf157c04785ee8c4705643af460182b20ec22afc0b90bdd0c36045806f06190d6e00e80de84cb0994300435986b60d622abc5570376157a2fbc56b037615722aac1bd037e15522f8c1bd0aad09e60d68278828317c40a0813d0bed17c62f8813f0c69173625f807b09e9168e17385a28443009c1104087804a021a2e0c3dd108516f61ee85af832e16822d5c28b044909e639180bf034506860d082788b5301ec26942778482046a090c5ab024216bc08e862280e701cc05341218242047c2d4411b84ee046c33485bd04ee046c33485c0823709dc0928127023617322dec11f0b791ba6113834685670a9416682b288a31bac22886e88e0f08543db87de8c430b7c3d344bd897a20ba090c1210252188230ec141027e1872380c3a10e0d1bee1e683d106d119a60908129024e19a20d3c1ab034d1b061ce879a830f003400581868acb0e741a34559872a0c0c23044d7829e1ddc0a844d58ab2135c17c84d48ab30bf4180855889b7159417e84da89c31f8c270430984ae0c24178421f873e087c42e4697866e03ec25b46778432207427c887b0432207427c827b073e0f7c41480bd0eb61c843be466f85fa11820c2c253030917262e48536826304c40d145418a8203e427b45c981f213d2044c2f701120bc2248c05d01b10dc610c82ba834b0a3424840c18182069213bc27706e2172213bc277023a046433b42778cde048c34b427584ea09dc36046ab801a00140d787428d43009415d4699837e05fc0cc41a98f5a06a21a7c39d069d019e033806b05e515be36483550d31155e2b781bf0aad1a6e10483b1051a10aa349c15f02751a2634486850d7a045c35046898d12049408d86928d1319cc08f866a8ce310cc246842a858f0ef416344bd897a1a6a331c061065516661ed830108c1165e2cc837986f20dec2cb45998b320ddc2cd4207840e0202302c0c50ff1180613d88948bff094c178419b82fe066a0adc0c5011d03fe00d810301fe0e7c1a340eb81d6056c08645e587ca175e0898049011d173e02e80dc83ef0a0c0fb82248b8705643b9870a8b3f) (ReplayFast.packedGroup 6 0x7660a887db103a09a407281370885026e218809a826b011409a41d58bc217a41c485d483770e5c27e419589360f5c26785590a6102ae3a2879d0155062e03983d482bb0c2c435412d84321ea2084c2a7076e118a032c2d500ca042406d85070a760acc26741098a4e042407f83eb0946117c0ee84fc8213149c096806507be06d41cf878301fe0fac24c8475089e1bc411b8553066620bc3798305074a06f43be820b0a32062c111810906e504b609681d4829f054431d814e825b04b429383e9032a019407f83eb09321bc40ae817309fa05ac16f86b882bb0f7c0da839f0f060dfc11b412d8a4e019407f83eb0946117c2a1845d03ba146427e86770f3e08ac29840658a92019409683930a760b6c267412d8a9203fc1f5849b09060cfc07c806507d6126c24484fd02ba14ea032c3e9032a019406d824101fe0fac24c844f025a00040dd82550efa13ba096c54901fe0fac24d8489072604b40ec415d82ba04b4298424181fe0fac24d848304f209042b4429f82161492149c3cb0e6906ee07f83eb0946117c00081bb03ba140a147c2fd0f1107561f482e707d206540ea42798a460cfc130c0f909e1090607f83eb093612241c9812d098e1d1a11bc845082e154a0ddc45103761fcc285412d872604b211ac4af0e4904b60e1832f09c203dc100812c84570bec3a34077872e19ba037c49d011e01bc03b4227843a1b02039c3cd00e5021615b808480c3018425a421d866a111a10bc2f9067904b60a7812d09f1083e2c186de80e70f4c039859e84170b1c0c4420788620c2c0edc7a10e69019616f806507dd07563bf83ee82fb1014203814881ff1efc07f817d03aa083c2a185310f3e11da0ecc54308ee14c20eac17d05be01941f4819307dd06be185830f10d60eac3c6417d87d21f0445788670a761e7c0be853080cb019424e416985be1ec43da82a70b161594105825a81ff22bc0b480ff07d20dd43e08333035e0f7c16f86210d32085c10341af87d21f04433848b0a76219c3cf81ae83a30f9c238416981fe0f5c0ec87bf02d207443cf876b11661baa0e8c21506ea219c1ce873306d609c20c7c2c90f6105a63df818f0a8607643cf88830a7503fe0e88169045607640e88169045622bc0ea8169026203fc0ea8867113208720eac8b301fe13cc306416982d20d3c14c848a82d305a414c86ed01fe076c27e41d18f7e063c3df81d109161efc0b481d1842a0a9c27187df0fa905a607f84f308d904c616487b481ff1efc09885b101fd04c607f8131073e0f7c3908131031e04c41ba82a10ec213ac457413182620dec0e8413182d20f8407f828f02620e8439085430aa6075418e413182d20a3c26285430c0e138a07fc375026203fc06d8227073e1c1a113c37908620b7c1ba83e707760c4437a83ab09660584130836d079e089c3ef422b85320c2c271421d8c1a07662a181d585fa133a0e8c2d10b1903fe07f829902d2063e43388ae82d30d3c2bf816881ff04c41ba80ff031e11cc1cf88af07be0f9c19985f706d2087440586ef06c5063e1f481d10b2d03fe1f4818f06ea0a8438681d508e604341ba8689034208dc07f88ae83ab137c265856a83a30f9c0e882c908e10746245848482d320fc3064131915e04c414c80da826305a41bf816907d2063c0ea813103a2157414f87150c9d04c614b829f0262089c15387de83ab0b54274416987d2075414c886708761bb411586ed07d2063c0e8855d03b213540b4824105ad08ae14d8293026208ac2e0876283ab0fa40c783750aae0a7c14b81d506660e7c1a385f7040208d409881d104f2136417f81bd05aa1b2a13cc27908db1834166853a84f311b43d141d589160b54242413186ea0874098805704f104c60d6837503aa04c4027455786ea0a8426f86ed0ec21214275c47306660e7c08685f706d913a626584c50c19138e3c9827b0f4d122e2718577060613a2242c4cb0c190dae0fb87d885af1abc09485de84c30db4425836b044e09820ecc55d0afe0b5c24586eb0946117c24281d90ad60c1c2b344db8be2155a10ec3c7043909e637d836d01d609e226ac55d0e95121626d848509a9139643e826504990bfe2b184eb05fe13922b1c301060615e226cc56306020bfc26c458790fa1fea2b5c57f0c1915761bd855485af15ac2c7858705ae11741bd855c841f086410741ff879207fa2b2c7dd0f5501ce18580730e6914d627e85190cd2154a290c3df073a1e0a04dc09b061609f228ec0830abd138e18082ff09c511460978450898f148417d851c83ff0f3c18581ff056111560da8652888f08342b2434f88aa131c17e8534841f0dd41ce8447069e01f410747e388721c0a2ffc839060a17fa042c06b01090a86022804d0541132603082a0841f0dd410783df068e0f3c1e484c88fc30bec306431d860e0c723eec2a70111010e021889e84a30f8415383d4842f085c12880190581161e1bd85868aff0b341bd857e8fb3005c125456b86f615aa38dc14900420532350c6a10579132638d82be88ab0c042644419851a06020cdc3ab0752013a04ac1bf0de2115420c83050336025423147d187c21c0a3e6c2fd0e8d1f2e30a859e804b019c01247138e2610b23e2c0470096035a0d3c0cf019220b405081a68f8710cc06780c903c217e4259804e8f6f0a0413541a58866078c0d247318c96)))) (q (q (ReplayFast.packedGroup 6 0x792007c1b50072054407e80fb019207a405a80d307be19c4007806b056d07a613783ae83cb0804402415182a20e7c1ef81e8813b00e40da839f08e608740e182fb0006121c1bd81e501390bee064821d0386034c07e847307be19c41bc4213842613e2179c7ef00ae134203ec2e50af500d618583a108620f1420583c105e60ac421580bf02ca01f401a884900be053216bc2e50f160a6404c413387b204ca09dc13b05ad0ba600284b0857f06cc1ef84330f010aae1f2837c83db07b42b442a981fa03ec00741198cfe178c08c869c84e31014138426184c2148a12cc2590ae6048c08e8630853702ec05e88728503024425d860a84d31a2c36181170d49096631a851f0b690956190853305e508fe02687728473196c30980910b71089e234875e83ab048411381d5012216d408f85b283ab07542e8811f0bb1089e33280910b75087e0758155028d086e3c385930e79083e20380b5016e173a0f6c16b0a19077618e888a838711cc00780fd044d06e61e7821f055104ce1ed8536817302e409941858846150a0b6c16b09f905a607c84fc8277157c30e81430c4904ce1868339011503d61b2826a81670f1c380407d8612013a038c45305561ee202bc065005f03fc01740338626124a017c13b00ae1e6c09d80570422007c06780c90276015c1f0802f0ce213e440e827b0eaa05bc3ed8585069900be00f813b006600bc1cc8552805f015c09d801f07c210cc349807102660f2c10d83c9079a0b5406780c907d2084415f807d015a070c07b80b306fe00bc3ba80f504b2003a059c28104ae09ac05982be826710cc16a83eb0936122421483a503ba0a9c056818505ed01c602b83e1003e04ec219869305aa0fac0dc8070814b199c17f40718932113c0384057803e04ec0d98057086605a41d0867110c20f1c052807f886606cc0e2813300fe227420c8428814b06cc21983a110c206943ed80a302a1018e18983a90fd5015e00f81b3027603240b483a100720fa419d819307da126c03181ed02da0d9c0b783c300ae20c4134828309ce1c041c285a480c7054407b80a480af015c031877104d1080611c823f103905a60b4833b11320d820b4c0d3003d04ee0b480f7076e0cbc37e40d9801a218a052c483067d028e072813a812b133c180853a803f019407f801e81130a64108882b0fbe1984174875104d5007e107801f07420bec1f0872104a9007e18182fb07260254107834f01121e3c30c820106d610cc15380a3014a1ea4438801f04d60a6c06c408987260c0c17d838b07da186424d8201054e122415f878504a602221c5c38b0f9a0e5c27b438b898604bc25f434f8a8e1f34269430385f61e6c10742fb87260c0c17d8095069e0e3429f434f812a0bec1a783010dd10d3e1c684d285f70bec1c98303869e1d1a17dc2fb0872083c197839305aa0fac24d830b0912035432e833500ea094c12b838b091a1f9217dc095065e14fc28d817f05f509562a9809584aa083c1d084cf012a0c0c1f0873b0dd20bf42a1430387da126c1c983d906060d3c2304303812a095410783a106061cea04ac4cf04aa0fb410783930936126420887470b320bf429d809507c21bda12ac25509f90e661f6849b08ae104429a430387d2064c041872b0b41083e107853083af075c032420f81fe133c18183990e8d062e1f082a703fe062a038c0710a3106560da866a804b00943d541818b9a0e6c3f74169830206541d3842101fe05a40d983e9041e0ea40c9852a841f063c0ca80ff02d20fa40c083a7070a10940e383b1050e1e4c06981e1041d0e9e0ca8181038a055c0ca80ff02d2060421983a70fd60c4c067848c874f06043c383e9031e0e140c9868883030e9c0ca80ff02d210cc1f4837f02da0eec21983bf0e720ea418a8180877f0ec434d8287051a1e421ddc3a707d2065407f816908660dfc0b68433085a0c541898180874f063c0ca80ff02d210cc1f483a306e61c0c06981930b06168a18bc57510d105a60c78169098a132c3a34169832a0e9c18b816909161d1c1dbc3990a6105a62198168874f063c2a44397825e145a18bc38d03290bee1eb82cd077d06560ca85528183030418b4195831e0fa43e081950a62150c17d830708f50656069819507d90dfe0d9819303dd014e00281108063014c018434d854e1ea430a82b686930d3411e834886f70f7c20743798bf6027c15b437388661f4210ac71f00c9063e0c788b30a62063c3cf87e10a85063e0c780d300c9063e3cf818f091603fc3a3418f842a063c28380ff098a1e7c3c440958ab602542ca43618a76085c2a1435986b20d84125436d802e090c1354281850209fc216436b85da213212fc25f0ae10da6075864486c710cc0e384b2867b142434f84c085a30b4423841c98392029a19ac4330092012c0e486b482ef05dc2164099813207ca18ec42f07610c46206879506990bfe143842685f31bfc083842885b70c541d342d78c3a186a107c2e7041d0b461e587ca858f01343cb42b7914a0bca159c23b04e1096612c82f680ab01543484279886e144a120c241102a171c08e867484831a541e8866c83ab191408e864c80ab015408e81d480ab1aa402a86be846f011402480d8802717142e583890b7d004600980110abd08ae36b86a306aa1b92105c301087907d6153810903ea0bda0eec2110f51) (q (ReplayFast.packedGroup 6 0x35c02c80630fb6051c06c825a80c70c2c017888b0139014618582b10796167c017843100a2013a01ac02f08b2017c18584310e6a10b41e5815905e20a1c01a400b805e0c2c218800b00be018c32981ad02ae10b40ac84550f8a00d2031c17102ed002e017830b0862002c17a82f1016e0f2c13e80370562028400ac7c50761002e185800b005e10c421682b10796167c05d8051002a017406b80b10f3220cc12d4015805e0c2c218800b085a02ec15883cb0b3e014402c888b032201b400a83270e1501660578234802b0c2c005888b086200bc15883cb0b3e014402c819100ca01b400a84550095016644b87a880a301343e280a10e250056017830b0016222c0c88051086210b415883cb0b3e019403681f707be0c6402580a9014202c42078713009a05842fa824b0682097c08c86b10c0609d400a404b89a21842005c28700160ec201ac30b10b217bc149859e801700bc21880450092002c22a80d680170a1c02280370796167c036830b085e07dc1e4816302ca01244118431006a096c44a800b000e0164195806300961102031c02f00ca166c1ef84310a6602c4207819100c60d2c122824680b300bc032859b07920c2c218832700b22184220819100c60d2c121870a80c701941a0856101f50166003800b0097129c1884035805e176c290402f861610c41c680350096034c06684ab01aa01d402788730e6a10b4391815902be0f2c2cf86150a660024001800b0076096c02c832b0112119c1648899020a00bc38c82b3048d00be0f382f310c204ec19e802f0e2d0166025830b01a60e34066807509561cd41e5859f0a66002c14c825a809710c4031804b008e013401a830b071a034c03a827b050e0a0c2a280a506560c5c21683cb04aa01b40f081e30012025c02c8245015501662228246806b0c2c1c684310362194c03b80d300f200d4178809500960a1c053842d0012000c02c81e3083a209c0a340ab8cae03f407f859a812b034c04a8035871a00d43384095861610c41c6807700f20bc412d800b0a6501e61e582af039210aa03bc1b1061610c42cf82f5062e0ab437c819e80df125c0f0887280c3112434140578f5a152a00fc08d117201ba007c4d10a390006030801f0a760b3407f8057073a0f7c00f807700020254032873b0fda150c05c855307d6128423e831e80030e741ef800f00021f8c032407780ae0e741ef801f0a7614640328077001e0afc3f184fd0aa617f42a140778a3205fc03280ff003e025403b855307d61e240df849b070e1d3203bc51901fe015c1ef801f0a760f5c33884fd037604bc10b85430616035432e854d066a0cc403a82a504a611fa00fc01f00c3063c02b401f80ae007c03081250aa501861ce801f01fe0b541f58499089e02e415f86230a4e1df428c401f80c20e741f0801f042a06ea030c12d099e150c16e807901fe0f5c1f5849b0942112c03b847d09fa1a5c0dc80aa803f049c00f855307c2075c293867109fa02e415384cf073a08641b887ed0f520b2428c87dd01fe0fac0978253051e126c2a1845709120c2c1c781990662153200fc0f10a8604c4375860d0936126424486f1054e007c2a4839d04321ea4030854d06661d9c3fb872701020944222873700c9049e00f854881e3133c17e80f0824b1e6c00784fd01fe0fb424d8457000219a428c40b98866019202bc0570a9102ce08580ca81470b8c110409d8a9205a408081730a4e05b40cb867280731e3401bc30b0562059439a4033886606cc15f80370f760dcc381870500660b6c06780d3009e0d8c1c2859705ce160c2d3403780720f2c0d2803707420afc01c84330812034c3bb810107960be415383d3079e06cc06780c905ce160c04e88090482064c32387590d120bbc1b6409d88660274214819b0b250276219848d00c61e1a01bc433006e0d8c03180cf0192013a01bc1b300720e84219840901a61ddc15f810107960be415783d3079e086c04e88090116191c01b80a30eb2069412c40a387960bac17788690f6e077201cc0cf007101fe08983e7100100e6219840905b600cc15f81b3091a013c259807f085e1cf41f183a502c618041b780b90072028c059812481471d5c00b80a3016a174c176827704d5049609283f3048102ce16483f504b2028e3ab801706da0bb405a408f8b56061c0fc407f80660b6c2468433009e12cc15f83850b2e064c047865680730afc0d98433020200e41d084f90e1202cc430825705b601fc0b780a30299049608d829d024e04942f681230d1d049609481250b95049e36385dd024e19e207ec0cb0b1208aa07dc56f0d9d01ae041808100d60aea06ec2df0105032e3bf863c802b098c0c18014813f10dc1c1849e813b012c18a81dc80d303141b2406187fe17fc20a400f807209bc03081b5073e0f7c1948039073e09b40308069050a003c11f81d880d3034406581b5073e0f7c2078325026e0aa426b4061801e00e40da83df013a1e0407e8061080603ec23981c30bf6027c09b82db016a107c3af80dd00d204d43ed40fb903a003c1a1814e80c3003c030813701f503f60078213073e002c003821d041a07f422680dd040201244028194813b003c1ef809d08761c0204ec383043a027400780fb8552053a04ec00f10061dec09b400f807206d404e815101fa03ec1a184f903d202d4007800b03fa) (ReplayFast.packedGroup 6 0x962017c007004a10dc15a82bd0ba602b406482b6804f00940d98437004e00bc15d8345068621841fa402f804e009421b83cb07ea0d043e840278f6200e4013810301ce03a401783f104a100be21b80d90006204400385d3056a0af43bc802f0faa0262017c7930eca161a012c02f004900de01c81eb03a900ce00883e506be0fd2017c2a7005e000c0fa82ba805f0bac350887505790066266810b0c8a190431f85f303e2190a009c72b024100262528336800f073401c843703d6079c00383830ca6002400c80130022129c08d4019886e001c004800307060fd41e580d504060c8c27282f080130d6c3bc8336800f00240034013839a10dc009400981a600e40f5877f039a1da4174848f02220962003c4370efe07340048011000e004e0338225052e1e92003c039000e036406f80368023044c026852e80130354069803903d61dfc0e680030012005c443803d00a60962004c7ab039a00e4004801501a607ac3bf800300320964265802900221cac00940198072078406681eb039a000c06c87790442092443b83230dea051403e820902cd004e30781170c15004630484cd0fde042c031400981a600e40f5877f039a000c02087ab020200243048181099a1fbc0858063012218e2004c03f0abe185c30782cf028613d2001c3b9002201cc3bf800901a6000c1ad82c1005e1e2c1828075075a11bc2e44003801200e4008877f03c208e406a81eb077201cc01b80eb01a60734001805902220144002803b005900261dc801100260024041401381a600460098769002600640088023817a1242008c013002e00640d980b5016e0bb402e8011003a174c07a4013807200640ad854305a60ee421b83dd004607840f581e704721eec1ce8101006e1934075864900661ddc038877b00a20a34142813d03f6004a038c7c3043500ce11b876f0226174c1ae873c804700cc04f8023010500ce21b83dd00e21ddc01940718f6a020a019c5430032056c03c843707ba1c0c019808504ce185417b40198072150c16983b9086e0f743bf801900e21ddc04f810100ee01e42e983e310e621a40ef874304b101e61dc807909de1db428040798772040416983b9007207ac3a8824101d600b203bc0390772040401b81e100de03ac11c864900a204bc28c407180721dfc2a182d30772009404180790f76078411b871d00de0e741d981010c2e01c401fc5cd01f21fba00cc543007e009400c807680f3079c01c40778efe0b4c3958616807f00e400b854305a60ee421b83dd0eee027c080881103d601bc06f8209000a04e408881d309f600fa03ac72b0c1101ce017810080e3187c0a985a880db03ac0aa814880d70b3c169858080cf0a2425683810929019632680f7022e0da40a3406386ee04aa00cc083003201c201bc1eb006d017e085854c80b3045407687870f65014627781bf0a01013e0a383a2806f00dc120404b81b208840a5403f8d4e1b1408b811d0d1a1de42f54039886e1c3c01c83830a9100e601f8279086e0fe40598039104a179431b81b102d100fe13c854c80731e1c0aa81ee806f0a042b982810b6900c61c1872e8047086409684b7004600c201ac54504b500c603582c0805f0e0c39f8779039a0b5a00ac825043d004611e836c800300042a8400f887e0ef4165400b819e02f40cd400984220a64044875104e1000e218830b005e002c1f38739002a003c00183e108c61e4c3d480bf006a1f3a001c003005e0192001c00f0096005401c800b02ba0eac18584310e720744187802f0022167c05f804f00be1c942688031006e09540db81070012000c3cc8105027613fa01bc02f0072002c0ae830b08621ce418783ab001e167c05f803f009e0174178804b00e600540ce81910b421f3c1ac4031809600e4218800f09a200bc00a80310b5e1d8a018c30b002210c400587390b3e02fc01783e704f900460088431001e0f143b1800b07ce00bc10340118546012c01c800b03a20b2427684d11126082c29e400f861610c4005873902ba0eac18780e1017e1bd401b800b061e05741d5830b08621ce407080bf009e017c017804b00ca05ec1f3818b002a00e418c872500ba13440c8800f0c5a16b431386290c5e004409f8030806f002c187830b0862038439c83e7009600bc05f827d033a01940bd818b03fe01cc00a8039035213442de40158616019c00581d102ba0ae401b804b00e60204041801907c20a9c00a8358809706bc00540378616002c1f3802f0f260bd401b8082802b002c0ae83ab061610c439c83e7005e167c05f827d007e03cc00a403980160b940e840378142026a01ac19d04f90056396887e80170c2c218800b002a0344056859f05ea0f2c01b80a500710056185800b00ce00bc218801503b60b441e58254802b002c01a830b00ce1da4218801507960f24178859f03ee012c195857d039610b4411844104ca1d942068087070a0932025c0dd001500560178037002a0ac201ac2e10105002e005802f061600d443987350796167c036852d0b2e0e1432b4035801600bc1858431017600d4022804701a2198c254888101160b94017830b086206441d882b107960bc42cf819d10c201441d08065107a012a028c02f013900d605d802f061600d42f78165050e073c41a80d6806b02ec0058035005e0c2c15883cb05e2167c0bd8051009a))) (q (ReplayFast.packedGroup 6 0x540078001003a00bc35d4019801a0044161800f00ea044c2eb80350ca9004602783cd00d6101c202800f0002006403a8025005e008c08981110f0e00442c9875b006a0a4404886e7006e1b52011c0250196008c08f86d4804700540118012804b005400780130d660044011c22f0341005600080528027003c000801900a6004c03983750016040400a802502d219cc0178023007e01fa011c7bd09021bc44178022802b019c182832a802700a40098015001601ac027824f080a0f243bc8348802b004c00a80010202014c00c8075004a05a43418673006a024c01781130a210096045862b00c1004e00080530022004c11284a70d1208cc123401385160a2403a807d002200040298013001601ac027840507920d1c11481a08027003400080190202004c03c8541037a0c6c366401580020404006831b0a820b0c33e4007819601d4003864e80030004065800f00bd001e085807a800300540758025004e0194000804b000e05f2013c5930bae00644328658804b0214043805a802b03ac00a80650002012c202840706ce00ca00cc0750aa50036006800f80aa01c2006c075001e1b7402180350126017437080190d5a00341c486d880331ae408a80cb021e1a0408f801b01ca1b7c0058102801b01d4006400f80ea003c00c859c801f009436f800f00ea1d0c14a8077021e1294340400f860a01341ab800f0f0e106a007c0250dbe01d40058027080a103402583cd0f0e1d6c00786ca804f01d4013811500da012c1e687870d96068c007406d880e0454013806d0fae00ca026c01101650096012804d0dc20d441a986d10a5e032a026c0750411009602680870226009435c403b80761642049c0350f5d024636b84130d91003e26e80588007000c007403b800600ea01bc003006d00be001802e811f000c14f408d80061192045c00303d902260018226810f000c11f4085800611a2000c2ab0001020e001820e8103086c000407f8006141203ec003058d01ee00184da80f3000c13040778006170a03ac497000101ce1fe800080e31c44000406f85ca0002035c70f0001019e21a800080cb0f94000406385c60002030c0030ad10176001817880b3000c2944057800615b202ac3810001014e001817280a30fdc000404f87f60002025c3f90001012600185148083000c45a80008043000c010403f800210d425e832a805300fc2f180030082119411386b70052223c091874f0cfd010600082e50db60104317808d0ca1010604885e3007f1d74328402d80060632013c0030202015c13981730ce9008e0018526803f000c06d4019860e1642005c3830001000e00f85310002000c00f800a8007000401f82a507b60e5400c8543000606142a983070382100200fc001005a009c21b8019013e150c01185490a3213f4097801f0eda154c1f182f9020205a43194027800210dc013402d800614ec01684ce807f000c29d403d8002086c02f80ca800700041718002801f00041ba85430e5e149c007855280770004397859d001e15b201cc5df0cf6048c357403786ee155201ac0490e8100ce38d80e302f9003e1698307037a003a018c0eb02221e1c355402f8a1e05ac2b6402d80f612e416780928047008c3bb402780461c02012c11f0195008e1ee800080270184343400d850a1dea005c3dd00060f8c00581c50356227439e81eb06420b8c0d38729004608dc03f83e30356020c00183f30025002e001800d0642002c1f183dd086600941c18031004e086c06181e103d6079c146869b011e132411b8703005a046c1a2824a805b1da411d8017016a0bb412e8530804b000c006832100160f8c1ee821b004a07841f9873d0bf2023c016877901b2028c264824a805b0f8c0d2800306420a6c1ee84330236017400b8491105a013c38140258016000c10d800d0e5e09141f181a50866091c08080d9036200d40f781c7084a1d4c02a400d800621cc0f0872f02ae10bc0058113048a030c065864b023a16da005c00b005e21ca005c3e30866002c017842880170d8c019810d07c6069400683dd00fe0bac30280030e9e213c164829b0752002c3928109028e00b427784f5097e05fc012403380060a6c1f18433005e1cf40cd81a50016017432f83f30e92020c009402f83c2197a013c73d03c200c2012c4b9054a11ac2278475031222dc1624021858e031a00ec6e306aa1b4a00cc2e5000500260b4850c800710dc4088002800f038c0104003804e1da401380090ba608cc121823d0436001c012806b0eba005c00180190c2d000e01c80270012174c11e8017000610dc1ee801d03c207ac3bc805d01921cf44168703028e0cdc1d1401d80de002601c81eb000e009c0178023000e0094013806b003a002401784370a860c14099818507ba1c0c1c887c6805f001c013875d004a01ac00e802b000a044425282690012005c31c8543060e019402b401d80ba009a004c01d0011009e0138383004a14ec2a4854d000e00940358003004e0dd419682050a61009e21b80390006001c0128027005e012c0f5811a804f10dc0038003004e00be01981130542093a013c003000e00dc0178027023500be0ba802e806f0e7c43b402f8fa607ca013c025104a111424e87c9006d00963d8802f0072009421b83f1102203b408880ef04a1009601c802f047a009c012801f03d6) (q (ReplayFast.packedGroup 3 0xc402440018002018c0088539000a002c0064011800e00442a182a508f20b62008c0070a860c1c006c00d001f023c02c808101950036004803d0a9e02cc22d80310a35002e08581bd0016032a002c00701120004122800d000a044400d8688801b0004003802b048a08c402280470082044c1da80fd0075002e3c38155104a00e2004c01f000f01bc000c001000e01cc00581010026090c00a800f048e175c398400780ea00540098001001a001c005822d04860404004867d05861cc40348682801305040044007801a003c009807500d6013c20383cd0022088c16180190196007413f802106ca03040628006803b) (ReplayFast.packedGroup 1 0xb400380090002019402a805100160224001808d0009002e00b8769010500162f381a10d7a048c3a786848003002400385430002015c00780b30eda)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13697 : (runProg 6 (evenMask 217) (s13697,get4 s13697 0) p13697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h76 h80 h84 h90 h91 h100 h107 h109 h110 h117 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u12 := (R (R (R (R (R Z4796 u26 26) u56 56) u76 76) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5324 u26 26) u56 56) u90 90) u91 91) u120 120)
  have u43 := (R (R (R (R (R Z5387 u26 26) u56 56) u90 90) u107 107) u120 120)
  have u53 := (R (R (R (R (R Z5412 u26 26) u56 56) u90 90) u117 117) u120 120)
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s13697 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z1712,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6978⟩,⟨(R (R Z487 u76 76) u90 90),(R u71 Z2013 71),Z3775,(R Z7527 u28 28)⟩,⟨(R (R Z912 u84 84) u90 90),(R u62 Z2367 62),(R (R Z5207 u26 26) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u100 Z2700 100),(R (R Z5771 u56 56) u120 120),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u65 Z67 65),Z1763,Z3255,Z7096⟩,⟨(R u109 Z635 109),(R Z2080 u120 120),Z3863,(R Z7595 u28 28)⟩,⟨(R u20 Z980 20),(R u80 Z2487 80),(R (R Z5345 u26 26) u90 90),(R u20 Z980 20)⟩,⟨Z1487,(R u126 Z2818 126),(R Z6130 u28 28),Z1487⟩⟩,⟨⟨(R Z297 u69 69),(R u100 Z1862 100),Z3337,(R Z7220 u11 11)⟩,⟨(R u71 Z746 71),(R Z2188 u110 110),Z4935,Z7717⟩,⟨Z1082,Z2599,(R (R Z5397 u26 26) u90 90),Z1082⟩,⟨Z1581,(R u121 Z2949 121),Z6795,Z1581⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z1931,Z3620,(R Z7278 u11 11)⟩,⟨Z811,Z2280,Z5005,(R Z7765 u28 28)⟩,⟨(R u71 Z1172 71),Z2651,(R (R Z5584 u56 56) u120 120),(R u71 Z1172 71)⟩,⟨(R u80 Z1638 80),(R u126 (R u121 Z2997 121) 126),(R Z6842 u28 28),(R u80 Z1638 80)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1734 u36 36),(R u126 Z3204 126),(R Z7039 u11 11)⟩,⟨(R (R Z492 u76 76) u90 90),(R u71 Z2021 71),Z3803,Z7535⟩,⟨Z917,(R u109 Z2429 109),Z5275,Z917⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R u53 Z2735 53),(R (R Z5786 u56 56) u120 120),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨Z141,(R u100 Z1848 100),(R Z3259 u125 125),(R Z7118 u28 28)⟩,⟨Z652,(R u121 Z2117 121),Z3874,(R Z7633 u28 28)⟩,⟨(R u20 Z989 20),(R u80 Z2500 80),(R (R Z5351 u26 26) u90 90),(R u20 Z989 20)⟩,⟨(R Z1498 u125 125),Z2868,Z6735,(R Z1498 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R u100 Z1866 100),Z3439,(R Z7234 u11 11)⟩,⟨(R u80 Z787 80),Z2242,(R (R Z4945 u26 26) u90 90),(R Z7734 u28 28)⟩,⟨Z1124,Z2608,(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120),Z1124⟩,⟨Z1589,(R u121 Z2955 121),Z6804,Z1589⟩⟩,⟨⟨(R u65 Z421 65),(R Z1971 u110 110),Z3696,Z7490⟩,⟨(R u65 Z847 65),(R u109 Z2332 109),(R (R Z5018 u56 56) u120 120),(R u65 Z847 65)⟩,⟨Z1182,Z2660,(R (R Z5640 u56 56) u120 120),Z1182⟩,⟨(R u80 Z1646 80),Z3071,(R Z6847 u28 28),(R u80 Z1646 80)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u100 Z1749 100),Z3211,(R (R Z7043 u11 11) u28 28)⟩,⟨(R u12 Z561 12),(R Z2052 u36 36),Z3833,(R Z7568 u28 28)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z2437,(R (R Z5310 u56 56) u120 120),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z2772,(R (R Z5844 u56 56) u120 120),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩⟩,⟨⟨(R Z270 u5 5),(R u100 Z1853 100),(R u126 Z3293 126),(R Z7202 u11 11)⟩,⟨(R u80 Z681 80),Z2157,Z3878,(R Z7689 u28 28)⟩,⟨Z1051,(R u57 (R u53 Z2518 53) 57),(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120),Z1051⟩,⟨(R u126 Z1541 126),(R (R Z2874 u117 117) u120 120),(R Z6750 u11 11),(R u126 Z1541 126)⟩⟩,⟨⟨(R u7 Z337 7),(R u100 Z1870 100),Z3575,(R (R Z7252 u11 11) u28 28)⟩,⟨(R u80 Z799 80),(R u43 Z2248 43),(R (R Z4950 u26 26) u90 90),(R Z7750 u28 28)⟩,⟨Z1128,Z2619,(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120),Z1128⟩,⟨(R Z1601 u91 91),(R u121 Z2962 121),Z6814,(R Z1601 u91 91)⟩⟩,⟨⟨(R u65 Z428 65),(R Z1976 u110 110),Z3713,Z7508⟩,⟨(R u65 Z854 65),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R Z5195 u26 26) u90 90),(R u65 Z854 65)⟩,⟨(R Z1229 u84 84),Z2664,(R (R Z5650 u56 56) u120 120),(R Z1229 u84 84)⟩,⟨(R u1 Z1663 1),Z3106,(R Z6903 u11 11),(R u1 Z1663 1)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1755,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z7052 u11 11)⟩,⟨Z628,(R u100 Z2067 100),Z3858,(R Z7588 u28 28)⟩,⟨(R u20 Z973 20),Z2454,(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120),(R u20 Z973 20)⟩,⟨(R (R Z1469 u30 30) u61 61),(R u62 Z2789 62),(R (R Z5860 u56 56) u120 120),(R (R Z1469 u30 30) u61 61)⟩⟩,⟨⟨Z293,(R u100 Z1858 100),(R u126 Z3306 126),(R Z7211 u11 11)⟩,⟨(R u80 (R u71 Z736 71) 80),Z2177,Z3883,(R Z7693 u28 28)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z2556 u117 117),(R (R Z5377 u26 26) u90 90),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1553,(R u57 Z2945 57),(R Z6755 u11 11),Z1553⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R u109 Z1902 109),Z3613,(R (R Z7256 u11 11) u28 28)⟩,⟨(R u80 (R Z806 u76 76) 80),(R u12 Z2255 12),Z4980,(R Z7755 u28 28)⟩,⟨(R u71 Z1165 71),Z2640,Z5544,(R u71 Z1165 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u62 (R u57 Z2970 57) 62),Z6835,(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨Z440,(R u7 Z1993 7),Z3758,Z7521⟩,⟨(R u20 Z877 20),(R u62 Z2360 62),(R (R Z5202 u26 26) u90 90),(R u20 Z877 20)⟩,⟨(R (R Z1233 u84 84) u120 120),(R u20 Z2675 20),Z5716,(R (R Z1233 u84 84) u120 120)⟩,⟨(R u65 Z1700 65),Z3120,(R Z6909 u11 11),(R u65 Z1700 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1720,(R u126 Z3200 126),(R Z6982 u28 28)⟩,⟨(R (R Z489 u76 76) u90 90),(R u71 Z2016 71),Z3776,(R Z7528 u28 28)⟩,⟨(R (R Z914 u84 84) u90 90),(R u62 Z2368 62),Z5229,(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z1279 121),(R u100 Z2706 100),Z5772,(R u121 Z1279 121)⟩⟩,⟨⟨(R u65 Z69 65),Z1765,Z3256,Z7105⟩,⟨(R u109 Z641 109),Z2083,Z3864,(R Z7596 u28 28)⟩,⟨(R u20 Z982 20),(R u80 Z2489 80),(R (R Z5346 u26 26) u90 90),(R u20 Z982 20)⟩,⟨(R Z1495 u125 125),(R (R Z2821 u117 117) u120 120),(R Z6554 u28 28),(R Z1495 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R u100 Z1863 100),Z3339,(R Z7222 u11 11)⟩,⟨(R u71 Z748 71),(R u43 Z2194 43),(R (R Z4938 u26 26) u90 90),Z7727⟩,⟨Z1088,Z2602,(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120),Z1088⟩,⟨Z1582,(R u121 Z2951 121),(R Z6796 u28 28),Z1582⟩⟩,⟨⟨(R u71 Z370 71),Z1937,Z3633,(R Z7279 u11 11)⟩,⟨(R u65 Z840 65),(R u100 Z2282 100),(R (R Z5009 u56 56) u120 120),(R Z7766 u28 28)⟩,⟨(R u71 Z1174 71),Z2652,Z5598,(R u71 Z1174 71)⟩,⟨(R u80 Z1640 80),(R u121 Z3045 121),(R Z6843 u28 28),(R u80 Z1640 80)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u100 Z1740 100),(R u126 Z3206 126),(R Z7040 u11 11)⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R u71 Z2022 71),Z3805,Z7561⟩,⟨(R u27 (R u20 Z926 20) 27),(R u109 Z2430 109),Z5292,(R u27 (R u20 Z926 20) 27)⟩,⟨(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R (R u53 Z2740 53) u61 61),(R (R Z5787 u56 56) u120 120),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R u100 Z1849 100),(R Z3260 u125 125),Z7126⟩,⟨(R (R Z675 u16 16) u30 30),(R u121 Z2119 121),Z3875,Z7639⟩,⟨(R (R u20 Z994 20) u28 28),(R Z2501 u110 110),(R (R Z5363 u26 26) u90 90),(R (R u20 Z994 20) u28 28)⟩,⟨(R u126 Z1530 126),Z2869,Z6737,(R u126 Z1530 126)⟩⟩,⟨⟨(R u71 Z331 71),(R u100 Z1867 100),Z3452,(R (R Z7238 u11 11) u28 28)⟩,⟨(R u80 Z788 80),(R u43 Z2243 43),(R (R Z4946 u26 26) u90 90),(R Z7737 u28 28)⟩,⟨Z1125,Z2610,(R (R Z5407 u26 26) u90 90),Z1125⟩,⟨Z1594,(R u121 Z2956 121),Z6805,Z1594⟩⟩,⟨⟨(R u65 Z422 65),(R Z1972 u110 110),Z3707,(R Z7491 u28 28)⟩,⟨(R u65 Z849 65),(R u109 Z2334 109),Z5020,(R u65 Z849 65)⟩,⟨(R u20 Z1193 20),Z2661,Z5642,(R u20 Z1193 20)⟩,⟨(R u80 Z1649 80),(R (R Z3092 u59 59) u64 64),Z6880,(R u80 Z1649 80)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u100 Z1750 100),Z3231,(R Z7044 u11 11)⟩,⟨(R (R (R u12 (R Z569 u11 11) 12) u16 16) u28 28),(R u100 Z2057 100),Z3835,(R Z7578 u28 28)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R u109 Z2441 109),(R (R Z5311 u56 56) u120 120),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R u62 (R u53 Z2777 53) 62),(R (R Z5850 u56 56) u120 120),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩⟩,⟨⟨Z288,(R u100 Z1854 100),(R u126 Z3294 126),(R Z7203 u11 11)⟩,⟨(R u80 Z689 80),Z2159,Z3880,(R Z7690 u28 28)⟩,⟨Z1060,(R u121 Z2535 121),(R (R Z5371 u26 26) u90 90),Z1060⟩,⟨(R u126 Z1542 126),(R (R Z2875 u117 117) u120 120),(R Z6751 u11 11),(R u126 Z1542 126)⟩⟩,⟨⟨(R u7 Z338 7),Z1871,Z3579,(R (R Z7253 u11 11) u28 28)⟩,⟨(R u80 Z800 80),(R u43 (R u12 Z2249 12) 43),(R (R Z4951 u26 26) u90 90),(R Z7751 u28 28)⟩,⟨(R u71 Z1158 71),Z2620,(R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120),(R u71 Z1158 71)⟩,⟨(R Z1602 u91 91),(R u121 Z2963 121),Z6816,(R Z1602 u91 91)⟩⟩,⟨⟨(R u65 Z430 65),(R u7 Z1981 7),Z3715,(R Z7512 u28 28)⟩,⟨(R u65 Z856 65),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R Z5197 u26 26) u90 90),(R u65 Z856 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z2665,(R (R Z5651 u56 56) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u65 Z1689 65),Z3117,(R Z6904 u11 11),(R u65 Z1689 65)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1756,(R (R Z3235 u61 61) u64 64),Z7083⟩,⟨(R u109 Z629 109),(R u100 Z2069 100),Z3859,(R Z7591 u28 28)⟩,⟨(R u20 Z974 20),Z2459,(R (R Z5339 u26 26) u90 90),(R u20 Z974 20)⟩,⟨(R (R Z1470 u30 30) u61 61),(R u62 Z2790 62),(R (R Z5866 u56 56) u120 120),(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨(R Z294 u69 69),(R u100 Z1859 100),(R Z3315 u120 120),(R Z7216 u11 11)⟩,⟨(R u80 (R u71 Z739 71) 80),(R Z2183 u110 110),Z3885,(R Z7694 u28 28)⟩,⟨(R (R Z1075 u69 69) u117 117),Z2560,(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u27 Z1554 27),(R u57 Z2946 57),(R Z6762 u11 11),(R u27 Z1554 27)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z1920 u69 69) u117 117),Z3614,(R Z7261 u11 11)⟩,⟨(R u80 (R Z807 u76 76) 80),(R u12 Z2258 12),Z4981,(R Z7759 u28 28)⟩,⟨(R u71 Z1167 71),Z2644,(R (R Z5569 u56 56) u120 120),(R u71 Z1167 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u62 (R u57 Z2971 57) 62),Z6837,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),(R u71 Z2007 71),Z3760,(R Z7522 u28 28)⟩,⟨Z897,(R u62 Z2362 62),(R (R Z5203 u26 26) u90 90),Z897⟩,⟨(R (R Z1234 u84 84) u120 120),(R u20 Z2681 20),(R (R Z5740 u56 56) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u65 Z1701 65),Z3121,(R Z6911 u11 11),(R u65 Z1701 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1729,(R u126 Z3201 126),Z6988⟩,⟨(R (R Z490 u76 76) u90 90),(R u71 Z2018 71),Z3782,(R Z7529 u28 28)⟩,⟨(R Z915 u90 90),Z2401,Z5241,(R Z915 u90 90)⟩,⟨(R u121 Z1280 121),(R (R Z2714 u84 84) u120 120),(R (R Z5776 u56 56) u120 120),(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1817 u67 67) u107 107),Z3257,Z7107⟩,⟨(R u109 Z644 109),(R u57 (R u43 Z2086 43) 57),Z3868,Z7627⟩,⟨(R u20 Z983 20),(R u80 Z2490 80),(R (R Z5347 u26 26) u90 90),(R u20 Z983 20)⟩,⟨(R Z1496 u125 125),Z2825,(R Z6562 u28 28),(R Z1496 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R u100 Z1864 100),Z3341,(R Z7223 u11 11)⟩,⟨(R u71 Z749 71),(R (R u43 (R Z2212 u11 11) 43) u59 59),(R (R Z4941 u26 26) u90 90),Z7729⟩,⟨Z1109,Z2605,(R (R Z5401 u26 26) u90 90),Z1109⟩,⟨Z1583,(R u121 Z2952 121),Z6800,Z1583⟩⟩,⟨⟨(R u65 Z415 65),Z1951,Z3665,(R Z7288 u11 11)⟩,⟨(R u65 Z843 65),(R u100 Z2285 100),Z5011,(R Z7768 u28 28)⟩,⟨(R u71 Z1175 71),Z2656,Z5610,(R u71 Z1175 71)⟩,⟨(R u80 Z1642 80),(R u121 Z3046 121),(R Z6844 u28 28),(R u80 Z1642 80)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1744,(R u126 Z3208 126),(R Z7041 u11 11)⟩,⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R u71 Z2023 71),Z3806,Z7563⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R u109 Z2431 109),(R (R Z5300 u56 56) u120 120),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R u53 Z2741 53) u61 61),(R (R Z5840 u56 56) u120 120),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩⟩,⟨⟨Z247,(R u100 Z1850 100),(R Z3261 u125 125),(R Z7131 u28 28)⟩,⟨(R u80 Z679 80),(R u121 (R u109 Z2126 109) 121),Z3876,(R Z7648 u28 28)⟩,⟨Z1023,(R u57 Z2509 57),(R (R Z5366 u26 26) u90 90),Z1023⟩,⟨(R u126 Z1535 126),(R (R Z2872 u117 117) u120 120),(R Z6738 u28 28),(R u126 Z1535 126)⟩⟩,⟨⟨(R u71 Z332 71),(R u100 Z1868 100),Z3509,(R Z7244 u11 11)⟩,⟨(R u80 Z794 80),(R u43 Z2245 43),(R (R Z4947 u26 26) u90 90),(R Z7738 u28 28)⟩,⟨Z1126,Z2611,(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120),Z1126⟩,⟨Z1595,(R u121 Z2957 121),Z6807,Z1595⟩⟩,⟨⟨(R u65 Z424 65),(R Z1974 u110 110),Z3708,Z7497⟩,⟨(R u65 Z851 65),(R u109 Z2336 109),(R (R Z5054 u56 56) u120 120),(R u65 Z851 65)⟩,⟨Z1210,Z2662,(R (R Z5644 u56 56) u120 120),Z1210⟩,⟨(R u80 Z1652 80),(R (R (R Z3093 u28 28) u59 59) u64 64),Z6883,(R u80 Z1652 80)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u100 Z1752 100),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z7047 u11 11)⟩,⟨Z599,Z2058,Z3837,Z7584⟩,⟨(R (R Z969 u67 67) u91 91),(R u109 Z2443 109),(R (R Z5327 u26 26) u90 90),(R (R Z969 u67 67) u91 91)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R u62 (R u53 Z2780 53) 62),(R (R Z5851 u56 56) u120 120),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩⟩,⟨⟨Z289,(R u100 Z1855 100),(R u126 Z3302 126),(R Z7204 u11 11)⟩,⟨(R Z703 u110 110),Z2164,Z3881,(R Z7691 u28 28)⟩,⟨(R (R Z1072 u69 69) u117 117),(R u121 Z2541 121),(R (R Z5375 u26 26) u90 90),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u126 Z1546 126),(R Z2876 u120 120),(R Z6753 u11 11),(R u126 Z1546 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1893 u5 5) u45 45),Z3589,(R (R Z7254 u11 11) u28 28)⟩,⟨(R u80 Z804 80),(R u43 (R u12 Z2252 12) 43),Z4969,(R Z7752 u28 28)⟩,⟨(R u71 Z1161 71),Z2623,Z5515,(R u71 Z1161 71)⟩,⟨(R Z1604 u91 91),(R (R u121 Z2964 121) u125 125),(R Z6819 u28 28),(R Z1604 u91 91)⟩⟩,⟨⟨(R u65 Z431 65),(R u7 Z1984 7),Z3716,Z7518⟩,⟨Z859,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R Z5198 u26 26) u90 90),Z859⟩,⟨(R (R Z1231 u84 84) u120 120),Z2666,Z5710,(R (R Z1231 u84 84) u120 120)⟩,⟨(R u65 Z1692 65),Z3118,(R Z6905 u11 11),(R u65 Z1692 65)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1757,Z3243,Z7084⟩,⟨Z631,Z2071,Z3860,(R Z7592 u28 28)⟩,⟨(R u20 Z976 20),(R Z2475 u64 64),(R (R Z5341 u26 26) u90 90),(R u20 Z976 20)⟩,⟨Z1476,(R u126 Z2815 126),(R (R Z5867 u56 56) u120 120),Z1476⟩⟩,⟨⟨(R Z295 u69 69),(R u100 Z1860 100),Z3321,(R (R Z7217 u11 11) u28 28)⟩,⟨(R u80 (R u71 Z740 71) 80),(R Z2185 u110 110),Z3886,(R Z7695 u28 28)⟩,⟨Z1077,Z2581,(R (R Z5380 u26 26) u90 90),Z1077⟩,⟨(R u27 Z1560 27),(R u57 Z2947 57),Z6793,(R u27 Z1560 27)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z1925,Z3616,(R Z7266 u11 11)⟩,⟨(R u80 (R Z809 u76 76) 80),(R u12 Z2261 12),Z4984,(R Z7763 u28 28)⟩,⟨(R u71 Z1169 71),Z2646,Z5576,(R u71 Z1169 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u126 (R u121 Z2992 121) 126),Z6838,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩⟩,⟨⟨Z473,(R u71 Z2010 71),Z3762,(R Z7524 u28 28)⟩,⟨Z909,(R u62 Z2364 62),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120),Z909⟩,⟨Z1235,Z2694,(R (R Z5750 u56 56) u120 120),Z1235⟩,⟨(R u65 Z1703 65),Z3123,(R Z6912 u11 11),(R u65 Z1703 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1732,(R u126 Z3203 126),(R Z6996 u28 28)⟩,⟨(R Z491 u90 90),(R u71 Z2019 71),Z3801,(R Z7530 u28 28)⟩,⟨(R (R Z916 u84 84) u90 90),(R u43 Z2407 43),Z5262,(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1282 u90 90) u91 91),(R u53 Z2723 53),Z5778,(R (R Z1282 u90 90) u91 91)⟩⟩,⟨⟨(R u65 Z71 65),(R u100 Z1845 100),(R Z3258 u125 125),(R Z7108 u28 28)⟩,⟨(R Z646 u69 69),(R u121 (R u109 Z2115 109) 121),Z3873,Z7629⟩,⟨(R u20 Z986 20),(R u80 Z2498 80),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120),(R u20 Z986 20)⟩,⟨(R Z1497 u125 125),(R u53 Z2836 53),Z6694,(R Z1497 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R u100 Z1865 100),Z3380,(R Z7227 u11 11)⟩,⟨(R u71 Z751 71),(R (R u43 (R Z2213 u11 11) 43) u59 59),(R (R Z4942 u26 26) u90 90),Z7732⟩,⟨Z1123,Z2607,(R (R Z5402 u26 26) u90 90),Z1123⟩,⟨Z1588,(R u121 Z2953 121),Z6802,Z1588⟩⟩,⟨⟨(R u65 Z418 65),Z1956,Z3690,(R Z7289 u11 11)⟩,⟨(R u65 Z845 65),(R (R Z2291 u76 76) u107 107),Z5014,Z7779⟩,⟨Z1177,Z2657,Z5632,Z1177⟩,⟨(R u80 Z1644 80),(R u121 Z3055 121),(R Z6846 u28 28),(R u80 Z1644 80)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1746,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7042 u11 11)⟩,⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),Z2030,Z3830,Z7566⟩,⟨(R (R Z966 u67 67) u84 84),Z2435,(R (R Z5304 u56 56) u120 120),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R u53 Z2744 53) u61 61),Z5842,(R (R (R Z1442 u84 84) u90 90) u91 91)⟩⟩,⟨⟨(R Z269 u5 5),(R u100 Z1851 100),(R u126 Z3291 126),(R Z7132 u28 28)⟩,⟨(R u80 Z680 80),(R u121 (R u109 Z2128 109) 121),Z3877,(R Z7688 u28 28)⟩,⟨(R u53 Z1032 53),(R u57 (R u53 Z2512 53) 57),(R (R Z5367 u26 26) u90 90),(R u53 Z1032 53)⟩,⟨(R u126 Z1536 126),(R (R Z2873 u117 117) u120 120),Z6746,(R u126 Z1536 126)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u100 Z1869 100),Z3572,(R (R Z7248 u11 11) u28 28)⟩,⟨(R u80 Z798 80),(R u43 (R u12 Z2246 12) 43),(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120),(R Z7739 u28 28)⟩,⟨Z1127,Z2612,(R (R Z5411 u26 26) u90 90),Z1127⟩,⟨(R Z1600 u91 91),(R u121 Z2961 121),(R Z6808 u28 28),(R Z1600 u91 91)⟩⟩,⟨⟨(R u65 Z427 65),(R Z1975 u110 110),Z3710,Z7499⟩,⟨(R u65 Z853 65),(R u109 Z2339 109),(R (R Z5194 u26 26) u90 90),(R u65 Z853 65)⟩,⟨Z1222,Z2663,Z5646,Z1222⟩,⟨Z1654,(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z6884 u11 11),Z1654⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u100 Z1753 100),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z7049 u11 11)⟩,⟨Z626,(R u100 Z2061 100),Z3854,Z7586⟩,⟨(R u20 Z971 20),(R Z2452 u107 107),(R (R Z5333 u26 26) u90 90),(R u20 Z971 20)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R u62 (R u53 Z2781 53) 62),(R (R Z5854 u56 56) u120 120),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩⟩,⟨⟨Z291,(R u100 Z1857 100),(R u126 Z3303 126),(R (R Z7205 u11 11) u28 28)⟩,⟨(R u80 (R u71 Z733 71) 80),Z2171,Z3882,(R Z7692 u28 28)⟩,⟨(R (R Z1073 u69 69) u117 117),(R u121 Z2542 121),(R (R Z5376 u26 26) u90 90),(R (R Z1073 u69 69) u117 117)⟩,⟨(R Z1547 u90 90),(R Z2877 u117 117),(R (R Z6754 u11 11) u28 28),(R Z1547 u90 90)⟩⟩,⟨⟨(R u71 Z361 71),(R u109 Z1899 109),Z3591,(R (R Z7255 u11 11) u28 28)⟩,⟨(R u80 (R Z805 u76 76) 80),Z2254,Z4972,(R Z7753 u28 28)⟩,⟨(R u71 Z1163 71),Z2632,Z5516,(R u71 Z1163 71)⟩,⟨Z1606,(R u62 (R u57 Z2966 57) 62),(R Z6829 u28 28),Z1606⟩⟩,⟨⟨Z436,(R u7 Z1987 7),Z3722,Z7520⟩,⟨Z864,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R Z5201 u26 26) u90 90),Z864⟩,⟨(R Z1232 u120 120),(R u20 Z2670 20),(R (R Z5714 u56 56) u120 120),(R Z1232 u120 120)⟩,⟨(R u65 Z1698 65),Z3119,(R Z6906 u11 11),(R u65 Z1698 65)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1758,Z3247,Z7091⟩,⟨(R u109 Z632 109),(R u100 Z2074 100),Z3861,(R Z7593 u28 28)⟩,⟨(R u20 Z977 20),(R (R Z2477 u16 16) u64 64),(R (R Z5342 u26 26) u90 90),(R u20 Z977 20)⟩,⟨Z1485,(R u126 Z2816 126),(R (R Z5872 u56 56) u120 120),Z1485⟩⟩,⟨⟨(R Z296 u69 69),(R u100 Z1861 100),Z3333,(R Z7219 u11 11)⟩,⟨(R u71 Z745 71),(R Z2187 u110 110),(R (R Z4921 u26 26) u90 90),(R Z7696 u28 28)⟩,⟨Z1079,Z2582,(R (R Z5381 u26 26) u90 90),Z1079⟩,⟨(R u27 Z1566 27),(R (R (R u57 Z2948 57) u59 59) u61 61),Z6794,(R u27 Z1566 27)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z1928,Z3619,(R Z7267 u11 11)⟩,⟨(R u80 (R Z810 u76 76) 80),(R u100 Z2279 100),Z5002,(R Z7764 u28 28)⟩,⟨(R u71 Z1171 71),Z2649,Z5580,(R u71 Z1171 71)⟩,⟨Z1637,(R u126 (R u121 Z2996 121) 126),(R Z6839 u28 28),Z1637⟩⟩,⟨⟨Z484,(R u71 Z2012 71),Z3763,(R Z7526 u28 28)⟩,⟨(R (R Z911 u84 84) u90 90),(R u62 Z2365 62),(R (R Z5206 u26 26) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u100 Z2695 100),Z5768,(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u65 Z1704 65),(R u62 Z3191 62),Z6955,(R u65 Z1704 65)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13697 ok13697)
